#!/usr/bin/env python3
"""Build independent benchmark profiles and replay paired workloads on one CPU."""

import argparse
import csv
import random
import statistics
import subprocess
import sys
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from matrix import TREES, summarize


# Override the shared pool's automatic budget in the million-order cases.
# Keep the price and ID indexes identical across all storage policies.
SLOT_BUDGETS = {"shared_1x": 1_000_000, "shared_2x": 2_000_000, "shared_8x": 8_000_000}


def executable(profile):
    return "shared_blocks" if profile in SLOT_BUDGETS else profile


def lifetimes(path, fifo):
    """Include maker placement and alternate sweep direction on every cycle."""
    center = 1 << 30
    with path.open("w") as stream:
        # Park the background bids below every maker in a bid-side sweep.
        for uid in range(1, 95_905):
            print("B", uid, center - 4097, 1, file=stream, sep=",")
        uid = 95_905
        for cycle in range(96):
            sign = 1 if cycle % 2 == 0 else -1
            maker, taker = "SB" if sign == 1 else "BS"
            for i in range(4096):
                distance = 1 if fifo else i + (sign < 0)
                price = center + sign * distance
                print(maker, uid, price, 1, file=stream, sep=",")
                uid += 1
            for _ in range(512):
                print(taker, uid, price, 8, file=stream, sep=",")
                uid += 1


def wide_prices(path, high_words):
    """Alternate cancellation and insertion across the full unsigned range."""
    rng = random.Random(0x16487)
    with path.open("w") as stream:
        def add(uid):
            if high_words:
                hi = (1 << 63) - high_words // 2 + rng.randrange(high_words)
                key = (hi << 64) | rng.getrandbits(64)
            else:
                key = rng.randrange(1, 1 << 128)
            print("S" if key >= 1 << 127 else "B", uid, key, 1, file=stream, sep=",")

        live = list(range(1, 100_001))
        for uid in live:
            add(uid)
        for uid in range(100_001, 231_073):
            slot = rng.randrange(len(live))
            print("C", live[slot], file=stream, sep=",")
            live[slot] = uid
            add(uid)


def cases(args):
    sparse = ["--width=0", "--hit=0", "--ops=262144"]
    mixed = ["--width=8192", "--hit=90", "--ops=262144"]
    million = ["--orders=1000000", "--ops=524288"]
    large = ["--width=8192", "--hit=90", *million]
    workloads = {"sparse": sparse, "mixed": mixed,
                 "dense": ["--width=8192", "--hit=100", "--ops=262144"],
                 "million": ["--width=0", "--hit=0", *million],
                 "post": ["--workload=post", *sparse],
                 "cancel": ["--workload=cancel", *sparse],
                 "wide-quantity": ["--bits=64/128", *sparse]}
    sweeps = {side: ["--workload=sweep", "--width=0", "--ops=65536", f"--maker={side}"]
              for side in ("ask", "bid")}
    logs = {f"trace-{i}": [f"--trace={path}", f"--orders={args.trace_orders}"]
            for i, path in enumerate(args.trace, 1)}
    if args.suite == "staged":
        profiles = ("bucket_staggered", "bucket_two_stage", "bucket_three_stage")
        for label, flags in ({"mixed": mixed, "large": large} | logs).items():
            for span in (16, 32, 64, 512):
                yield "staged", f"{label}-{span}", [
                    "--ids=grouped", f"--ready-span={span}", *flags], profiles
        return
    if args.suite == "blocks":
        policies = ("flat", "shared_blocks", "exclusive_blocks")
        profiles = (*policies, "shared_1x")
        budgets = (*policies, *SLOT_BUDGETS)
        for workload in ("fifo", "fifo-churn", "sweep"):
            for maker in ("ask", "bid"):
                variants = budgets if workload != "sweep" and maker == "ask" else profiles
                yield "blocks", f"{workload}-{maker}", [
                    "--orders=1000000", "--width=0", "--ops=65536",
                    f"--workload={workload}", f"--maker={maker}"], variants
        for workload in ("cancel", "post", "churn"):
            for hot in (0, 90):
                variants = budgets if hot else profiles
                yield "blocks", f"{workload}-{hot}", [
                    *million, "--width=0", f"--workload={workload}", f"--hit={hot}"], variants
        for workload in ("churn", "fifo-churn"):
            ops = 524288 if workload == "churn" else 65536
            for pct in (80, 95):
                yield "blocks", f"{workload}-{pct}pct", [
                    "--orders=1000000", f"--live={pct * 10000}", "--width=0",
                    f"--ops={ops}", f"--workload={workload}"], profiles
        yield "blocks", "hybrid", large, profiles
        for label, flags in logs.items():
            yield "blocks", label, flags, policies
        return
    cycles = {name: [f"--trace={args.out / (name + '.csv')}", "--orders=100000"]
              for name in ("fifo", "levels")}
    for tree in TREES:
        flags = [f"--tree={tree}"]
        if args.suite == "defaults":
            wide = {"wide-price": ["--bits=128/64", *sparse]}
            for case, options in (workloads | sweeps | logs | wide).items():
                yield "defaults", case, flags + options, ("control", "current")
            continue
        nodes = {"full": ("control", "search", "moves", "both"),
                 "avx2": ("control", "search"),
                 "cross": ("control", "search", "both")}[args.suite]
        for case, options in (workloads | sweeps | logs).items():
            yield "nodes", case, flags + options, nodes

        if args.suite == "avx2":
            continue
        makers = ("control", "bucket")
        if args.suite == "full":
            makers = ("control", "slot", "lane", "bucket")
        grouped = [*flags, "--ids=grouped"]
        for case, options in ({"mixed": mixed} | sweeps | cycles).items():
            yield "maker", case, grouped + options, makers

        wide = {"constant": sparse, **sweeps}
        for count in (0, 2048, 8192):
            label = f"ties-{count}" if count else "random"
            wide[label] = [f"--trace={args.out / (label + '.csv')}", "--orders=100000"]
        profiles = ("control", "split")
        if args.suite == "full":
            profiles = ("control", "split_scalar", "split")
        for case, options in wide.items():
            yield "wide", case, [*flags, "--bits=128/64", *options], profiles
        yield "wide", "wide-quantity", [*flags, "--bits=128/128", *sparse], ("control", "split")

        combined = ("control", "both", "bucket", "combined")
        if args.suite == "full":
            combined += ("combined_ready",)
        for case, options in ({"sparse": sparse, "mixed": mixed, "large": large}
                              | cycles | sweeps | logs).items():
            yield "combined", case, [*grouped, "--prefetch=8", *options], combined

    if args.suite in ("full", "avx2"):
        hashes = ("control", "scalar_block", "simd_block")
        if args.suite == "full":
            hashes += ("scalar_staggered", "simd_staggered")
        for ids in ("linear", "grouped"):
            for case, options in (("mixed", mixed), ("large", large)):
                yield "hash", case, [f"--ids={ids}", "--prefetch=8", *options], hashes


def compile_profile(args, profile):
    flags = ["-std=c++26", "-O3", "-g", "-DNDEBUG", f"-march={args.arch}",
             "-Wall", "-Wextra", "-Wpedantic", "-Wconversion", "-Wshadow"]
    source = Path("benchmarks/order_book.cpp")
    headers = Path("include")
    if args.suite == "defaults":
        # Use the same historical driver on both sides of the comparison.
        source = args.baseline / source
        if profile == "control":
            headers = args.baseline / headers
    else:
        flags.append(f"-DMAZESOBA_BENCH_PROFILE={profile}")
    subprocess.run([args.cxx, *flags, "-I", headers, source, "-o", args.out / profile],
                   check=True)
    print(f"built {profile}", file=sys.stderr)


def run(args, matrix, stream):
    build = dict(suite=args.suite, compiler=Path(args.cxx).name, arch=args.arch)
    rng = random.Random(0xB334D)
    digests, memory, order_pools = {}, {}, {}
    samples = defaultdict(list)
    writer = None
    for trial in range(1, args.repeat + 1):
        for phase, case, flags, profiles in rng.sample(matrix, len(matrix)):
            for profile in rng.sample(profiles, len(profiles)):
                binary = executable(profile)
                command = [args.out / binary, f"--cpu={args.cpu}", *flags]
                if phase == "staged":
                    distance = 8 if profile == "bucket_staggered" else 16
                    command.append(f"--prefetch={distance}")
                if profile in SLOT_BUDGETS:
                    command.append(f"--order-slots={SLOT_BUDGETS[profile]}")
                if args.perf:
                    command.append("--perf")
                output = subprocess.check_output(command, text=True)
                row, = csv.DictReader(output.splitlines())
                if phase == "staged" and (row["prefetch"] != str(distance) or
                                          f"--ready-span={row['ready_span']}" not in flags):
                    raise RuntimeError(f"unexpected ready schedule for {command}")
                if (args.suite != "defaults" and row["profile"] != binary) or (
                        row["cpu"] != str(args.cpu)):
                    raise RuntimeError(f"unexpected build or CPU for {command}")
                row["profile"] = profile
                # The same log must agree across trees, policies and trials.
                key = (phase, case)
                digest = tuple(row[f] for f in ("ops", "fills", "live", "digest"))
                if digests.setdefault(key, digest) != digest:
                    raise RuntimeError(f"replay mismatch for {command}")
                layout = (row["tree"], row["ids"], row["bits"], row["width"], row["orders"])
                reserved = tuple(row[f] for f in ("order_bytes", "level_bytes", "id_bytes",
                                                  "dense_bytes", "tree_bytes", "total_bytes"))
                if phase == "blocks":
                    pool = int(row["order_pool_bytes"])
                    budget = (pool, row["order_slots"])
                    if order_pools.setdefault((*layout, profile), budget) != budget:
                        raise RuntimeError(f"order pool changed for {command}")
                    # All other reservations must agree across storage policies.
                    reserved = (*reserved[:-1], int(row["total_bytes"]) - pool)
                # A historical driver can select a different default order pool.
                reservation_key = (*layout, profile) if phase == "defaults" else layout
                if memory.setdefault(reservation_key, reserved) != reserved:
                    raise RuntimeError(f"reservation changed for {command}")
                samples[(phase, case, *layout, profile)].append(row)
                record = dict(**build, trial=trial, phase=phase, case=case, **row)
                if writer is None:
                    writer = csv.DictWriter(stream, fieldnames=record, lineterminator="\n")
                    writer.writeheader()
                writer.writerow(record)
            stream.flush()
        print(f"completed {trial}/{args.repeat} trials", file=sys.stderr)
    write_summary(build, samples, args.repeat, sys.stdout)


def write_summary(build, samples, repeat, stream):
    writer = None
    for key, rows in sorted(samples.items()):
        phase, case = key[:2]
        control_name = {"blocks": "flat", "staged": "bucket_staggered"}.get(phase, "control")
        baseline = samples[(*key[:-1], control_name)]
        if len(rows) != repeat or len(baseline) != repeat:
            raise RuntimeError("missing or duplicate measurements")
        record = dict(**build, phase=phase, case=case, **summarize(rows, tail=True))
        record["runs_p99_ns"] = "|".join(row["p99_ns"] for row in rows)
        control = [float(r["ns_per_op"]) for r in baseline]
        rates = [t / float(r["ns_per_op"]) - 1 for t, r in zip(control, rows)]
        record["rate_pct"] = round(100 * (statistics.median(control) / record["ns_per_op"] - 1), 2)
        record["paired_rate_pct"] = round(100 * statistics.median(rates), 2)
        record["wins"] = sum(rate > 0 for rate in rates)
        if writer is None:
            writer = csv.DictWriter(stream, fieldnames=record, lineterminator="\n")
            writer.writeheader()
        writer.writerow(record)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="scratch directory for this build")
    parser.add_argument("--suite", choices=("full", "avx2", "cross", "defaults", "blocks", "staged"),
                        default="full")
    parser.add_argument("--baseline", type=Path,
                        help="directory with historical benchmarks and include for --suite=defaults")
    parser.add_argument("--cxx", default="g++")
    parser.add_argument("--arch", help="compiler -march target, defaults to native "
                                       "or x86-64-v3 for avx2")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--repeat", type=int, default=7)
    parser.add_argument("--trace", type=Path, action="append", default=[])
    parser.add_argument("--trace-orders", type=int, default=64)
    parser.add_argument("--perf", action="store_true")
    parser.add_argument("--reuse", action="store_true", help="use binaries already in --out")
    args = parser.parse_args()
    args.arch = args.arch or ("x86-64-v3" if args.suite == "avx2" else "native")
    if args.repeat < 1 or args.repeat % 2 == 0 or args.jobs < 1 or args.cpu < 0:
        parser.error("need a positive odd repetition count, positive jobs and a valid CPU")
    if args.trace_orders < 1 or any(not path.is_file() for path in args.trace):
        parser.error("traces require readable files and positive capacity")
    if (args.suite == "defaults") != (args.baseline is not None):
        parser.error("use --suite=defaults and --baseline together")
    if args.baseline and not ((args.baseline / "benchmarks/order_book.cpp").is_file()
                              and (args.baseline / "include/mazesoba/order_book.hpp").is_file()):
        parser.error("baseline must contain the historical driver and headers")
    args.out.mkdir(parents=True, exist_ok=True)
    matrix = list(cases(args))
    profiles = sorted({executable(p) for *_, variants in matrix for p in variants})
    outputs = {"raw.csv", *profiles}
    if args.suite in ("full", "cross"):
        outputs.update(("fifo.csv", "levels.csv", "random.csv", "ties-2048.csv", "ties-8192.csv"))
    if {path.resolve() for path in args.trace} & {(args.out / f).resolve() for f in outputs}:
        parser.error("choose a scratch directory separate from input traces")
    if not args.reuse:
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(lambda p: compile_profile(args, p), profiles))
    if args.suite in ("full", "cross"):
        lifetimes(args.out / "fifo.csv", True)
        lifetimes(args.out / "levels.csv", False)
        wide_prices(args.out / "random.csv", 0)
        wide_prices(args.out / "ties-2048.csv", 2048)
        wide_prices(args.out / "ties-8192.csv", 8192)
    with (args.out / "raw.csv").open("w") as stream:
        run(args, matrix, stream)


if __name__ == "__main__":
    main()
