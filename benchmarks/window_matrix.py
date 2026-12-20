#!/usr/bin/env python3
"""Run paired sliding-window experiments. Write per-policy medians to stdout."""

import argparse
import csv
import hashlib
import itertools
import random
import statistics
import subprocess
import sys
from collections import Counter
from pathlib import Path

from window_coverage import accesses, coverage

WORKLOADS = ("churn", "cold", "drift", "oscillate", "jump1", "jump10", "jump1000",
             "packed", "wide", "one", "sweeps")
BASE = ("tree", "fixed", "manual", "adaptive")
CONTROLS = ("fixed", "adaptive", "sample8", "confirm1", "pace1", "pace4")
TUNING = ("fixed", "adaptive", "sample128", "confirm8")
DISCONTINUOUS = ("oscillate", "jump1", "jump10", "jump1000", "packed")
TIMING = ("ns_per_op", "ops_per_s", "p50", "p99", "p999", "p9999", "max",
          "move_p50", "move_p99", "move_p999", "move_p9999", "move_max")
COUNTERS = ("cycles", "instructions", "cache_references", "cache_misses", "branches",
            "branch_misses")


def check(rows, rounds, policies):
    expected = Counter(itertools.product(range(1, rounds + 1), policies))
    if Counter((int(r["round"]), r["policy"]) for r in rows) != expected:
        raise ValueError("missing or duplicate measurements")
    previous = []
    for number in range(1, rounds + 1):
        trial = [r for r in rows if int(r["round"]) == number]
        if [int(r["position"]) for r in trial] != list(range(1, len(policies) + 1)):
            raise ValueError("invalid trial positions")
        order = [r["policy"] for r in trial]
        if number % 2 == 0 and order != previous[::-1]:
            raise ValueError("unpaired trial order")
        previous = order
    shared = ("cpu", "workload", "orders", "ops", "hot_pct", "width", "start", "input_prefetch",
              "digest", "live", "fills", "accesses", "cache_hits", "kept_cancels",
              "partial_fills", "kept_fills")
    if any(len({r[field] for r in rows}) != 1 for field in shared):
        raise ValueError("input or logical replay mismatch")
    for r in rows:
        if not (int(r["both"]) <= min(int(r["entered"]), int(r["left"])) and
                int(r["entered"]) + int(r["left"]) - int(r["both"]) <= int(r["moves"])
                <= int(r["ops"]) and int(r["dense"]) <= int(r["accesses"])):
            raise ValueError("invalid crossing or coverage counts")
        if r["policy"] in ("tree", "fixed", "manual") and r["moves"] != "0":
            raise ValueError("stationary policy moved")
    by_policy = {r["policy"]: r for r in rows}
    for first, second in (("fixed", "manual"), ("adaptive", "pace1")):
        if first in by_policy and second in by_policy:
            for key in ("dense", "final", "entered", "left", "moves", "lag_sum"):
                if by_policy[first][key] != by_policy[second][key]:
                    raise ValueError(f"{key} differs for {first} and {second}")


def summaries(rows, group, policies):
    baseline = {r["round"]: r for r in rows if r["policy"] == "fixed"}
    for policy in policies:
        sample = sorted((r for r in rows if r["policy"] == policy), key=lambda r: int(r["round"]))
        first = sample[0]
        out = {"group": group, "rounds": len(sample)}
        for key, value in first.items():
            if key in ("round", "position"):
                continue
            if key in TIMING:
                out[key] = statistics.median(float(r[key]) if key == "ns_per_op" else int(r[key])
                                             for r in sample)
            elif key in COUNTERS:
                out[key + "_per_op"] = round(statistics.median(
                    int(r[key]) / int(r["ops"]) for r in sample), 4) if value else ""
            elif any(r[key] != value for r in sample):
                raise ValueError(f"{policy} changed {key} between trials")
            else:
                out[key] = value
        for key in ("ops_per_s", "p999"):
            out["runs_" + key] = " ".join(r[key] for r in sample)
            relative = [int(r[key]) / int(baseline[r["round"]][key]) for r in sample]
            out["paired_" + key + "_pct"] = round(100 * (statistics.median(relative) - 1), 2)
        out["wins"] = sum(int(r["ops_per_s"]) > int(baseline[r["round"]]["ops_per_s"])
                          for r in sample)
        out["coverage_pct"] = (round(100 * int(first["dense"]) / int(first["accesses"]), 3)
                               if int(first["accesses"]) else "")
        out["moves_per_10k"] = round(10000 * int(first["moves"]) / int(first["ops"]), 3)
        yield out


def cases(args):
    for n, width, kind in itertools.product(args.orders, args.width, args.workload):
        flags = [f"--orders={n}", f"--width={width}", f"--workload={kind}", f"--ops={args.ops}"]
        if args.tuning:
            yield "tuning", TUNING, flags, None
            continue
        yield "main", BASE, flags, None
        if args.controls and n == 100000 and width == 8192 and kind in (
                "drift", "packed", "oscillate", "jump1000"):
            yield "tracking", CONTROLS, flags, None
        # At 100k the sequential command stream can dominate the latency
        # tail during jumps. Compare these paths with the same input hint.
        if args.controls and (kind in ("churn", "drift") or
                              (n == 100000 and kind in DISCONTINUOUS)):
            yield "input", BASE, [*flags, "--input-prefetch=16"], None
    traced = TUNING if args.tuning else (*BASE, "sample8", "confirm1") if args.controls else BASE
    for path, width in itertools.product(args.trace, dict.fromkeys((*args.width, 32768))):
        yield path.stem, traced, [f"--trace={path}", f"--width={width}",
                                  f"--orders={args.trace_orders}"], path


def check_trace(rows, path):
    """Cross-check the engine and the ordered maps against the offline Python scan."""
    initial = int(rows[0]["start"])
    events = list(accesses(path))
    settings = {"adaptive": (64, 3), "sample8": (8, 3), "confirm1": (64, 1),
                "sample128": (128, 3), "confirm8": (64, 8)}
    results = {key: coverage(events, initial, int(rows[0]["width"]), *options)
               for key, options in settings.items()}
    for r in rows:
        moving = r["policy"] in settings
        calls, _, hits, steps, final = results.get(r["policy"], results["adaptive"])
        observed = tuple(int(r[key]) for key in ("accesses", "dense", "moves", "final"))
        expected = (calls, hits["sliding" if moving else "fixed"], steps if moving else 0,
                    final if moving else initial)
        if r["policy"] != "tree" and observed != expected:
            raise ValueError(f"{path} {r['policy']} disagrees with offline scan")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exe", type=Path)
    parser.add_argument("--raw", type=Path, help="keep one CSV per completed case")
    parser.add_argument("--resume", action="store_true", help="reuse matching completed cases")
    parser.add_argument("--workload", choices=WORKLOADS, nargs="+", default=WORKLOADS)
    parser.add_argument("--orders", type=int, nargs="+", default=(100000, 1000000))
    parser.add_argument("--width", type=int, nargs="+", default=(4096, 8192, 16384))
    parser.add_argument("--trace", type=Path, action="append", default=[],
                        help="additional uncrossed add/delete history")
    parser.add_argument("--trace-orders", type=int, default=64)
    parser.add_argument("--cpu", required=True, type=int)
    parser.add_argument("--repeat", type=int, default=7)
    parser.add_argument("--ops", type=int, default=1048576)
    parser.add_argument("--perf", action="store_true")
    variants = parser.add_mutually_exclusive_group()
    variants.add_argument("--controls", action="store_true", help="add input and tracking controls")
    variants.add_argument("--tuning", action="store_true", help="test slower tracking in a separate build")
    args = parser.parse_args()
    if not args.exe:
        suffix = "tuning" if args.tuning else "bench"
        args.exe = Path(f"build/release/mazesoba_window_{suffix}")
    if args.repeat < 1 or args.repeat % 2 == 0:
        parser.error("use a positive odd repetition count")
    if args.resume and not args.raw:
        parser.error("--resume requires --raw")
    if args.raw:
        args.raw.mkdir(parents=True, exist_ok=True)
    binary = hashlib.sha256(args.exe.read_bytes())
    matrix = list(cases(args))
    random.Random(20261220).shuffle(matrix)
    report = []
    for i, (group, policies, flags, trace) in enumerate(matrix, 1):
        cmd = [str(args.exe), f"--cpu={args.cpu}", f"--rounds={args.repeat}",
               "--policies=" + ",".join(policies), *flags]
        if args.perf:
            cmd.append("--perf")
        key = binary.copy()
        key.update("\0".join(cmd).encode())
        if trace:
            key.update(trace.read_bytes())
        path = args.raw / f"{group}-{key.hexdigest()[:16]}.csv" if args.raw else None
        cached = args.resume and path.is_file()
        if cached:
            output = path.read_text()
        else:
            output = subprocess.check_output(cmd, text=True)
        rows = list(csv.DictReader(output.splitlines()))
        check(rows, args.repeat, policies)
        if trace:
            check_trace(rows, trace)
        report.extend(summaries(rows, group, policies))
        if path and not cached:
            path.with_suffix(".tmp").write_text(output)
            path.with_suffix(".tmp").replace(path)
        source = "cached " if cached else ""
        print(f"{i}/{len(matrix)} {source}{group} {' '.join(flags)}", file=sys.stderr, flush=True)
    writer = csv.DictWriter(sys.stdout, fieldnames=list(report[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(sorted(report, key=lambda r: (
        r["group"], r["workload"], int(r["orders"]), int(r["width"]), r["policy"])))


if __name__ == "__main__":
    main()
