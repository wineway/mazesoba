#!/usr/bin/env python3
"""Run deterministic A/B workloads on one CPU. Output a CSV of per-column medians."""

import argparse
import csv
import itertools
import random
import statistics
import subprocess
import sys
from collections import defaultdict

WIDTHS = ("64/64", "64/128", "128/64", "128/128")
TREES = ("bplus", "btree")


def cases(tail):
    if tail:
        for kind, width in itertools.product(("churn", "sweep"), (0, 8192)):
            yield kind, 100_000, 90, "64/64", width, "auto"
        return
    for n, hit, bits, width in itertools.product(
        (10_000, 100_000, 1_000_000), (0, 50, 90, 99, 100), WIDTHS, (0, 8192)
    ):
        yield "churn", n, hit, bits, width, "auto"
    for kind, bits, width in itertools.product(
        ("post", "cancel", "partial", "fill", "sweep"), WIDTHS, (0, 8192)
    ):
        yield kind, 100_000, 90, bits, width, "auto"
    for width in (512, 2048, 4096, 16384, 65536, 262144, 1048576, 2105344):
        yield "churn", 100_000, 90, "64/64", width, "auto"
    # Compare compiled-out indexing to the compatible, empty dense range.
    for kind in ("churn", "post", "cancel", "partial", "fill", "sweep"):
        yield kind, 100_000, 90, "64/64", 0, "on"
    yield "churn", 100_000, 0, "64/64", 0, "on"


def measure(opts, case):
    kind, n, hit, bits, width, hybrid, tree = case
    cmd = [
        opts.exe,
        f"--cpu={opts.cpu}",
        f"--orders={n}",
        f"--ops={opts.ops}",
        f"--hit={hit}",
        f"--bits={bits}",
        f"--workload={kind}",
        f"--width={width}",
        f"--tree={tree}",
        f"--hybrid={hybrid}",
    ]
    if opts.perf:
        cmd.append("--perf")
    rows = list(csv.DictReader(subprocess.check_output(cmd, text=True).splitlines()))
    expected_hybrid = "on" if hybrid == "on" or width else "off"
    if (
        len(rows) != 1
        or rows[0]["tree"] != tree
        or rows[0]["hybrid"] != expected_hybrid
        or int(rows[0]["width"]) != width
    ):
        raise RuntimeError(f"unexpected output for {cmd}")
    return rows[0]


def summarize(rows, tail=False):
    summary = {}
    for key in rows[0]:
        values = [row[key] for row in rows]
        if key in (
            "cpu", "bits", "workload", "orders", "ops", "hot_pct", "tree", "hybrid",
            "width", "prefetch", "ready_span", "ids", "maker", "start", "fills", "live", "digest", "profile",
        ):
            if len(set(values)) != 1:
                raise RuntimeError(f"inconsistent {key} in repeated measurements")
            summary[key] = values[0]
        elif values[0] == "":
            summary[key] = ""
        else:
            cast = float if key == "ns_per_op" else int
            summary[key] = statistics.median(map(cast, values))
    summary["runs_ns_per_op"] = "|".join(row["ns_per_op"] for row in rows)
    if tail:
        summary["runs_p999_ns"] = "|".join(row["p999_ns"] for row in rows)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exe", default="build/release/mazesoba_bench")
    parser.add_argument("--cpu", required=True, type=int)
    parser.add_argument("--ops", type=int, default=131072)
    parser.add_argument("--repeat", type=int, default=5)
    parser.add_argument("--perf", action="store_true")
    parser.add_argument("--tail", action="store_true",
                        help="focus on 100k churn and sweep, including each run's P99.9")
    args = parser.parse_args()
    if args.repeat < 1 or args.repeat % 2 == 0:
        parser.error("use an odd positive repetition count")

    trials = list(cases(args.tail))
    rng = random.Random(15346 if args.tail else 20261219)
    samples = defaultdict(list)
    digests = {}
    for repetition in range(args.repeat):
        order = trials.copy()
        rng.shuffle(order)
        for case in order:
            # Keep the two tree trials adjacent and randomize which runs first.
            for tree in rng.sample(TREES, len(TREES)):
                trial = (*case, tree)
                row = measure(args, trial)
                # The same trace has to produce the same result across integer
                # widths, tree/bitmap configurations, and repetitions.
                key = case[:3]
                if digests.setdefault(key, row["digest"]) != row["digest"]:
                    raise RuntimeError(f"replay mismatch for {trial}")
                samples[trial].append(row)
        print(f"completed {repetition + 1}/{args.repeat} passes", file=sys.stderr)

    results = [summarize(samples[(*case, tree)], args.tail) for case in trials for tree in TREES]
    writer = csv.DictWriter(sys.stdout, fieldnames=results[0].keys(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(results)


if __name__ == "__main__":
    main()
