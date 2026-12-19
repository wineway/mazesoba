#!/usr/bin/env python3
"""Compare index policies on paired command streams, with optional historical builds."""

import argparse
import csv
import itertools
import random
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

from matrix import summarize


def cases(args):
    # Keep the input and the benchmark driver fixed within each comparison.
    def policies(distances):
        return [
            (f"{ids}-{d}", args.exe, [f"--ids={ids}", f"--prefetch={d}"])
            for ids, d in itertools.product(("linear", "grouped"), distances)
        ]

    for n in (100_000, 1_000_000):
        yield f"churn-{n}", [
            "--workload=churn", f"--orders={n}", "--ops=524288", "--width=8192"
        ], policies((0, 2, 4, 8, 16))

    for tree, width in itertools.product(("bplus", "btree"), (0, 4096, 8192)):
        flags = ["--workload=sweep", "--orders=100000", "--ops=131072",
                 f"--tree={tree}", f"--width={width}"]
        for side in ("ask", "bid"):
            yield f"sweep-{side}-{tree}-{width}", flags + [f"--maker={side}"], policies((0, 8))
        if args.price_pair:
            before, after = args.price_pair
            yield f"price-ask-{tree}-{width}", flags, [
                ("before", before, []), ("after", after, [])
            ]

    for number, path in enumerate(args.trace, 1):
        yield f"trace-{number}", [
            f"--trace={path}", f"--orders={args.trace_orders}", "--width=0"
        ], policies((0, 4, 8))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exe", type=Path, default=Path("build/release/mazesoba_bench"))
    parser.add_argument("--price-pair", type=Path, nargs=2, metavar=("BEFORE", "AFTER"),
                        help="baseline driver built against two revisions of the library")
    parser.add_argument("--trace", type=Path, action="append", default=[])
    parser.add_argument("--trace-orders", type=int, default=64)
    parser.add_argument("--cpu", required=True, type=int)
    parser.add_argument("--repeat", type=int, default=7)
    parser.add_argument("--perf", action="store_true")
    args = parser.parse_args()
    if args.repeat < 1 or args.repeat % 2 == 0:
        parser.error("use an odd positive repetition count")

    rng = random.Random(20261220)
    matrix = list(cases(args))
    samples = defaultdict(list)
    digests = {}
    for trial in range(args.repeat):
        for name, flags, variants in rng.sample(matrix, len(matrix)):
            for label, exe, options in rng.sample(variants, len(variants)):
                cmd = [str(exe), f"--cpu={args.cpu}", *flags, *options]
                if args.perf:
                    cmd.append("--perf")
                raw = subprocess.check_output(cmd, text=True)
                row, = csv.DictReader(raw.splitlines())
                if options and label != f"{row['ids']}-{row['prefetch']}":
                    raise RuntimeError(f"wrong ID policy or lookahead for {name} {label}")
                # Width and tree choice must also leave the trade stream unchanged.
                key = tuple(name.split("-")[:2])
                digest = row["digest"], row.get("fills"), row.get("live")
                if digests.setdefault(key, digest) != digest:
                    raise RuntimeError(f"replay mismatch for {name} {label}")
                samples[name, label].append(row)
        print(f"completed {trial + 1}/{args.repeat} trials", file=sys.stderr)

    fields = ("cpu", "orders", "ops", "ns_per_op", "p50_ns", "p99_ns", "p999_ns",
              "id_bytes", "total_bytes", "cycles", "instructions", "branch_misses",
              "digest", "runs_ns_per_op", "runs_p999_ns")
    writer = csv.DictWriter(sys.stdout, ("workload", "variant", *fields), lineterminator="\n")
    writer.writeheader()
    for (name, label), rows in sorted(samples.items()):
        summary = summarize(rows, tail=True)
        writer.writerow(dict(workload=name, variant=label, **{k: summary[k] for k in fields}))


if __name__ == "__main__":
    main()
