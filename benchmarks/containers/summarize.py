#!/usr/bin/env python3
"""Validate a container benchmark CSV and write medians in trial order."""

import argparse
import csv
import sys
from collections import defaultdict


def summarize(rows, trials):
    groups = defaultdict(dict)
    fields = rows.fieldnames
    labels = [name for name in fields[: fields.index("ns_per_unit")] if name != "trial"]
    metrics = fields[fields.index("ns_per_unit") :]
    for row in rows:
        key = tuple(row[name] for name in labels)
        trial = int(row["trial"])
        if trial in groups[key]:
            raise ValueError(f"duplicate trial {trial} for {key}")
        groups[key][trial] = row

    if not groups:
        raise ValueError("no benchmark data")
    for key, samples in sorted(groups.items()):
        if sorted(samples) != list(range(1, trials + 1)):
            raise ValueError(f"expected {trials} trials for {key}")
        result = dict(zip(labels, key), trials=trials)
        for metric in metrics:
            values = [samples[i][metric] for i in range(1, trials + 1)]
            if all(v == "" for v in values):
                result[metric] = ""
            else:
                # Keep the original precision and exact byte counts.
                result[metric] = sorted(values, key=float)[trials // 2]
        for metric in ("ns_per_unit", "p99_ns", "max_ns", "over_100us", "allocations"):
            result[f"runs_{metric}"] = "|".join(samples[i][metric] for i in range(1, trials + 1))
        yield result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=7)
    options = parser.parse_args()
    if options.trials < 1 or options.trials % 2 == 0:
        parser.error("use an odd positive trial count")
    rows = list(summarize(csv.DictReader(sys.stdin), options.trials))
    writer = csv.DictWriter(sys.stdout, rows[0].keys(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)


if __name__ == "__main__":
    main()
