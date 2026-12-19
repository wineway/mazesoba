#!/usr/bin/env python3
"""Reproduce the Linux Rocket Lake study in docs/million-order-tail.md."""

import argparse
import bisect
from contextlib import ExitStack
import csv
from pathlib import Path
import random
from statistics import median
import subprocess
import sys
import tempfile

COUNT = 524288
SIZES = ("100000", "1000000")


def save(folder, name, rows):
    if rows:
        with (folder / f"million-tail-{name}.csv").open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=rows[0], lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)


def control(args, trial, cpu, orders, pebs, folder):
    command = [args.bench, f"--cpu={cpu}", f"--orders={orders}", f"--ops={COUNT}",
               "--width=0", "--hit=0"]
    trace = folder / "loads.data"
    if pebs:
        command = ["perf", "record", "-q", "-o", trace, "-e", "cpu/mem-loads,ldlat=4096/Pu",
                   "-c", "1", "-W", "-d", "--", *command]
    output = subprocess.check_output(command, text=True)
    bench = next(csv.DictReader(output.splitlines()))
    row = dict(round=trial, cpu=cpu, orders=orders, mode="pebs" if pebs else "baseline")
    for key in ("ns_per_op", "p50_ns", "p99_ns", "p999_ns", "digest"):
        row[key] = bench[key]
    samples = []
    if pebs:
        script = ["perf", "script", "-i", trace, "-F", "weight,data_src"]
        lines = subprocess.check_output(script, text=True).splitlines()
        samples = [(int(line.split()[-1]), line) for line in lines if line.strip()]
        trace.unlink()
    heavy = [text for weight, text in samples if weight > 20000]
    row.update(samples=len(samples), over_20k=len(heavy),
               ram_20k=sum("RAM hit" in line for line in heavy),
               lfb_20k=sum("LFB/MAB hit" in line for line in heavy),
               max_weight=max((w for w, _ in samples), default=0))
    return row


def run_probes(args, folder, trial, cpus, case, us):
    # Each process writes to its own file after timing. Start a pair only
    # once both are ready, since constructing a book takes longer than a chain.
    paths = [folder / f"{trial}-{cpu}-{case}-{us}.csv" for cpu in cpus]
    if len(cpus) == 1:
        command = [args.probe, str(cpus[0]), case]
        if us:
            command.extend([str(us), args.uncore])
        with paths[0].open("wb") as output:
            subprocess.run(command, stdout=output, check=True)
        return paths

    workloads = ["1000000" if case == "cross" else "large", "large"]
    with ExitStack() as stack:
        jobs = []
        for cpu, path, workload in zip(cpus, paths, workloads):
            command = [args.probe, str(cpu), workload, "--wait"]
            output = stack.enter_context(path.open("wb"))
            jobs.append(stack.enter_context(subprocess.Popen(
                command, stdin=subprocess.PIPE, stderr=subprocess.PIPE, stdout=output)))
        for job in jobs:
            ready = job.stderr.readline()
            if ready != b"ready\n":
                raise RuntimeError(f"probe failed to start: {ready!r}")
        for job in jobs:
            job.stdin.write(b"G")
            job.stdin.close()
        for job in jobs:
            if job.wait():
                raise RuntimeError(job.stderr.read().decode())
    return paths


def cases(args):
    rng = random.Random(0x5a17)
    workloads = [(w, 0) for w in (*SIZES, "btree", "small", "large")]
    if args.uncore:
        workloads.extend([("1000000", 30), ("btree", 30), ("1000000", 250)])
    for trial in range(1, args.rounds + 1):
        work = [([cpu], w, us) for cpu in args.cpus for w, us in workloads]
        work.append((args.cpus, "pair", 0))
        work.append((args.cpus if trial % 2 else args.cpus[::-1], "cross", 0))
        rng.shuffle(work)
        for cpus, case, us in work:
            yield trial, cpus, case, us


def percentile(ordered, per_mille):
    return ordered[(len(ordered) * per_mille + 999) // 1000 - 1]


def median_or_blank(values):
    return median(values) if values else ""


def summarize_windows(key, windows):
    # A time shift preserves each window and the change rate within a run.
    # Also compare just the windows with less than 1 us of overshoot.
    result = dict(key)
    for label, limit in (("", sys.maxsize), ("matched_", key["interval_us"] * 1000 + 1000)):
        hits = [i for i, (w, _, delays) in enumerate(windows) if w < limit and delays]
        rest = [delta for w, delta, delays in windows if w < limit and not delays]
        result[label + "bound_windows"] = len(hits)
        result[label + "bound_changes"] = sum(windows[i][1] != 0 for i in hits)
        result[label + "other_windows"] = len(rest)
        result[label + "other_changes"] = sum(x != 0 for x in rest)
        for offset in (-5, 5):
            result[f"{label}shift_{offset:+}"] = sum(
                windows[(i + offset) % len(windows)][1] != 0 for i in hits)
    for band in (9, 12):
        directions = [delta for _, delta, delays in windows
                      if len(delays) == 1 and delays[0] // 1000 == band]
        result[f"single_{band}"] = len(directions)
        result[f"up_{band}"] = sum(x > 0 for x in directions)
        result[f"down_{band}"] = sum(x < 0 for x in directions)
    return result


def metadata(stream, expected, counter):
    fields = stream.readline().decode().split()[1:]
    info = {key: int(value) for key, value in (item.split("=") for item in fields)}
    if expected is not None and info["digest"] != expected:
        raise ValueError(f"replay digest mismatch in {stream.name}")
    if stream.readline().decode().split(",")[7] != counter:
        raise ValueError(f"expected {counter} in {stream.name}")
    return info


def analyze(path, key, expected, histogram=None):
    elapsed, rest, bound, slow, windows, current = [], [], [], [], [], []
    nine = []
    strict = low_ref = 0
    bands = {"short": [], "nine": [], "twelve": []}
    with path.open("rb") as stream:
        info = metadata(stream, expected, "l3_miss")
        hz = info["hz"]
        for pos, line in enumerate(stream):
            t, ns, ins, cycles, ref, kernel, stall, misses, w, x, y = map(int, line.split(b","))
            if pos == 0:
                start = t
            elif t < last_end:
                raise ValueError(f"overlapping samples in {path}")
            last_end = t + ns
            elapsed.append(ns)
            if ns < 1000:
                bands["short"].append((ins, cycles, stall, misses, kernel))
            elif 9000 <= ns < 10000:
                bands["nine"].append((ins, cycles, stall, misses, kernel))
                nine.append((t, last_end))
                low_ref += kernel == 0 and 10 * ref * 10**9 < 9 * ns * hz
            elif 12000 <= ns < 13000:
                bands["twelve"].append((ins, cycles, stall, misses, kernel))

            # Require both an outstanding L3 demand miss during most user
            # cycles and enough user reference cycles to account for wall time.
            hit = (ns > 5000 and kernel == 0 and 5 * stall >= 4 * cycles > 0
                   and 10 * ref * 10**9 >= 9 * ns * hz)
            if ns > 5000:
                slow.append((ns, pos, hit))
            if hit:
                bound.append((t, last_end))
                current.append(ns)
                strict += 20 * stall >= 19 * cycles
            else:
                rest.append(ns)
            if w:
                windows.append((w, y - x, current))
                current = []
    if len(elapsed) != COUNT or bool(windows) != bool(key["interval_us"]):
        raise ValueError(f"incomplete run in {path}")

    elapsed.sort()
    rest.sort()
    slow.sort()
    if histogram is not None and not key["interval_us"] and key["workload"] == "1000000":
        for ns, _, hit in slow:
            bucket = min(ns // 250, 64) * 250
            entry = histogram.setdefault(bucket, dict(from_ns=bucket, bound=0, other=0))
            entry["bound" if hit else "other"] += 1
    # Stable rank by duration and input order. All qualifying commands
    # exceed 5 us, so shorter commands cannot add any hits to the top 525.
    top = COUNT // 1000 + 1
    result = {**key, **info, "p50_ns": percentile(elapsed, 500),
              "p99_ns": percentile(elapsed, 990), "p999_ns": percentile(elapsed, 999),
              "over_5us": len(slow), "bound": len(bound), "strict": strict,
              "top525_bound": sum(r[2] for r in slow[-top:]),
              "p999_bound": int(len(slow) >= top and slow[-top][2]),
              "nine_bound": sum(hit for ns, _, hit in slow if 9000 <= ns < 10000),
              "nine_low_ref": low_ref,
              "other_p999_ns": percentile(rest, 999)}
    for label, group in bands.items():
        result[label + "_n"] = len(group)
        for col, field in enumerate(("instructions", "cycles", "stall", "misses")):
            result[f"{label}_{field}"] = median_or_blank([r[col] for r in group])
        result[label + "_with_kernel"] = sum(row[4] > 0 for row in group)
    return result, summarize_windows(key, windows) if windows else None, (start, last_end, bound, nine)


def classify_loads(path, expected):
    # The optional binary spends the sixth counter on all outstanding loads.
    # Compare both stall events on the same command, never across replays.
    elapsed = []
    counts = dict(kernel=0, low_ref=0, both=0, l3_only=0, other_load=0, neither=0)
    with path.open("rb") as stream:
        info = metadata(stream, expected, "load_stall")
        for line in stream:
            _, ns, _, cycles, ref, kernel, l3, load, _, _, _ = map(int, line.split(b","))
            elapsed.append(ns)
            if not 9000 <= ns < 10000:
                continue
            if kernel:
                counts["kernel"] += 1
            elif 10 * ref * 10**9 < 9 * ns * info["hz"]:
                counts["low_ref"] += 1
            elif 5 * l3 >= 4 * cycles > 0:
                counts["both" if 5 * load >= 4 * cycles else "l3_only"] += 1
            else:
                counts["other_load" if 5 * load >= 4 * cycles > 0 else "neither"] += 1
    if len(elapsed) != COUNT:
        raise ValueError(f"incomplete run in {path}")
    return {**info, "p999_ns": percentile(sorted(elapsed), 999), "nine_n": sum(counts.values()),
            **counts}


def load_study(args, folder, digest):
    rows = []
    for trial in range(1, args.rounds + 1):
        for cpu in args.cpus:
            path = folder / f"{trial}-{cpu}-loads-0.csv"
            with path.open("wb") as output:
                subprocess.run([args.load_probe, str(cpu), "1000000"], stdout=output, check=True)
            rows.append(dict(round=trial, cpu=cpu, **classify_loads(path, digest)))
            if not args.keep_samples:
                path.unlink()
    save(args.out, "loads", rows)


def overlap(trial, cpus, case, first, second):
    # Restrict both time lines to their common span, leaving space for the
    # shifted control on either side. Intervals are disjoint on each CPU.
    offset = 100_000
    begin = max(first[0], second[0]) + offset
    end = min(first[1], second[1]) - offset
    if end <= begin:
        raise ValueError("no common measurement time between probes")
    right = second[2]
    ends = [u for _, u in right]

    def align(left, shift):
        for t, u in left:
            i = bisect.bisect_right(ends, t + shift)
            if i < len(right) and right[i][0] < u + shift:
                yield abs(right[i][1] - u - shift)

    result = dict(round=trial, case=case, cpu=cpus[0], peer=cpus[1], common_ns=end - begin)
    # Repeat the comparison with *all* 9-10 us observations on the first
    # CPU, without selecting them by PMU counts.
    for prefix, spans in (("", first[2]), ("nine_", first[3])):
        left = [(t, u) for t, u in spans if begin <= t and u <= end]
        gaps = list(align(left, 0))
        result[prefix + "eligible"] = len(left)
        result[prefix + "overlaps"] = len(gaps)
        result[prefix + "minus_100us"] = len(list(align(left, -offset)))
        result[prefix + "plus_100us"] = len(list(align(left, offset)))
        result[prefix + "median_end_gap_ns"] = median_or_blank(gaps)
    return result


def study(args, folder):
    rng = random.Random(12423)
    controls, probes, windows, pairs = [], [], [], []
    expected = {}
    histogram = {}
    for trial in range(1, args.rounds + 1):
        work = [(cpu, size, p) for cpu in args.cpus for size in SIZES
                for p in ((False, True) if args.pebs else (False,))]
        rng.shuffle(work)
        for cpu, size, pebs in work:
            row = control(args, trial, cpu, size, pebs, folder)
            if expected.setdefault(size, int(row["digest"])) != int(row["digest"]):
                raise ValueError("control digests disagree")
            controls.append(row)
    save(args.out, "controls", controls)
    expected["btree"] = expected["1000000"]
    expected["cross"] = expected["1000000"]
    for trial, cpus, case, us in cases(args):
        paths = run_probes(args, folder, trial, cpus, case, us)
        timelines = []
        for cpu, path in zip(cpus, paths):
            workload = "peer" if case == "cross" and cpu == cpus[1] else case
            key = dict(round=trial, cpu=cpu, workload=workload, interval_us=us)
            result, frequency, times = analyze(path, key, expected.get(workload), histogram)
            probes.append(result)
            if frequency:
                windows.append(frequency)
            timelines.append(times)
            print(trial, cpu, workload, us, result["p999_ns"], result["bound"], file=sys.stderr)
            if not args.keep_samples:
                path.unlink()
        if len(cpus) == 2:
            pairs.append(overlap(trial, cpus, case, *timelines))
    save(args.out, "probe", probes)
    save(args.out, "windows", windows)
    save(args.out, "pairs", pairs)
    save(args.out, "histogram", [histogram[k] for k in sorted(histogram)])
    if args.load_probe:
        load_study(args, folder, expected["1000000"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", type=Path, required=True)
    parser.add_argument("--probe", type=Path, required=True)
    parser.add_argument("--load-probe", type=Path, help="probe built with MAZESOBA_TAIL_ALL_LOADS")
    parser.add_argument("--cpus", type=int, nargs=2, required=True, help="two physical cores")
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--uncore", type=Path, help="path to the package current_freq_khz file")
    parser.add_argument("--pebs", action="store_true", help="also record load samples using perf")
    parser.add_argument("--keep-samples", action="store_true",
                        help="keep command CSVs under OUT/raw (about 3.6 GiB for the full study)")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.rounds < 1 or min(args.cpus) < 0 or args.cpus[0] == args.cpus[1]:
        parser.error("specify distinct nonnegative CPUs and a positive round count")
    args.out.mkdir(parents=True, exist_ok=True)
    if args.keep_samples:
        folder = args.out / "raw"
        folder.mkdir()
        study(args, folder)
    else:
        with tempfile.TemporaryDirectory(dir=args.out) as temp:
            study(args, Path(temp))


if __name__ == "__main__":
    main()
