"""Exercise the paired benchmark and independently check its coverage counters."""

import csv
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from window_matrix import BASE, CONTROLS, WORKLOADS, check, check_trace, summaries


def run(*args, reject=False, policies=BASE):
    cmd = [sys.argv[1], "--rounds=2", "--width=4096", "--orders=512", "--ops=32768",
           "--policies=" + ",".join(policies), *args]
    result = subprocess.run(cmd, capture_output=True, text=True)
    if reject:
        if result.returncode != 1 or not result.stderr.startswith("window:"):
            raise AssertionError(result)
        return
    result.check_returncode()
    rows = list(csv.DictReader(result.stdout.splitlines()))
    check(rows, 2, policies)
    assert all(row["order_slots"] == row["orders"] for row in rows)
    return rows


def matrix(work):
    # The matrix requires CPU affinity. The single-case driver can also
    # run on systems without affinity support.
    if not hasattr(os, "sched_getaffinity"):
        return
    script = Path(__file__).resolve().parents[1] / "benchmarks" / "window_matrix.py"
    cmd = [sys.executable, str(script), "--exe", sys.argv[1], "--raw", str(work),
           "--cpu", str(min(os.sched_getaffinity(0))), "--orders=512", "--width=4096",
           "--workload=churn", "--repeat=3", "--ops=512", "--controls"]
    first = subprocess.run(cmd, capture_output=True, text=True, check=True)
    rows = list(csv.DictReader(first.stdout.splitlines()))
    if len(rows) != 8 or {r["group"] for r in rows} != {"main", "input"}:
        raise AssertionError(rows)
    cached = subprocess.run([*cmd, "--resume"], capture_output=True, text=True, check=True)
    if cached.stdout != first.stdout or cached.stderr.count("cached ") != 2:
        raise AssertionError("cache failed to reproduce paired summaries")
    # Keep each round complete, but corrupt the reversal in one pair.
    path = next(work.glob("main-*.csv"))
    records = list(csv.DictReader(path.read_text().splitlines()))
    records[4]["policy"], records[5]["policy"] = records[5]["policy"], records[4]["policy"]
    with path.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=list(records[0]))
        writer.writeheader()
        writer.writerows(records)
    bad = subprocess.run([*cmd, "--resume"], capture_output=True, text=True)
    if not bad.returncode or "unpaired trial order" not in bad.stderr:
        raise AssertionError("accepted a corrupted pair")


def exercise(path):
    trace = f"--trace={path}"
    # Best-level appends bypass the index. Cancelling one of two orders at
    # this price also bypasses it. The final cancellation erases the level.
    path.write_text("B,1,10,5\nB,2,10,1\nS,3,11,2\nC,1\nC,2\n")
    for r in run(trace, "--width=4"):
        if (r["accesses"], r["cache_hits"], r["kept_cancels"], r["live"]) != ("3", "1", "1", "1"):
            raise AssertionError(r)
    path.write_text("B,1,10,1\nS,2,11,4\nB,3,11,3\nS,4,11,1\nB,3,12,3\n")
    for r in run(trace, "--width=4"):
        if (r["fills"], r["partial_fills"], r["kept_fills"], r["live"]) != ("3", "1", "1", "2"):
            raise AssertionError(r)

    # Force the clock past several sampling boundaries, including pauses.
    history = []
    for p in (1000, 3, 2**64 - 2, 95):
        history += [f"B,1,{p},1", f"S,2,{p + 1},1"]
        history += [f"B,3,{p},1", "C,3"] * 128
        history += ["C,1", "C,2"]
    path.write_text("\n".join(history) + "\n")
    for width in (1, 3, 4, 65, 201, 4097):
        rows = run(trace, f"--width={width}", "--input-prefetch=16",
                   policies=(*BASE, "sample8", "confirm1"))
        check_trace(rows, path)
    for text in ("", "C,1", "B,1,10,1\nB,1,11,2", "B,1,2,0", "S,1,2,1\nC,7"):
        path.write_text(text)
        run(trace, reject=True)


def main():
    for workload in WORKLOADS:
        policies = (*BASE, *CONTROLS[2:]) if workload == "packed" else BASE
        rows = run(f"--workload={workload}", policies=policies)
        report = list(summaries(rows, "smoke", policies))
        active = next(r for r in report if r["policy"] == "adaptive")
        if workload in ("wide", "one") and active["moves"] != "0":
            raise AssertionError(active)
        if workload == "packed" and not int(active["entered"]):
            raise AssertionError(active)
        # Fills are at positions 13 and 14 of each cycle. Both the warmup
        # (8192 commands) and the timed pass finish before the next fill.
        if workload == "sweeps" and int(active["fills"]) != 9 * (32768 // 14):
            raise AssertionError(active)
    for option in ("--width=0", "--orders=255", "--rounds=0", "--ops=3", "--hit=101",
                   "--policies=no", "--policies=tree,tree", "--trace=", "--start=12",
                   "--workload=other", "--cpu=4294967295"):
        run(option, reject=True)
    with tempfile.TemporaryDirectory() as work:
        exercise(Path(work) / "history.csv")
        matrix(Path(work) / "raw")


if __name__ == "__main__":
    main()
