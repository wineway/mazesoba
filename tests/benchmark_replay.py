"""Check the command trace reader and both benchmark replay passes."""

import csv
import itertools
import subprocess
import sys
import tempfile
from pathlib import Path


def run(*args, reject=False):
    result = subprocess.run([sys.argv[1], *args], capture_output=True, text=True)
    if reject:
        if result.returncode != 1 or result.stdout or not result.stderr:
            raise AssertionError(result)
        return
    result.check_returncode()
    row, = csv.DictReader(result.stdout.splitlines())
    return row


def exercise(path):
    max_id = (1 << 64) - 1
    maximum = (1 << 128) - 1
    trace = f"--trace={path}"
    # A full batch and a short batch. Reuse IDs, fill twice and cancel a residual.
    path.write_bytes((
        "B,0,99,1\r\nC,0\r\n" * 256
        + f"S,0,101,9\nB,{max_id},101,5\nB,1,101,6\nC,1\nB,1,98,5"
    ).encode())
    digests = set()
    for price, quantity, tree, ids, distance, dense in itertools.product(
        (64, 128), (64, 128), ("btree", "bplus"), ("linear", "grouped"), (0, 3), (False, True)
    ):
        options = ("--width=3", "--start=100") if dense else ()
        row = run(trace, "--orders=2", f"--bits={price}/{quantity}", f"--tree={tree}",
                  f"--ids={ids}", f"--prefetch={distance}", *options)
        assert (row["ops"], row["fills"], row["live"]) == ("517", "2", "1")
        assert row["ids"] == ids and row["prefetch"] == str(distance)
        assert row["profile"] == "control"
        assert row["order_slots"] == "2"
        assert int(row["order_pool_bytes"]) == 2 * int(row["order_bytes"])
        assert row["hybrid"] == ("on" if dense else "off")
        digests.add(row["digest"])
    assert len(digests) == 1

    # Each log ends empty after 128 identical-size trades. A rotate-and-XOR
    # checksum used to give all four streams zero, including swapped IDs.
    periodic = set()
    for price, swap in itertools.product((100, 101), (0, 1)):
        path.write_text("".join(
            f"S,{2*i + swap},{price},1\nB,{2*i + 1 - swap},101,1\n" for i in range(128)
        ))
        row = run(trace, "--orders=1")
        assert row["fills"] == "128" and row["live"] == "0"
        periodic.add(row["digest"])
    assert len(periodic) == 4

    path.write_text(f"S,{max_id},{maximum},{maximum}\nB,0,{maximum},{maximum}\n")
    row = run(trace, "--bits=128/128", "--width=1", f"--start={maximum}", "--orders=1")
    assert row["fills"] == "1" and row["live"] == "0"
    run(trace, "--bits=64/128", reject=True)
    run(trace, "--bits=128/64", reject=True)
    for bad in ("", "X,1", "B,1,10", "B,1,2,0", "S,0,-1,2", "B,1,1.2,2", "C,1,2",
                f"B,{max_id + 1},1,1", f"S,0,{maximum + 1},1", f"S,0,1,{maximum + 1}",
                "C,0", "B,1,10,2\nB,1,10,3", "B,1,10,3\nB,2,9,1"):
        path.write_text(bad)
        run(trace, "--bits=128/128", "--orders=1", reject=True)
    path.write_text("S,1,2,3\n")
    for option in ("--orders=0", "--ops=512", "--width=", "--maker=bid", "--ids=other",
                   "--hit=0", "--live=4096", "--order-slots=99999", "--prefetch=512",
                   "--start=1", "--workload=sweep", "--ready-span=64"):
        run(trace, option, reject=True)
    flat = run(trace, "--orders=11")
    assert flat["order_slots"] == "11" and flat["profile"] == "control"
    for budget, slots in ((0, 28), (11, 11), (40, 40)):
        row = run(trace, "--orders=11", f"--order-slots={budget}")
        assert row["profile"] == "shared_blocks"
        assert row["order_slots"] == str(slots) and row["digest"] == flat["digest"]
        assert int(row["total_bytes"]) - int(row["order_pool_bytes"]) == (
            int(flat["total_bytes"]) - int(flat["order_pool_bytes"]))
    for live in (0, 4095, 8193):
        run("--orders=8192", f"--live={live}", reject=True)
    for maker in ("bid", "ask"):
        row = run("--workload=sweep", f"--maker={maker}", "--ops=512", "--orders=4096")
        assert row["maker"] == maker and row["fills"] == "4096" and row["live"] == "0"
        for workload in ("fifo", "fifo-churn"):
            row = run(f"--workload={workload}", f"--maker={maker}", "--ops=512", "--orders=8192",
                      "--live=4101")
            assert row["maker"] == maker and row["fills"] == "4096" and row["live"] == "4101"
            assert row["hot_pct"] == ""
            assert row["order_slots"] == "8192"
            assert int(row["order_pool_bytes"]) == 8192 * int(row["order_bytes"])
            shared = run(f"--workload={workload}", f"--maker={maker}", "--ops=512",
                         "--orders=8192", "--live=4101", "--order-slots=0")
            assert shared["digest"] == row["digest"] and shared["order_slots"] == "20480"
            assert int(shared["order_pool_bytes"]) > 20480 * int(shared["order_bytes"])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory) / "commands.csv")
