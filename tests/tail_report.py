"""Exercise the tail report arithmetic without a PMU or platform privileges."""

import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
import tail_study as study


def samples(path):
    # One probe-sized pass has 524 ranks above the P99.9 observation.
    assert study.percentile(range(1, study.COUNT + 1), 999) == 523764
    # Use a smaller fixture for counter thresholds and nearest-rank ties.
    study.COUNT = 2000
    rows = [(250, 1000, 250, 0, 100)] * (study.COUNT - 7)
    rows.extend([
        (5000, 1000, 5000, 0, 950),  # wall time must exceed 5 us
        (6500, 1000, 6500, 5, 950),  # kernel cycles
        (9000, 1000, 8099, 0, 950),  # too few user reference cycles
        (9000, 1000, 8100, 0, 799),  # insufficient L3 stalls
        (9250, 1000, 8325, 0, 800),  # exact thresholds, included
        (9500, 1000, 9500, 0, 950),  # also passes the strict test
        (17000, 1000, 17000, 5, 0),  # overflow bin
    ])
    with path.open("w") as out:
        out.write("# digest=42 hz=1000000000\n")
        out.write("start_ns,ns,instructions,cycles,ref_cycles,kernel_cycles,l3_stall,l3_miss,"
                  "window_ns,from_khz,to_khz\n")
        for i, (ns, cycles, ref, kernel, stalls) in enumerate(rows):
            print(i * 20000, ns, 500, cycles, ref, kernel, stalls, 2, 0, 0, 0, sep=",", file=out)
    histogram = {}
    key = dict(workload="1000000", interval_us=0)
    result, windows, times = study.analyze(path, key, 42, histogram)
    assert windows is None and len(times[2]) == 2 and len(times[3]) == 4
    assert result["p999_ns"] == 9250 and result["p999_bound"] == 1
    assert result["over_5us"] == 6 and result["top525_bound"] == 2
    assert result["bound"] == 2 and result["strict"] == 1 and result["nine_bound"] == 2
    assert result["nine_low_ref"] == 1
    assert histogram[16000]["other"] == 1 and histogram[9000]["other"] == 2
    try:
        study.analyze(path, key, 0)
    except ValueError as exc:
        assert "digest" in str(exc)
    else:
        raise AssertionError("accepted mismatched digest")
    try:
        study.classify_loads(path, 42)
    except ValueError as exc:
        assert "load_stall" in str(exc)
    else:
        raise AssertionError("confused a retired load count with stall cycles")
    path.write_text(path.read_text().replace("l3_miss", "load_stall").replace(
        ",2,0,0,0\n", ",950,0,0,0\n"))
    result = study.classify_loads(path, 42)
    assert result["nine_n"] == 4 and result["both"] == 2
    assert result["low_ref"] == result["other_load"] == 1


def controls():
    windows = [(30100, 0, [])] * 12
    windows[0] = (30999, 100000, [9090])
    windows[1] = (31000, -100000, [12000])
    windows[7] = (30100, 100000, [])
    data = study.summarize_windows(dict(interval_us=30), windows)
    assert data["bound_changes"] == 2 and data["matched_bound_changes"] == 1
    assert data["other_changes"] == 1 and data["matched_other_windows"] == 10
    assert data["shift_-5"] == 1 and data["shift_+5"] == 0
    assert data["up_9"] == data["down_12"] == 1

    # Trim both edges and treat intervals as half-open.
    left = [(10, 9000), (200000, 209000), (300000, 309000), (420000, 429000)]
    right = [(191000, 200000), (209000, 218000), (300001, 309003)]
    pair = study.overlap(1, [5, 6], "pair", (0, 500000, left, left), (0, 500000, right, []))
    assert pair["eligible"] == 2 and pair["overlaps"] == pair["nine_overlaps"] == 1
    assert pair["median_end_gap_ns"] == 3 and pair["plus_100us"] == 1


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        samples(Path(folder) / "samples.csv")
    controls()
