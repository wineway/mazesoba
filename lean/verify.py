"""Audit the proofs and compare C++ with the logical, bounded and storage models."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import os
from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile


LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent
ORACLE = LEAN / ".lake/build/bin/oracle"
DRIVERS = ("exhaustive", "differential", "lean_replay")
STORAGE = LEAN / ".lake/build/bin/storageCheck"
WINDOW = LEAN / ".lake/build/bin/windowCheck"
PREFETCH = LEAN / ".lake/build/bin/prefetchCheck"
WIDTHS = set(product(("64", "128"), repeat=2))


def run(*args, cwd=ROOT):
    subprocess.run(args, cwd=cwd, check=True)


def audit(clean):
    pin = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=LEAN, text=True)
    if f"version {pin}," not in version:
        raise RuntimeError(f"expected Lean {pin}, got {version.strip()}")
    print(version.strip(), flush=True)
    if clean:
        run("lake", "clean", cwd=LEAN)
    run("lake", "build", cwd=LEAN)
    run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean", cwd=LEAN)
    run(LEAN / ".lake/build/bin/policyCheck", cwd=LEAN)


def checkpoint(header, row):
    """Turn a previously matched book observation into a standalone restore."""
    state = row.partition(" B ")[2].partition(" F ")[0].rstrip()
    size, _, _, *entries = state.split()
    fields = " ".join([size, *entries])
    return f"S 1 {header[3:].strip()} {fields}| E 0 B {state}\n"


def coverage(path, driver):
    """Detect dropped states, commands, checkpoints or boundary cases."""
    entries = {f"{i} {d} {p} {q}" for i, d, p, q in
               product(range(3), range(2), range(1, 4), range(1, 3))}
    commands = {f"L {o}" for o in entries} | {f"C {i}" for i in range(3)}
    edges = defaultdict(lambda: defaultdict(set))
    codes = defaultdict(Counter)
    fills = defaultdict(Counter)
    random, restarts, counts = Counter(), Counter(), Counter()
    errors, batches = set(), set()
    previous = None
    with path.open(encoding="ascii") as stream:
        for line in stream:
            action, _, observation = line.partition("|")
            kind = action[0]
            counts[kind] += 1
            if kind == "V":
                version, pp, qp, p, q, capacity = action.split()
                if version != "V1" or (p, q) not in WIDTHS:
                    raise ValueError(action)
                widths = p, q
                header = line
                state = None
                continue
            if kind == "S":
                error = int(observation.split(maxsplit=2)[1])
                errors.add(error)
                if driver == "exhaustive":
                    orders = action.split()[8:]
                    if ((pp, qp, capacity) != ("0", "0", "2") or error
                            or any(" ".join(orders[i:i+4]) not in entries
                                   for i in range(0, len(orders), 4))):
                        raise ValueError(action)
                    state = action
                elif driver == "differential":
                    if not previous or line != checkpoint(header, previous):
                        raise ValueError("restored state differs from the preceding book")
                    restarts[widths, int(capacity)] += 1
            elif kind == "A":
                batches.add(action.count(" L ") + action.count(" C "))
            elif kind in ("L", "C"):
                if driver == "exhaustive":
                    if not state:
                        raise ValueError("missing initial snapshot")
                    edges[widths][state].add(action)
                    state = None
                    codes[widths][int(observation.partition(" R ")[2].split()[0])] += 1
                    fills[widths][observation.count(" T ")] += 1
                elif driver == "differential":
                    random[widths, int(capacity)] += 1
            else:
                raise ValueError(action)
            previous = line
    if driver == "exhaustive":
        if counts["V"] != 397 * 39 * 4 or counts["S"] != counts["V"]:
            raise ValueError(f"unexpected finite case counts {counts}")
        for w in WIDTHS:
            if (len(edges[w]) != 397 or any(cs != commands for cs in edges[w].values())
                    or codes[w] != {0: 2628, 1: 756, 5: 9072, 6: 435, 7: 2592}
                    or fills[w] != {0: 13467, 1: 1776, 2: 240}):
                raise ValueError(f"incomplete finite domain for widths {w}")
    elif driver == "differential":
        steps = {1: 2000, 13: 5000, 128: 15000, 257: 10000}
        expected = {(w, n): size for w in WIDTHS for n, size in steps.items()}
        if (random != expected or restarts != dict.fromkeys(expected, 1)
                or counts["V"] != 2 * len(expected)):
            raise ValueError(f"incomplete random logs {counts}")
    elif (errors != set(range(8)) or not {0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 65} <= batches
          or counts["A"] != 21 * 2 + 8 * 13 * 2 or counts["S"] != 21 + 17
          or counts["L"] + counts["C"] != 64):
        raise ValueError(f"incomplete restore or ready-span cases {counts}")
    return sum(counts.values()) - counts["V"]


def oracle(path):
    return subprocess.run([ORACLE, path], text=True, capture_output=True)


def divergence(message):
    return re.search(r":(\d+) \(case starts at (\d+)\) (.*)", message, re.DOTALL)


def save_failure(path, message, directory):
    """Retain the first divergent prefix and replay a smaller case before saving it."""
    match = divergence(message)
    if not match:
        return
    end, start = map(int, match.group(1, 2))
    prefix = directory / "lean-failure.txt"
    previous = None
    with path.open(encoding="ascii") as source, prefix.open("w", encoding="ascii") as dest:
        for i, line in enumerate(source, 1):
            if i < start:
                continue
            dest.write(line)
            if i == start:
                header = line
            elif i == end:
                break
            else:
                previous = line
    if previous and end - start > 2:
        # Keep the whole failing ready span, including callback order.
        candidate = path.with_suffix(".candidate")
        candidate.write_text(header + checkpoint(header, previous) + line, encoding="ascii")
        check = oracle(candidate)
        reduced = divergence(check.stderr)
        if check.returncode and reduced and reduced[3] == match[3]:
            candidate.replace(directory / "lean-reduced.txt")
            return directory / "lean-reduced.txt"
    return prefix


def reject_corruption(path, directory):
    # A FIFO swap preserves both volume and the final book.
    rows = path.read_text(encoding="ascii").splitlines(keepends=True)
    left = " T 2 1 2 1 T 0 1 2 1"
    right = " T 0 1 2 1 T 2 1 2 1"
    i = next(i for i, row in enumerate(rows) if left in row)
    swapped = "".join(rows[:i]) + rows[i].replace(left, right, 1)
    broken = directory / "invalid.txt"
    cases = [(swapped, "C++ ")]
    for bits in (64, 128):
        header = f"V1 0 0 {bits} {bits} 1\n"
        for field in (f"{2**bits} 1", f"1 {2**bits}"):
            cases.append((header + f"L 1 0 {field}| invalid\n", f"integer exceeds {bits} bits"))
    cases.extend([
        (f"V1 0 0 64 64 1\nC {2**64}| invalid\n", "integer exceeds 64 bits"),
        ("V1 0 0 64 64 1\nL 0 256 1 1| invalid\n", "integer exceeds 8 bits"),
        ("V1 20 0 64 128 1\n", "invalid configuration"),
        ("V1 0 39 64 128 1\n", "invalid configuration"),
        ("V1 0 0 64 128 0\n", "invalid configuration"),
    ])
    for fixture, expected in cases:
        broken.write_text(fixture, encoding="ascii")
        test = oracle(broken)
        if test.returncode == 0 or expected not in test.stderr:
            raise RuntimeError(f"negative control failed\n{test.stderr}")
        if fixture == swapped:
            reduced = save_failure(broken, test.stderr, directory)
            if not reduced or len(reduced.read_text().splitlines()) != 3:
                raise RuntimeError("failed to reduce the FIFO regression")


def export(driver, path):
    """On a C++ disagreement replay both observations from the same last good book."""
    result = subprocess.run([driver, "--lean-trace", path], stderr=subprocess.PIPE, text=True)
    if not result.returncode:
        return
    before, marker, data = result.stderr.partition("BEGIN MAZESOBA MISMATCH\n")
    if not marker or "END MAZESOBA MISMATCH" not in data:
        raise RuntimeError(f"{driver} exited with {result.returncode}\n{result.stderr}")
    header, snapshot, engine, reference = data.partition("END MAZESOBA MISMATCH")[0].splitlines()
    report = [before, f"{driver} disagrees with the reference"]
    for name, row in [("engine", engine), ("reference", reference)]:
        saved = ROOT / f"build/lean-{name}.txt"
        saved.write_text(f"{header}\n{snapshot}\n{row}\n", encoding="ascii")
        check = oracle(saved)
        report.append(f"{name} {row}\n{check.stderr or check.stdout}")
    raise RuntimeError("\n".join(report))


def compare_prefetch(binaries, directory):
    """Check per-command prefetch destinations alongside callbacks and the final book."""
    path = directory / "prefetch.txt"
    run(binaries / "mazesoba_lean_prefetch", "--lean-trace", path)
    rows = path.read_text(encoding="ascii").splitlines()
    cases, flags, totals = {}, set(), Counter()
    for i, line in enumerate(rows):
        header, targets, commands, _ = line.split("|")
        _, mode, schedule, shared, enabled, lanes = header.split()
        n = commands.count(" L ") + commands.count(" C ")
        key = int(mode), int(schedule), int(shared), n
        if key in cases or targets.count(" .") != n:
            raise ValueError(f"invalid prefetch case {key}")
        cases[key] = i
        flags.add((enabled, lanes))
        totals.update(token[0] for token in targets.split())
    sizes = [0, 1, 7, 8, 9, 15, 16, 17, *range(31, 42), 63, 64, 65, 511, 512, 513]
    if len(flags) != 1 or set(cases) != set(product(range(2), range(4), range(2), sizes)):
        raise ValueError("incomplete prefetch matrix")
    enabled, lanes = flags.pop()
    check = subprocess.run([PREFETCH, path], text=True, capture_output=True)
    if check.returncode or check.stdout.strip() != f"{path}: {len(rows)} prefetch spans matched":
        saved = ROOT / "build/lean-prefetch.txt"
        saved.write_bytes(path.read_bytes())
        raise RuntimeError(f"replay with {PREFETCH} {saved}\n{check.stderr}")

    # Change only the addresses. The matching observations stay byte-identical.
    header, targets, commands, observed = rows[cases[1, 3, 0, 32]].split("|")
    controls = [("extra group", " G0" + targets)]
    if enabled == "1":
        # Index 8 rechecks a tag after a trade and slot reuse. The full ID differs.
        per_command = targets.split(" .")
        if " O" in per_command[8] or " L" in per_command[8]:
            raise ValueError("collision control did not skip link prefetch")
        per_command[8] += " L1"
        controls.extend([
            ("ID mismatch", " .".join(per_command)),
            ("missing level", targets.replace(" L0", "", 1)),
            ("wrong slot", targets.replace(" O0", " O1", 1)),
            ("neighbor order", targets.replace(" O1 O3", " O3 O1", 1)),
            ("command boundary", targets.replace(" O0 .", " . O0", 1)),
        ])
    bad = directory / "corrupt-prefetch.txt"
    for label, corrupt in controls:
        if corrupt == targets:
            raise ValueError(f"missing prefetch control {label}")
        bad.write_text("|".join([header, corrupt, commands, observed]) + "\n", encoding="ascii")
        test = subprocess.run([PREFETCH, bad], text=True, capture_output=True)
        if not test.returncode or ":1 prefetch mismatch at command" not in test.stderr:
            raise RuntimeError(f"prefetch control failed for {label}\n{test.stderr}")
    print(f"prefetch matched {len(rows)} spans, {totals['.']:,} commands, "
          f"{totals['G']:,} groups, {totals['O']:,} orders and {totals['L']:,} levels "
          f"with hash width {lanes} and rejected {len(controls)} negative controls", flush=True)


def compare_storage(binaries, directory):
    """Check internal structure observations, including mutation counts and both extrema."""
    path = directory / "structures.txt"
    run(binaries / "mazesoba_lean_storage", "--lean-trace", path)
    rows = path.read_text(encoding="ascii").splitlines(keepends=True)
    counts = {}
    headers = {}
    header = None
    for i, line in enumerate(rows):
        op, *fields = line.split()
        if op in ("T", "D", "B", "O"):
            header = (op, *fields[:2]) if op in ("T", "O") else (op, fields[0])
            if header in counts:
                raise ValueError(f"duplicate storage case {header}")
            headers[header] = i
            counts[header] = Counter()
        elif header is None:
            raise ValueError("missing storage header")
        else:
            counts[header][op] += 1
    expected = {("T", tree, bits): Counter(I=1280, H=1024, V=28, E=598, L=341, R=341)
                for tree, bits in product(("bplus", "btree"), ("64", "128"))}
    for table in ("linear", "grouped"):
        expected["D", table] = Counter(I=56, E=56, Q=81)
    for width in (0, 1, 63, 64, 65, 4096, 4097, 262145, 16777217):
        points = {0, 1, 63, 64, 65, 4095, 4096, 262143, 262144, width - 1}
        size = sum(0 <= x < width for x in points)
        reset = int(width > 1)
        pops = size - reset
        totals = Counter(Q=1, S=size, Z=reset, L=(pops + 1) // 2, R=pops // 2)
        expected["B", str(width)] = +totals
    compact = [*range(1, 10), 15, 16, 17, 511, 512, 513, 32777]
    budgets = [(n, n) for n in compact] + [(4, 0), (35, 0), (513, 0), (35, 36), (35, 79)]
    for n, k in budgets:
        extra = 2 if n > 1 else 0
        expected["O", str(n), str(k)] = Counter(A=3 * n + n // 2 + 1 + extra,
                                                 F=2 * n + n // 2 + 2 + extra, C=1)
    if counts != expected:
        raise ValueError(f"incomplete storage traces {counts}")
    check = subprocess.run([STORAGE, path], text=True, capture_output=True)
    if check.returncode:
        saved = ROOT / "build/lean-structures.txt"
        saved.write_bytes(path.read_bytes())
        raise RuntimeError(f"replay with {STORAGE} {saved}\n{check.stderr}")
    if check.stdout.strip() != f"{path}: {len(rows)} structure records matched":
        raise RuntimeError(check.stdout)
    # Each corrupt observation must fail at the changed row, before section-end checks.
    for header, offset, column, reason in [
        (("T", "bplus", "64"), 1, 2, "tree node count mismatch"),
        (("T", "btree", "128"), 1, 4, "tree endpoint mismatch"),
        (("D", "linear"), 1, 3, "vacant bucket mismatch"),
        (("D", "grouped"), 1, 5, "stored maker hint mismatch"),
        (("B", "65"), 1, 2, "bitmap best mismatch"),
        (("O", "35", "0"), 0, 3, "order budget mismatch"),
        # The first two orders each open a block. Corrupt the first borrowed slot.
        (("O", "4", "0"), 3, 2, "order slot mismatch"),
        (("O", "9", "9"), 10, 2, "order release mismatch"),
        # A valid tail must still consume the only deferred vacancy.
        (("O", "9", "9"), 11, 2, "order slot mismatch"),
    ]:
        start = headers[header]
        fields = rows[start + offset].split()
        fields[column] = str(int(fields[column]) + 1)
        bad = directory / "corrupt-structure.txt"
        prefix = "".join(rows[start:start + offset])
        bad.write_text(prefix + " ".join(fields) + "\n", encoding="ascii")
        check = subprocess.run([STORAGE, bad], text=True, capture_output=True)
        if not check.returncode or f":{offset + 1} {reason}" not in check.stderr:
            raise RuntimeError(f"structure negative control failed for {header}\n{check.stderr}")
    print(f"storage matched {len(rows):,} records including {len(counts)} case headers", flush=True)


def compare_windows(binaries, directory):
    """Check movements, physical heads, row order and adaptive decisions independently."""
    path = directory / "windows.txt"
    run(binaries / "mazesoba_lean_window", "--lean-trace", path)
    rows = path.read_text(encoding="ascii").splitlines()
    counts = Counter()
    headers = {}
    header = None
    for i, row in enumerate(rows):
        kind, *args = row.split()
        if kind in ("W", "A"):
            header = tuple([kind, *args[:2]] if kind == "W" else [kind, *args])
            if header in headers:
                raise ValueError(f"duplicate window case {row}")
            headers[header] = i
        elif header is None or kind != ("M" if header[0] == "W" else "C"):
            raise ValueError(f"invalid window record {row}")
        else:
            counts[header] += 1
    widths = (0, 1, 2, 8, 63, 64, 65, 201, 4095, 4096, 4097, 8192)
    expected = {("W", bits, str(w)): 128 for bits, w in product(("64", "128"), widths)}
    for bits, interval, streak in [(64, 64, 3), (128, 64, 3), (64, 2, 2), (128, 1, 1)]:
        for width in (0, 3, 4, 65, 4097):
            expected["A", str(bits), str(width), "100", str(interval), str(streak)] = 2040
    if counts != expected:
        raise ValueError(f"incomplete window traces {counts}")
    commands = [row for row in rows if row.startswith("C ")]
    results = Counter(row.partition(" R ")[2].split()[0] for row in commands)
    fills = Counter(row.count(" T ") for row in commands)
    if results != {"0": 33160, "1": 4600, "3": 40, "5": 40, "6": 2920, "7": 40} or \
            fills != {0: 12880, 1: 27840, 8: 40, 9: 40}:
        raise ValueError(f"window command coverage changed {results}, {fills}")
    check = subprocess.run([WINDOW, path], text=True, capture_output=True)
    if check.returncode or check.stdout.strip() != f"{path}: {len(rows)} window records matched":
        saved = ROOT / "build/lean-windows.txt"
        saved.write_bytes(path.read_bytes())
        raise RuntimeError(f"replay with {WINDOW} {saved}\n{check.stderr}")

    def corrupt(end, field, error, replacement=None):
        start = max(i for i in headers.values() if i < end)
        values = rows[end].split()
        values[field] = str(int(values[field]) + 1) if replacement is None else replacement
        bad = directory / "corrupt-window.txt"
        bad.write_text("\n".join([*rows[start:end], " ".join(values)]) + "\n", encoding="ascii")
        check = subprocess.run([WINDOW, bad], text=True, capture_output=True)
        if not check.returncode or f":{end - start + 1} window {error} mismatch" not in check.stderr:
            raise RuntimeError(f"window control failed at {end + 1}, field {field}\n{check.stderr}")

    corrupt(headers["W", "128", "8"] + 1, 3, "movement")
    corrupt(headers["W", "64", "8"] + 1, 5, "crossing")
    corrupt(headers["W", "128", "4097"] + 1, 10, "order")
    first = headers["A", "64", "65", "100", "64", "3"] + 1
    corrupt(first, 1, "tracking")
    values = rows[first].split()
    # Status, best bid, FIFO quantity, ID lookup.
    for token, offset in [("R", 1), ("B", 2), ("B", 7), ("F", 5)]:
        corrupt(first, values.index(token) + offset, "observation")
    sweep = next(i for i, row in enumerate(rows) if row.count(" T ") == 9)
    corrupt(sweep, rows[sweep].split().index("T") + 1, "observation")
    # A pending target of zero must remain distinguishable from no target.
    end = next(i for i, row in enumerate(rows) if row.startswith("C ") and row.split()[2] == "0")
    corrupt(end, 2, "tracking", "-")
    print(f"window matched {len(rows):,} records including {len(counts)} case headers"
          " and rejected 10 negative controls", flush=True)


def random_cases(path):
    """Split only at a V1 reset. A stream and all its dependencies stay in order."""
    cases = []
    with path.open("rb") as source:
        header = source.readline()
        while header:
            if not header.startswith(b"V1 "):
                raise ValueError("missing V1 at random case boundary")
            case = path.with_suffix(f".{len(cases)}.txt")
            count = 0
            with case.open("wb") as dest:
                dest.write(header)
                for line in source:
                    if line.startswith(b"V1 "):
                        header = line
                        break
                    dest.write(line)
                    count += 1
                else:
                    header = None
            cases.append((case, count))
    return cases


def compare_cases(path, driver):
    # Check the checkpoint against the preceding state before splitting.
    expected = coverage(path, driver)
    cases = random_cases(path) if driver == "differential" else [(path, expected)]
    if sum(count for _, count in cases) != expected:
        raise RuntimeError("incomplete replay")
    with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 1)) as pool:
        checks = pool.map(oracle, (case for case, _ in cases))
        for (case, count), check in zip(cases, checks):
            if check.returncode:
                saved = save_failure(case, check.stderr, ROOT / "build")
                if saved:
                    print(f"Replay with {ORACLE} {saved}", flush=True)
                raise RuntimeError(check.stderr)
            if check.stdout.strip() != f"{case}: {count} observations matched":
                raise RuntimeError(f"unexpected oracle output {check.stdout}")
    print(f"{driver} matched {expected:,} observations", flush=True)


def compare(binaries):
    (ROOT / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="lean-check-") as temporary:
        directory = Path(temporary)
        compare_prefetch(binaries, directory)
        compare_storage(binaries, directory)
        compare_windows(binaries, directory)
        for driver in DRIVERS:
            path = directory / f"{driver}.txt"
            export(binaries / f"mazesoba_{driver}", path)
            compare_cases(path, driver)
            if driver == "lean_replay":
                reject_corruption(path, directory)
            path.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--proofs-only", action="store_true", help="skip C++ builds and comparisons")
    mode.add_argument("--bin-dir", type=Path, help="directory of already built C++ test drivers")
    parser.add_argument("--clean", action="store_true", help="clean Lake outputs before checking")
    args = parser.parse_args()
    audit(args.clean)
    if args.proofs_only:
        return
    if args.bin_dir is None:
        run("cmake", "--preset", "release")
        run("cmake", "--build", "--preset", "release", "--target",
            *(f"mazesoba_{name}" for name in DRIVERS), "mazesoba_lean_storage",
            "mazesoba_lean_window", "mazesoba_lean_prefetch")
    compare(args.bin_dir or ROOT / "build/release/tests")


if __name__ == "__main__":
    main()
