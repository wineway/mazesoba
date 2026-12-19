"""Build and audit the proofs and compare C++ observations to both Lean models."""

import argparse
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile


LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent
ORACLE = LEAN / ".lake/build/bin/oracle"
DRIVERS = ("exhaustive", "differential", "lean_replay")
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
    elif (errors != set(range(8)) or not {0, 1, 7, 8, 9, 15, 16, 17} <= batches
          or counts["A"] != 21 * 2 + 4 * 8 * 2 or counts["S"] != 21 + 17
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


def compare(binaries):
    (ROOT / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="lean-check-") as temporary:
        directory = Path(temporary)
        for driver in DRIVERS:
            path = directory / f"{driver}.txt"
            export(binaries / f"mazesoba_{driver}", path)
            check = oracle(path)
            if check.returncode:
                saved = save_failure(path, check.stderr, ROOT / "build")
                if saved:
                    print(f"Replay with {ORACLE} {saved}", flush=True)
                raise RuntimeError(check.stderr)
            expected = coverage(path, driver)
            if check.stdout.strip() != f"{path}: {expected} observations matched":
                raise RuntimeError(f"unexpected oracle output {check.stdout}")
            print(f"{driver} matched {expected:,} observations", flush=True)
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
            *(f"mazesoba_{name}" for name in DRIVERS))
    compare(args.bin_dir or ROOT / "build/release/tests")


if __name__ == "__main__":
    main()
