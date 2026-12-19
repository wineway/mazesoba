"""Reference check for a proposed one-step sliding price index. Python 3, no dependencies.
A row is (price, side, level_id). Tests cover index routing only, not the C++ order book.
Run with assertions enabled. The model need not be fast or allocation-free.
"""
from random import Random

BID, ASK = 0, 1

def route(rows, w, lo, head):
    """Independently construct the expected partition from sorted live rows."""
    low, ring, high = [], [None] * w, []
    for row in rows:
        p, _, _ = row
        if p < lo:
            low.append(row)
        elif p - lo >= w:
            high.append(row)
        else:
            ring[(head + p - lo) % w] = row
    return low, ring, high


def step(state, lo, head, target, max_key):
    """Advance only to the nearest boundary crossing or target, whichever comes first."""
    low, ring, high = state
    w = len(ring)
    hi = lo + (w - 1)
    assert 0 <= lo <= max_key - (w - 1) and 0 <= target <= max_key - (w - 1)
    if lo == target:
        return state, lo, head, 0, 0
    right = target > lo
    # A small model uses a scan. An implementation uses two side bitmaps and tree extrema.
    first = next((x for x in (ring[head:] + ring[:head])[::1 if right else -1] if x), None)
    near = (high[0] if high else None) if right else (low[-1] if low else None)
    distance = abs(target - lo)
    leave = (first[0] - lo + 1 if right else hi - first[0] + 1) if first else None
    enter = (near[0] - hi if right else lo - near[0]) if near else None
    d = min(x for x in (distance, leave, enter) if x is not None)
    assert 1 <= d <= distance and (d <= w or first is None)
    new_lo = lo + d if right else lo - d
    new_head = (head + (d if right else -d)) % w if d <= w else 0
    assert new_lo + (w - 1) <= max_key
    low, ring, high = low.copy(), ring.copy(), high.copy()
    leaving, entering = (leave == d), (enter == d)
    if entering:
        moved = high.pop(0) if right else low.pop()
        assert moved == near
    if leaving:
        slot = (head + (d - 1 if right else w - d)) % w
        assert ring[slot] == first
        ring[slot] = None
        if right:
            low.append(first)
        else:
            high.insert(0, first)
    if entering:
        dest = (new_head + w - 1) % w if right else new_head
        assert ring[dest] is None
        assert not leaving or dest == slot
        ring[dest] = moved
    return (low, ring, high), new_lo, new_head, int(leaving), int(entering)


def check(rows, state, w, lo, head, goal, maximum):
    after, new, h, exits, entries = step(state, lo, head, goal, maximum)
    assert (lo == goal and new == lo) or abs(new - goal) < abs(lo - goal)
    assert min(goal, lo) <= new <= max(goal, lo)
    assert after == route(rows, w, new, h)
    low, ring, high = after
    # Ask traversal uses the two physical spans in order, bid traversal the reverse.
    asc = low + ring[h:] + ring[:h] + high
    assert [x for x in asc if x and x[1] == ASK] == [x for x in rows if x[1] == ASK]
    assert [x for x in reversed(asc) if x and x[1] == BID] == [x for x in reversed(rows) if x[1] == BID]
    return after, new, h, exits, entries


def exhaustive():
    m = 8
    cases = both = jumps = books = 0
    for mask in range(1 << m):
        prices = [p + 1 for p in range(m) if mask >> p & 1]
        for split in range(len(prices) + 1):
            rows = [(p, BID if i < split else ASK, 100 - i) for i, p in enumerate(prices)]
            books += 1
            for w in range(1, m + 2):
                starts = range(m - (w - 1) + 1)
                for lo in starts:
                    for head in range(w):
                        state = route(rows, w, lo, head)
                        for goal in starts:
                            _, new, _, exits, entries = check(rows, state, w, lo, head, goal, m)
                            cases += 1
                            both += exits * entries
                            jumps += abs(new - lo) > w
    print(f'{books} books, {cases} single steps, {both} simultaneous exits/entries, {jumps} jumps wider than W')


def sequences():
    rng = Random(0x6d617a65)
    sequences = steps = 0
    for bits in [64, 128]:
        m = (1 << bits) - 1
        for w in (1, 2, 3, 7, 8, 63, 64, 65, 201, 4095, 4096, 4097, 8192):
            last = m - (w - 1)
            pivot = 1 << (bits - 1)
            for _ in range(10):
                prices = {1, m, pivot, pivot - 1, pivot + 1}
                for _ in range(6):
                    prices.update((rng.randint(1, w + 1), m - rng.randint(0, w), rng.randint(1, m)))
                split = rng.randrange(len(prices)+1)
                rows = [(p, BID if i < split else ASK, i * 13) for i, p in enumerate(sorted(prices))]
                lo, head = 0, rng.randrange(w)
                state = route(rows, w, lo, head)
                for goal in [last, 0, pivot, pivot - 1, rng.randint(0, last), 0]:
                    sequences += 1
                    count = 0
                    while lo != goal:
                        state, lo, head, _, _ = check(rows, state, w, lo, head, goal, m)
                        count += 1
                        steps += 1
                        assert count <= 2 * len(rows) + 1
    print(f'{sequences} target sequences, {steps} steps on prices in 64/128-bit domains')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    exhaustive()
    sequences()
