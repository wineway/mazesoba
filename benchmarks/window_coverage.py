"""Offline coverage for uncrossed adds and deletes from itch_sample.py.

Count get_or_insert (excluding best-price cache hits) and erase/pop_best
(final order at a price). Only quotes visible after each command can change
the window for the next command. No simulation of fills or replacements.
"""
import argparse
import csv
from collections import Counter
from pathlib import Path


def accesses(path):
    orders, levels = {}, {"B": Counter(), "S": Counter()}
    with path.open() as stream:
        for row in csv.reader(stream):
            verb, order_id, *fields = row
            order_id = int(order_id)
            if not 0 <= order_id < 2**64 or verb not in ("B", "S", "C"):
                raise ValueError(row)
            if verb == "C":
                if fields or order_id not in orders:
                    raise ValueError(row)
                side, price = orders.pop(order_id)
                levels[side][price] -= 1
                access = levels[side][price] == 0
                if access:
                    del levels[side][price]
            else:
                price, size = map(int, fields)
                if not 0 < price < 2**64 or not 0 < size < 2**64 or order_id in orders:
                    raise ValueError(row)
                best = (max if verb == "B" else min)(levels[verb], default=None)
                access = best != price
                orders[order_id] = verb, price
                levels[verb][price] += 1
            bid, ask = max(levels["B"], default=None), min(levels["S"], default=None)
            if bid and ask and bid >= ask:
                raise ValueError("expected an uncrossed visible book")
            yield (price if access else None, bid, ask, (*levels["B"], *levels["S"]))


def advance(lo, width, target, prices):
    # Cap travel by each price's first change of membership. This scan
    # needs no bitmaps, tree endpoints, head position or previous partition.
    hi = lo + width - 1
    if target > lo:
        distance = min([target - lo] + [p - lo + 1 if p <= hi else p - hi
                                      for p in prices if p >= lo])
        return lo + distance
    distance = min([lo - target] + [hi - p + 1 if p >= lo else lo - p
                                   for p in prices if p <= hi])
    return lo - distance


def coverage(events, start, width, interval=64, confirmations=3):
    fixed = instant = gated = sliding = start
    quarter = width // 4
    hits = Counter()
    target = None
    streak = steps = usable = calls = 0
    for i, (price, bid, ask, prices) in enumerate(events, 1):
        if price is not None:
            calls += 1
            for policy, left in (("fixed", fixed), ("instant", instant),
                                 ("gated", gated), ("sliding", sliding)):
                hits[policy] += left <= price < left + width
        if bid and ask:
            mid = bid + (ask - bid) // 2
            instant = min(max(mid - width // 2, 0), 2**64 - width)
        if not bid or not ask or not quarter or ask - bid > quarter:
            target, streak = None, 0
            continue
        usable += 1
        gated = instant
        if i % interval == 0:
            if gated == sliding:
                target, streak = None, 0
                continue
            if target is not None:
                if (target - sliding) * (gated - sliding) <= 0:
                    target, streak = None, 0
                elif abs(gated - target) >= quarter:
                    target = gated
            if target is None:
                direction = int(mid >= sliding + width - quarter) - int(mid < sliding + quarter)
                streak = streak + direction if streak * direction > 0 else direction
                if abs(streak) == confirmations:
                    target, streak = gated, 0
        if target is not None:
            sliding = advance(sliding, width, target, prices)
            steps += 1
            if sliding == target:
                target = None
    return calls, usable, hits, steps, sliding


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    parser.add_argument("--center", type=int, help="initial reference, default first order price")
    parser.add_argument("--width", type=int, nargs="+", default=[4096, 8192, 16384, 32768])
    args = parser.parse_args()
    events = list(accesses(args.trace))
    if not events:
        parser.error("empty trace")
    center = args.center if args.center is not None else events[0][0]
    print("width,start,commands,accesses,usable_quotes,fixed,instant,gated,sliding,steps,final")
    for width in args.width:
        if not 1 <= width < 2**32 or not 0 <= center < 2**64:
            parser.error("expected a positive uint32 width and a uint64 center")
        start = min(max(center - width // 2, 0), 2**64 - width)
        calls, usable, hits, steps, final = coverage(events, start, width)
        print(width, start, len(events), calls, usable, hits["fixed"], hits["instant"],
              hits["gated"], hits["sliding"], steps, final, sep=",")


if __name__ == "__main__":
    main()
