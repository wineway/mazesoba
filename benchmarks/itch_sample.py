#!/usr/bin/env python3
"""Extract visible adds and deletes from a fixed prefix of Nasdaq's Jan 30, 2019 sample."""

import argparse
import hashlib
import struct
import sys
import zlib
from pathlib import Path

PREFIX = 32 * 1024 * 1024
SHA256 = "314c6834d96079afc2a3b56f058489834880b379c77295aedf354e582c785c30"


def messages(data):
    # The compressed prefix can end in the middle of a message.
    offset = 0
    while offset + 2 <= len(data):
        size = struct.unpack_from(">H", data, offset)[0]
        offset += 2
        if offset + size > len(data):
            break
        yield data[offset : offset + size]
        offset += size


def extract(prefix, symbol):
    if hashlib.sha256(prefix).hexdigest() != SHA256:
        raise ValueError("expected the first 32 MiB of 01302019.NASDAQ_ITCH50.gz")
    data = zlib.decompressobj(16 + zlib.MAX_WBITS).decompress(prefix)
    locate = None
    orders = {}
    commands = []
    peak = 0
    for record in messages(data):
        kind = record[:1]
        if kind == b"R" and record[11:19].rstrip() == symbol:
            locate = record[1:3]
        if record[1:3] != locate:
            continue
        if kind in (b"A", b"F"):
            oid, side, size, stock, price = struct.unpack_from(">QcI8sI", record, 11)
            if stock.rstrip() != symbol or oid in orders or side not in (b"B", b"S"):
                raise ValueError("invalid order or symbol")
            if any(s != side and (p <= price if side == b"B" else p >= price)
                   for s, p in orders.values()):
                raise ValueError("crossed visible prices")
            orders[oid] = (side, price)
            peak = max(peak, len(orders))
            commands.append(f"{side.decode()},{oid},{price},{size}")
        elif kind == b"D":
            oid = struct.unpack_from(">Q", record, 11)[0]
            if oid not in orders:
                raise ValueError("delete for an unknown visible order")
            del orders[oid]
            commands.append(f"C,{oid}")
        elif kind in (b"X", b"U", b"E", b"C"):
            raise ValueError("symbol has partial cancels, replaces or visible executions")
    if not commands:
        raise ValueError("no orders for this symbol")
    print(f"{len(commands)} commands, peak {peak}, final {len(orders)}", file=sys.stderr)
    return commands


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sample", type=Path)
    parser.add_argument("--symbol", default="UDOW")
    args = parser.parse_args()
    with args.sample.open("rb") as stream:
        prefix = stream.read(PREFIX)
    try:
        commands = extract(prefix, args.symbol.encode("ascii"))
    except ValueError as error:
        parser.error(str(error))
    for command in commands:
        print(command)


if __name__ == "__main__":
    main()
