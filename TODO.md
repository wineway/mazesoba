# TODO

## Order ID index

- [ ] [Evaluate grouped hashing with the bucket cached in each order node](docs/simd-performance.md#removing-a-fully-filled-maker).
  Compare grouped IDs with and without `maker_lookup::bucket` against the
  default linear index at one million live orders. Measure throughput and
  P99.9 latency as the mix of full maker fills and cancellations by ID varies.

## Order storage

- [x] [Evaluate eight-order blocks allocated on demand per price level](docs/order-blocks.md).
  Compare shared and exclusive blocks with the flat pool for same-price
  fills, random cancellations and turnover. Check FIFO after slot reuse.
- [x] [Optimize shared block release and acquisition](docs/order-block-fast-path-plan.md).
  Recover the previous flat engine's throughput on alternating cancel and
  post traffic while preserving same-price matching speed, slot placement
  and logical capacity. Measure isolated cancellations and posts separately.

## Lean verification

- [ ] [P7. Model SIMD intrinsics in Lean](docs/lean-proof-plan.md#phase-7-model-simd-intrinsics).
  Prove that the intrinsic sequences used for node search, masked shifts,
  grouped ID tags and ready hashes refine the existing phase 6 lane models.
