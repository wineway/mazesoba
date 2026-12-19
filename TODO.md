# TODO

## Order ID index

- [ ] [Evaluate grouped hashing with the bucket cached in each order node](docs/simd-performance.md#removing-a-fully-filled-maker).
  Compare grouped IDs with and without `maker_lookup::bucket` against the
  default linear index at one million live orders. Measure throughput and
  P99.9 latency as the mix of full maker fills and cancellations by ID varies.

## Order storage

- [ ] Evaluate fixed-size order blocks allocated on demand per price level.
  Start with eight orders per block from a preallocated pool. Preserve FIFO
  order when reusing slots freed by cancellations. Compare cache misses,
  throughput, P99.9 latency and unused capacity against the current order
  pool for consecutive fills at one price and random cancellations by ID.

## Lean verification

- [ ] [P7. Model SIMD intrinsics in Lean](docs/lean-proof-plan.md#phase-7-model-simd-intrinsics).
  Prove that the intrinsic sequences used for node search, masked shifts,
  grouped ID tags and ready hashes refine the existing phase 6 lane models.
