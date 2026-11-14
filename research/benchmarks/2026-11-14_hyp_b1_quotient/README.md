# HYP-B1 / Finding B-4 Behavioral Quotient Refinement Benchmark

- **Artifact**: `report.json`
- **Harness**: `code/rust/checks/checks_g07/src/bin/bench_behavioral_quotient.rs`
- **Integration Test**: `code/rust/checks/checks_g07/tests/test_bench_behavioral_quotient.rs`
- **Command**:
  ```pwsh
  cargo run --offline --release --manifest-path code/rust/Cargo.toml -p checks_g07 --bin bench_behavioral_quotient -- --json
  ```

## Summary Metrics (`report.json`)

- **Controls**: `9 / 9` passed (`all_controls_passed = true`)
- **Oracle parity**: `all_oracle_matched = true` against `omega_codex_kernels::presentation::observers::behavioral::Moore` across `N in {16, 32, 64, 128, 256, 512, 1024}` and across `16`-edit repair sequences on `N in {16, 32, 64, 128, 256}`
- **Heap allocations**: `all_zero_alloc = true` (`0` allocations measured via `CountingAlloc` during steady-state refinement, congruence checking, and two-phase quotient repair)
- **Scaling (`C = 3`, depth-1 aliased Moore family)**:
  - `N = 16` (`K = 4`, `depth1 = 3`): `refiner_ops = 559` vs `bfs_ops = 1227` (`ratio_bps = 4555`, `refiner_ns = 1700` vs `bfs_ns = 13200`)
  - `N = 128` (`K = 16`, `depth1 = 3`): `refiner_ops = 11371` vs `bfs_ops = 94196` (`ratio_bps = 1207`, `refiner_ns = 16100` vs `bfs_ns = 474700`)
  - `N = 1024` (`K = 128`, `depth1 = 3`): `refiner_ops = 169423` vs `bfs_ops = 6359621` (`ratio_bps = 266`, `refiner_ns = 347700` vs `bfs_ns = 31327200`)
- **Two-phase edit maintenance (`16` single-edge edits per `N`)**:
  - `N = 256`: `invalidated_count = 8`, `check_ops_total = 156070`, `repair_ops_total = 251249`, `scratch_bfs_ops_total = 6634786` (`amortized_bps = 613`), `steady_zero_alloc = true`
  - Phase 1 detects readout/transition congruence breaks (`Finding B-4`: `k_before = 3 -> k_after = 4`, `witness = [0, 0]`). Phase 2 detects congruence-preserving quotient collapses (`k_before = 3 -> k_after = 2`, `still_cong = true`, `repaired_k = 2`) by refining only the compressed `k`-state quotient graph.

## Claim Hygiene Summary

1. **What it supports**: Within the tested finite `C = 3` aliased Moore family and 20 small pseudo-random Moore instances (`5..19` states), pre-allocated stable radix signature refinement and two-phase congruence + quotient-minimality repair match the canonical `Moore::behavioral_partition()` oracle with zero steady-state heap allocations and strictly lower operation counts and wall-clock time than `O(C * N^2)` product-BFS refinement from `N = 16` through `N = 1024`.
2. **What it does not support**: It does not establish asymptotic worst-case dominance over dynamic Hopcroft split-tree algorithms on sparse arbitrary automata, nor does it evaluate unbounded or infinite-state presentations.
3. **Narrowest defensible claim**: For finite Moore presentations up to `1024` states in the measured suite, pre-allocated signature refinement and two-phase quotient maintenance eliminate steady-state heap allocations, catch both congruence breaks (splits) and congruence-preserving quotient collapses (merges), and reduce measured operations to `2.66%` (`266 bps`) of product BFS at `N = 1024`.
4. **Next test needed**: Benchmark true `O(N log N)` worklist-driven Hopcroft block-splitting directly against full `N`-state radix passes under single-edge split-heavy adversarial schedules where `K = Theta(N)` blocks split frequently.
