# HYP-B2 / Finding B-5 F2 Incremental Repair Benchmark Record

- **Source / Wave 2 Branch Base**: `omega_codex` @ `5b9d46e5`, `lean4/WitnessedDifference/IncrementalF2Repair.lean` (Parts 1-3 + Part 6 `CoupledChain`), `code/rust/checks/checks_g04/src/bin/bench_incremental_repair.rs`.
- **Reproduce**:
  - `lake build WitnessedDifference.IncrementalF2Repair`
  - `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g04 --test test_bench_incremental_repair`
  - `cargo test --offline --release --manifest-path code/rust/Cargo.toml -p checks_g04 --test test_bench_incremental_repair -- --include-ignored`
  - `cargo run --offline --release --quiet --manifest-path code/rust/Cargo.toml -p checks_g04 --bin bench_incremental_repair -- --json > research/benchmarks/2026-11-14_hyp_b2_p1/report.json`

## Task, Comparison Class, and Cost Measure (`coupled_d0_d1_runs`)

- **Task**: Starting from bit-packed cellular 2-torus `(D0, D1)` complexes (`N in {16, 32, 64, 128, 256, 512}` vertices, `2N` edges, `N` plaquettes; square `l x l` tori at `N in {16, 64, 256}` and `2l x l` tori at `N in {32, 128, 512}`, checked initially for `D1 * D0 = 0 mod 2`), execute `16` coupled edge shears per size (`8` flat `GaugeExact` + `8` obstructed `GlobalH1`) updating `rowAdd(D0, dst, src)`, adjoint `colAdd(D1, src, dst)`, and cochain `vecAddBit(A, dst, src)`, checking `D1' * D0' = 0 mod 2` and `D1' * A' = 0 mod 2`, classifying `A'`, and refusing uncoupled/mismatched or non-flat edits with `ChainLawViolation { cell, vertex }` / `NonFlatCochain { cell }` and atomic rollback.
- **Comparison Class**:
  - `CoupledRepairWorkspace`: bit-packed `D0`, `D1`, touched-face incremental chain-law diff check, exact `D1' * A' = 0 mod 2` check prior to basis mutation (so refusals roll back `D0`, `D1`, `A`, and pivot basis atomically), `O(n_e)` adjoint `aug` column update preserving `L = U * D0` RREF, and `solve_or_separate_counted`, running with `0` steady-state heap allocations.
  - `ScratchCoupledCheck`: full scratch recomputation checking `D1' * D0' = 0 mod 2` across all `(cell, vertex)` entries, full `D0'` Gauss-Jordan RREF, `D1' * A' = 0 mod 2`, and `solve_or_separate_counted`.
- **Cost Measure**: Deterministic 64-bit word/bit operation counter (`word_ops`), basis-point ratio `ratio_bps = round(10_000 * inc_word_ops_total / scratch_word_ops_total)` against the `< 2000 bps` (`< 20%`) gate, and steady-state `CountingAlloc` heap allocation count/bytes.

## Measured Coupled `(D0, D1)` Results (`report.json`)

- `N = 16` (`E = 32, F = 16`, `16` steps): `inc = 2,759` vs `scratch = 32,383`, `ratio_bps = 852` (`8.52%`), `allocs = 0`, `rollback_ok = true`.
- `N = 32` (`E = 64, F = 32`, `16` steps): `inc = 5,121` vs `scratch = 123,216`, `ratio_bps = 416` (`4.16%`), `allocs = 0`, `rollback_ok = true`.
- `N = 64` (`E = 128, F = 64`, `16` steps): `inc = 15,104` vs `scratch = 680,370`, `ratio_bps = 222` (`2.22%`), `allocs = 0`, `rollback_ok = true`.
- `N = 128` (`E = 256, F = 128`, `16` steps): `inc = 49,626` vs `scratch = 4,262,003`, `ratio_bps = 116` (`1.16%`), `allocs = 0`, `rollback_ok = true`.
- `N = 256` (`E = 512, F = 256`, `16` steps): `inc = 180,968` vs `scratch = 28,294,108`, `ratio_bps = 64` (`0.64%`), `allocs = 0`, `rollback_ok = true`.
- `N = 512` (`E = 1024, F = 512`, `16` steps): `inc = 681,391` vs `scratch = 213,297,507`, `ratio_bps = 32` (`0.32%`), `allocs = 0`, `rollback_ok = true`.

## Claim Hygiene Summary

1. **What it supports**: On oriented 2-tori of size `N in {16, 32, 64, 128, 256, 512, 1024, 2048}` edges across `10,000` localized cochain edits (`w in {1, 2, 3}`), the precomputed dual-basis updater maintains exact `F2` witness parity with full scratch Gauss-Jordan (`verdict_mismatches = 0`, `witness_failures = 0`, `inc_alloc_calls = 0`), passing `< 20%` (`< 2000 bps`) steady-state word-ops from `N = 16` upward. On rank-one `D0` row updates (`woodbury_d0_updates`), it crosses `< 20%` from `N = 32` (`974 bps`, down to `42 bps` at `N = 512`) with `0` steady-state allocations. On coupled `(D0, D1)` shear sequences (`coupled_d0_d1_runs`, `N in {16..512}` vertices), `CoupledRepairWorkspace` matches full scratch `(D0', D1')` Gauss-Jordan + chain-law verification (`chain_law_failures = 0`, `verdict_mismatches = 0`, `witness_failures = 0`, `inc_alloc_calls = 0`), crosses `< 20%` from `N = 16` (`852 bps`, `<= 116 bps` for all `N >= 128`), and refuses uncoupled/mismatched or non-flat edits with `ChainLawViolation { cell, vertex }` / `NonFlatCochain { cell }` and atomic state rollback.
2. **What it does not support**: Does not establish speedup for single-shot (`K = 1`) unamortized runs (explicitly falsified by control `falsification:single_shot_unamortized_k1`), dense non-local perturbations (`w >= 4` outside local repair radius, explicitly refused), general simultaneous `D0` + `D1` non-shear topology surgery outside `rowAdd`/`colAdd` pairs, arbitrary non-F2 rings/fields, or hardware wall-clock bounds outside this counted word-op model.
3. **Narrowest defensible claim**: In this finite F2 benchmark setting, incremental dual-basis maintenance for localized cochain edits (`N >= 16` edges), single-row `D0` updates (`N >= 32` edges), and coupled `(D0, D1)` shear steps (`N in {16..512}` vertices, `< 1.2%` scratch ops at `N >= 128`) preserves exact witness and chain-law soundness against full scratch elimination with zero steady-state heap allocations under the `< 20%` word-op gate.
4. **Next test needed**: Measure hardware wall-clock cycle latency on sparse-compressed `n_v > 1024` complexes and multi-edge coupled boundary rewrites combining simultaneous `D1` face subdivision and `D0` vertex splits.
