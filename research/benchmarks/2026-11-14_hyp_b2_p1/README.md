# HYP-B2 / Finding B-5 F2 Incremental Repair Benchmark Record

- **Source / Branch Base**: `omega_codex` @ `aa341da1` (`main`), `lean4/WitnessedDifference/IncrementalF2Repair.lean`, `code/rust/checks/checks_g04/src/bin/bench_incremental_repair.rs`.
- **Reproduce**:
  - `lake build WitnessedDifference.IncrementalF2Repair`
  - `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g04 --test test_bench_incremental_repair`
  - `cargo test --offline --release --manifest-path code/rust/Cargo.toml -p checks_g04 --test test_bench_incremental_repair -- --include-ignored`
  - `cargo run --offline --release --quiet --manifest-path code/rust/Cargo.toml -p checks_g04 --bin bench_incremental_repair -- --json > research/benchmarks/2026-11-14_hyp_b2_p1/report.json`

## Claim Hygiene Summary

1. **What it supports**: On oriented 2-tori of size `N in {16, 32, 64, 128, 256, 512, 1024, 2048}` edges across `10,000` localized cochain edits (`w in {1, 2, 3}`), the precomputed dual-basis updater maintains exact `F2` witness parity with full scratch Gauss-Jordan (`verdict_mismatches = 0`, `witness_failures = 0`, `inc_alloc_calls = 0`), passing the `< 20%` (`< 2000 bps`) steady-state and amortized word-op threshold from `N = 16` upward (`<= 1 bps` at `N >= 1024`). On rank-one `D0` incidence row updates (`updates = 24` per grid `N in {16..512}` plus `64` random rectangular `18 x 12` steps), the `L = U * D0` augmented RREF updater allocates `0` bytes after setup, preserves exact factor/rank/separator equivalence against scratch (`rref_failures = 0`, `solve_mismatches = 0`), and crosses `< 20%` word-ops from `N = 32` (`974 bps`, down to `42 bps` at `N = 512`).
2. **What it does not support**: Does not establish speedup for single-shot (`K = 1`) unamortized runs (explicitly falsified by control `falsification:single_shot_unamortized_k1`), dense non-local perturbations (`w >= 4` outside local repair radius, explicitly refused), arbitrary non-F2 rings/fields, or hardware wall-clock guarantees outside this counted word-op model.
3. **Narrowest defensible claim**: In this finite F2 benchmark setting, amortized incremental dual-basis maintenance for both localized cochain perturbations (`N >= 16`) and single-row `D0` rank-one updates (`N >= 32`) preserves exact witness soundness against scratch elimination under the declared 20% word-op gate.
4. **Next test needed**: Combine simultaneous `(D0, D1)` coupled face-edge incidence edits preserving `ChainLaw` dynamically, and measure hardware cycle latency across larger `N > 2048` complexes.
