# HYP-B1 / Finding B-4 Behavioral Quotient Refinement Benchmark

- **Artifact**: `report.json`
- **Harness**: `code/rust/checks/checks_g07/src/bin/bench_behavioral_quotient.rs`
- **Integration Test**: `code/rust/checks/checks_g07/tests/test_bench_behavioral_quotient.rs`
- **Command**:
  ```pwsh
  cargo run --offline --release --manifest-path code/rust/Cargo.toml -p checks_g07 --features grp_c --bin bench_behavioral_quotient -- --json
  ```

## Task, Comparison Class, and Cost Measure (`hopcroft_comparison`)

- **Task**: Compute exact canonical behavioral quotient equivalence partitions (`canonicalize_partition` first-appearance class IDs matching `Moore::behavioral_partition()`) across `N in {16, 32, 64, 128, 256, 512, 1024}` states with `|C| = 8` contexts on two contrasting families:
  - **Family A (`aliased_bursty_k16`)**: bounded `K = 16` equivalence classes (`K <= N`, $O(\log K)$ separating diameter).
  - **Family B (`deep_chain_splitter`)**: $\Theta(N)$-depth delay-chain Moore machine (`L = N/2` equivalence rungs of size 2; shortest separating word for top rungs has length `N/2 - 1`).
- **Comparison Class**:
  - `RadixWorkspace` (`RefinementWorkspace`): pre-allocated stable radix signature passes over all `N` states and `|C|` contexts until stabilization (`O(|C| * N)` per pass, `O(depth * |C| * N)` total).
  - `HopcroftWorkspace`: pre-allocated in-place inverse transition CSR + `elems`/`pos`/`block_first`/`block_len`/`class_of` partition refinement + `(block, context)` worklist with smaller-half pushing (`O(|C| * N log N)` worst-case, `O(|C| * N)` on chain splitters).
- **Cost Measure**: Deterministic sum of counted `readout_evals + transition_evals + pair_checks` (`radix_ops`, `hopcroft_ops`), basis-point ratio `ratio_bps = 10_000 * hopcroft_ops / radix_ops`, wall-clock nanoseconds, and steady-state `CountingAlloc` heap allocations (`alloc_calls = 0`).

## Measured Wave-2 Results (`report.json`)

- **Family A (`aliased_bursty_k16`, `|C| = 8`, `K = 16`)**:
  - `N = 16`: `radix_ops = 1,021`, `hopcroft_ops = 655` (`ratio_bps = 6415`, `allocs = (0, 0)`)
  - `N = 128`: `radix_ops = 16,172`, `hopcroft_ops = 5,551` (`ratio_bps = 3432`, `allocs = (0, 0)`)
  - `N = 512`: `radix_ops = 67,628`, `hopcroft_ops = 21,511` (`ratio_bps = 3180`, `allocs = (0, 0)`)
  - `N = 1024`: `radix_ops = 136,236`, `hopcroft_ops = 42,791` (`ratio_bps = 3140`, `allocs = (0, 0)`)
  - Both algorithms scale linearly on shallow bounded `K = 16` (`hopcroft_ops ~ 31.4%` of `radix_ops` at `N = 1024`), so Family A exhibits no asymptotic crossover beyond a bounded constant factor.
- **Family B (`deep_chain_splitter`, `|C| = 8`, `K = N/2`, depth `N/2 - 1`)**:
  - `N = 16` (`K = 8`): `radix_ops = 2,754`, `hopcroft_ops = 669` (`ratio_bps = 2429`)
  - `N = 32` (`K = 16`): `radix_ops = 12,354`, `hopcroft_ops = 1,485` (`ratio_bps = 1202`, passes `< 20%` gate)
  - `N = 128` (`K = 64`): `radix_ops = 215,106`, `hopcroft_ops = 6,381` (`ratio_bps = 296`)
  - `N = 512` (`K = 256`): `radix_ops = 3,514,434`, `hopcroft_ops = 25,965` (`ratio_bps = 73`, `hopcroft_ops * 5 < radix_ops` by ~27x margin)
  - `N = 1024` (`K = 512`): `radix_ops = 14,106,690`, `hopcroft_ops = 52,077` (`ratio_bps = 36`, `0.36%` of `radix_ops`, `hopcroft_ops * 5 < radix_ops` by ~54x margin)

## Summary Metrics (Wave-1 `C = 3` + Wave-2 `|C| = 8`)

- **Controls**: `9 / 9` passed (`all_controls_passed = true`)
- **Oracle parity**: `all_oracle_matched = true` against `omega_codex_kernels::presentation::observers::behavioral::Moore` across Wave-1 `C = 3` scaling/edit-repair grids and Wave-2 `|C| = 8` Family A + Family B (`N in {16..1024}`)
- **Heap allocations**: `all_zero_alloc = true` (`0` steady-state allocations across `RefinementWorkspace`/`RadixWorkspace`, `HopcroftWorkspace`, congruence checks, and two-phase quotient repair)

## Claim Hygiene Summary

1. **What it supports**: Across both the `C = 3` aliased Moore family (`N <= 1024`) and the two `|C| = 8` families (`aliased_bursty_k16` and `deep_chain_splitter`), `RadixWorkspace` and `HopcroftWorkspace` match `Moore::behavioral_partition()` canonically with `0` steady-state heap allocations; on the $\Theta(N)$-depth `deep_chain_splitter` family, `HopcroftWorkspace` drops below `1/5` of `RadixWorkspace` counted ops from `N = 32` (`1202 bps`) down to `36 bps` (`0.36%`) at `N = 1024` (`52,077` vs `14,106,690` ops), while on fixed-`K = 16` `aliased_bursty_k16`, both scale linearly (`ratio_bps = 3140` at `N = 1024`).
2. **What it does not support**: It does not establish that `HopcroftWorkspace` dominates `RadixWorkspace` asymptotically on fixed-diameter bounded-`K` families (explicitly contrasted by Family A `aliased_bursty_k16`), nor does it cover non-deterministic automata, dynamic streaming edge updates within `HopcroftWorkspace`, or infinite-state presentations.
3. **Narrowest defensible claim**: In this finite Moore benchmark setting (`N <= 1024`), pre-allocated `HopcroftWorkspace` and `RadixWorkspace` achieve canonical equivalence parity with `Moore::behavioral_partition()` at zero steady-state heap allocations, with `HopcroftWorkspace` avoiding Radix's quadratic pass penalty on $\Theta(N)$-depth delay chains (`hopcroft_ops * 5 < radix_ops` for all `N >= 32`, reaching `0.36%` at `N = 1024`) while matching linear scaling on shallow `K = 16` families.
4. **Next test needed**: Benchmark dynamic incremental Hopcroft/Paige-Tarjan split maintenance under single-transition mutations rather than full-automaton recomputation per edit, and extend `N > 1024` on sparse out-degree graphs.
