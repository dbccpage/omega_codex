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

## Summary Metrics (Wave-1 `C = 3` + Wave-2 `|C| = 8` + Wave-3 Dynamic Updates)

- **Controls**: `10 / 10` passed (`all_controls_passed = true`), including `falsification:dynamic_global_cone_saturation` (`tier=ReducedSuperNodeHopcroft`, `cone_len=64` on `n=64`, `dyn_ops=2,288 >= hop_ops=1,322`, `allocs=0+0`, `oracle_ok=true`)
- **Oracle parity**: `all_oracle_matched = true` against `omega_codex_kernels::presentation::observers::behavioral::Moore` across Wave-1 `C = 3` scaling/edit-repair grids, Wave-2 `|C| = 8` Family A + Family B (`N in {16..1024}`), and Wave-3 `dynamic_transition_updates` (`N in {64..1024}`)
- **Heap allocations**: `all_zero_alloc = true` (`0` steady-state allocations across `RefinementWorkspace`/`RadixWorkspace`, `HopcroftWorkspace`, `DynamicHopcroftWorkspace`, congruence checks, and two-phase quotient repair)

## Task, Comparison Class, and Cost Measure (`dynamic_transition_updates`, Wave 3)

- **Task**: Starting from a sparse modular `|C| = 8` Moore machine (`16` states per module, parity-paired across modules with `init_classes = 8`, `N in {64, 128, 256, 512, 1024}`), execute `64` single-transition mutations mixing within-class targets (`Tier 0`), acyclic backward-cone targets (`Tier 1`), and local cyclic targets (`Tier 2`), verifying canonical equivalence parity against `Moore::behavioral_partition()` after every update.
- **Comparison Class**:
  - `DynamicHopcroftWorkspace`: pre-allocated doubly-linked predecessor/member buckets, open-addressed signature hash table, Tier-0 within-class `O(1)` relinking (`withinClassUpdate_behavioralEq_iff`), Tier-1 reverse-edge Kahn DAG topological signature assignment (`outsideCone_behavioralEq_iff`), and Tier-2 collapsed cyclic-cone + exterior-supernode `HopcroftWorkspace` fallback.
  - `ScratchHopcroft` (`HopcroftWorkspace`): pre-allocated full-automaton `O(|C| * N log N)` recomputation after each transition mutation.
- **Cost Measure**: Summed counted operations (`readout_evals + transition_evals + pair_checks`), basis-point ratio `ratio_bps = 10_000 * dyn_ops_total / scratch_hopcroft_ops_total`, wall-clock nanoseconds, and steady-state `CountingAlloc` heap allocations (`dyn_max_allocs = 0`).

## Measured Wave-3 Dynamic Update Results (`report.json`, `64` updates per size)

- `N = 64` (`tiers = 42/21/1`, `classes: 8 -> 38`): `dyn_ops = 8,259` vs `scratch_hop = 224,053`, `ratio_bps = 368` (`3.68%`), `allocs = 0` (`dyn_ns = 84,400`, `hop_ns = 1,367,400`)
- `N = 128` (`tiers = 42/21/1`, `classes: 8 -> 38`): `dyn_ops = 8,561` vs `scratch_hop = 394,186`, `ratio_bps = 217` (`2.17%`), `allocs = 0` (`dyn_ns = 90,200`, `hop_ns = 1,122,400`)
- `N = 256` (`tiers = 38/24/2`, `classes: 8 -> 59`): `dyn_ops = 15,786` vs `scratch_hop = 764,117`, `ratio_bps = 206` (`2.06%`), `allocs = 0` (`dyn_ns = 130,600`, `hop_ns = 2,722,300`)
- `N = 512` (`tiers = 36/24/4`, `classes: 8 -> 85`): `dyn_ops = 33,276` vs `scratch_hop = 1,484,648`, `ratio_bps = 224` (`2.24%`), `allocs = 0` (`dyn_ns = 384,800`, `hop_ns = 6,807,400`)
- `N = 1024` (`tiers = 32/24/8`, `classes: 8 -> 120`): `dyn_ops = 80,149` vs `scratch_hop = 2,865,495`, `ratio_bps = 279` (`2.79%`), `allocs = 0` (`dyn_ns = 593,300`, `hop_ns = 9,418,100`)

## Claim Hygiene Summary

1. **What it supports**: Across the `C = 3` aliased Moore family (`N <= 1024`), the two `|C| = 8` scratch families (`aliased_bursty_k16` and `deep_chain_splitter`), and Wave-3 sparse modular dynamic transition updates (`N in {64..1024}`, `64` updates per size), `RadixWorkspace`, `HopcroftWorkspace`, and `DynamicHopcroftWorkspace` match `Moore::behavioral_partition()` canonically with `0` steady-state heap allocations; on $\Theta(N)$-depth `deep_chain_splitter`, scratch `HopcroftWorkspace` reaches `36 bps` (`0.36%`) of `RadixWorkspace` at `N = 1024`, and on sparse modular dynamic updates `DynamicHopcroftWorkspace` uses `206..368 bps` (`2.06%..3.68%`) of per-edit scratch `HopcroftWorkspace` ops across `N = 64..1024` (`80,149` vs `2,865,495` at `N = 1024`).
2. **What it does not support**: It does not establish that `HopcroftWorkspace` dominates `RadixWorkspace` asymptotically on fixed-diameter bounded-`K` families (Family A `aliased_bursty_k16` remains linear at `3140 bps`), nor does it establish dynamic update speedup on densely coupled graphs or global Hamiltonian cyclic SCCs (explicitly falsified by `falsification:dynamic_global_cone_saturation`, where `cone_len = 64 = N` triggers Tier-2 fallback with `dyn_ops = 2,288 >= hop_ops = 1,322`), non-deterministic automata, or infinite-state presentations.
3. **Narrowest defensible claim**: In this finite Moore benchmark setting (`N <= 1024`), pre-allocated `HopcroftWorkspace`, `RadixWorkspace`, and `DynamicHopcroftWorkspace` achieve canonical equivalence parity with `Moore::behavioral_partition()` at zero steady-state heap allocations; scratch `HopcroftWorkspace` drops to `0.36%` of `RadixWorkspace` ops on $\Theta(N)$-depth delay chains at `N = 1024`, while 3-tier dynamic cone maintenance uses `2.06%..3.68%` of scratch `HopcroftWorkspace` ops on sparse modular single-transition sequences (`N = 64..1024`) when backward cones remain localized and sparse.
4. **Next test needed**: Benchmark batched multi-edge transition updates with adaptive threshold switching between Tier-2 supernode collapse and direct full Hopcroft when `|B| + K` exceeds `N / 2`, and extend sparse out-degree graphs past `N > 1024`.
