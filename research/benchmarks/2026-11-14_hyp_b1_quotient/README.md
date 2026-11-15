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

## Summary Metrics (Wave-1 `C = 3` + Wave-2 `|C| = 8` + Wave-3 Dynamic + Wave-4 Batched Adaptive)

- **Controls**: `11 / 11` passed (`all_controls_passed = true`), including:
  - `falsification:dynamic_global_cone_saturation` (`tier=ReducedSuperNodeHopcroft`, `cone_len=64` on `n=64`, `dyn_ops=2,288 >= hop_ops=1,322`, `allocs=0+0`, `oracle_ok=true`)
  - `repair:adaptive_tier2_direct_hopcroft_switch` (`full(cone=64 k=64/64 adapt_ops=1,776 non_ops=2,288 alloc=0)`, `partial(cone=24 tier=DirectFullHopcroft pk=44/44 ext_tier=AcyclicConeSig ek=45/45 allocs=0+0)`)
- **Oracle parity**: `all_oracle_matched = true` against `omega_codex_kernels::presentation::observers::behavioral::Moore` across Wave-1 `C = 3` scaling/edit-repair grids, Wave-2 `|C| = 8` Family A + Family B (`N in {16..1024}`), Wave-3 `dynamic_transition_updates` (`N in {64..1024}`), and Wave-4 `batched_dynamic_updates` (`N in {256..4096}`)
- **Heap allocations**: `all_zero_alloc = true` (`0` steady-state allocations across `RefinementWorkspace`/`RadixWorkspace`, `HopcroftWorkspace`, `DynamicHopcroftWorkspace`, congruence checks, and two-phase quotient repair)

## Task, Comparison Class, and Cost Measure (`dynamic_transition_updates`, Wave 3)

- **Task**: Starting from a sparse modular `|C| = 8` Moore machine (`16` states per module, parity-paired across modules with `init_classes = 8`, `N in {64, 128, 256, 512, 1024}`), execute `64` single-transition mutations mixing within-class targets (`Tier 0`), acyclic backward-cone targets (`Tier 1`), and local cyclic targets (`Tier 2`), verifying canonical equivalence parity against `Moore::behavioral_partition()` after every update.
- **Comparison Class**:
  - `DynamicHopcroftWorkspace`: pre-allocated doubly-linked predecessor/member buckets, open-addressed signature hash table, Tier-0 within-class `O(1)` relinking (`withinClassUpdate_behavioralEq_iff`), Tier-1 reverse-edge Kahn DAG topological signature assignment (`outsideCone_behavioralEq_iff`), and Tier-2 collapsed cyclic-cone + exterior-supernode `HopcroftWorkspace` fallback.
  - `ScratchHopcroft` (`HopcroftWorkspace`): pre-allocated full-automaton `O(|C| * N log N)` recomputation after each transition mutation.
- **Cost Measure**: Summed counted operations (`readout_evals + transition_evals + pair_checks`), basis-point ratio `ratio_bps = 10_000 * dyn_ops_total / scratch_hopcroft_ops_total`, wall-clock nanoseconds, and steady-state `CountingAlloc` heap allocations (`dyn_max_allocs = 0`).

## Measured Wave-3 Dynamic Update Results (`report.json`, `64` updates per size)

- `N = 64` (`tiers = 42/21/1`, `classes: 8 -> 38`): `dyn_ops = 8,259` vs `scratch_hop = 224,053`, `ratio_bps = 368` (`3.68%`), `allocs = 0` (`dyn_ns = 33,500`, `hop_ns = 502,900`)
- `N = 128` (`tiers = 42/21/1`, `classes: 8 -> 38`): `dyn_ops = 8,561` vs `scratch_hop = 394,186`, `ratio_bps = 217` (`2.17%`), `allocs = 0` (`dyn_ns = 44,900`, `hop_ns = 930,800`)
- `N = 256` (`tiers = 38/24/2`, `classes: 8 -> 59`): `dyn_ops = 15,786` vs `scratch_hop = 764,117`, `ratio_bps = 206` (`2.06%`), `allocs = 0` (`dyn_ns = 80,500`, `hop_ns = 1,762,800`)
- `N = 512` (`tiers = 36/24/4`, `classes: 8 -> 85`): `dyn_ops = 33,276` vs `scratch_hop = 1,484,648`, `ratio_bps = 224` (`2.24%`), `allocs = 0` (`dyn_ns = 166,800`, `hop_ns = 3,343,500`)
- `N = 1024` (`tiers = 32/24/8`, `classes: 8 -> 120`): `dyn_ops = 80,149` vs `scratch_hop = 2,865,495`, `ratio_bps = 279` (`2.79%`), `allocs = 0` (`dyn_ns = 374,100`, `hop_ns = 6,049,900`)

## Task, Comparison Class, and Cost Measure (`batched_dynamic_updates`, Wave 4)

- **Task**: Starting from the sparse modular `|C| = 8` Moore machine (`init_classes = 8`) scaled up to `N in {256, 512, 1024, 2048, 4096}`, apply `32` multi-edge batches of `batch_size = 4` simultaneous transition mutations (`total_edits = 128` per size) across mixed within-class (`Tier 0`), joint-cone acyclic DAG (`Tier 1`), collapsed cyclic-cone (`Tier 2`), and adaptive full-Hopcroft switch (`Tier 3 DirectFullHopcroft`) regimes, verifying canonical equivalence parity against `Moore::behavioral_partition()` after every batch.
- **Comparison Class**:
  - `DynamicHopcroftWorkspace::update_transitions_batch_adaptive`: deduplicates multi-edge source/target cones before topological sorting (`batchedWithinClass_behavioralEq_iff`, `batchedOutsideCone_behavioralEq_iff`) and switches automatically from supernode collapse (`ReducedSuperNodeHopcroft`) to in-place `DirectFullHopcroft` whenever either `cone.len() == n` or `2 * (cone.len() + k) > n`.
  - `ScratchHopcroft` (`HopcroftWorkspace`): pre-allocated full-automaton `O(|C| * N log N)` recomputation once per batch.
- **Cost Measure**: Summed counted operations across the `32` batches (`dyn_ops_total` vs `scratch_hopcroft_ops_total`), `ratio_bps = 10_000 * dyn_ops_total / scratch_hopcroft_ops_total`, wall-clock nanoseconds, and steady-state `CountingAlloc` heap allocations (`dyn_max_allocs = 0`).

## Measured Wave-4 Batched Dynamic Update Results (`report.json`, `32` batches of `4` = `128` edits/size)

- `N = 256` (`tiers = 16/12/2/2`, `classes: 8 -> 111`): `dyn_ops = 64,181` vs `scratch_hop = 455,292`, `ratio_bps = 1409` (`14.09%`), `allocs = 0` (`dyn_ns = 202,400`, `hop_ns = 1,300,500`)
- `N = 512` (`tiers = 16/8/8/0`, `classes: 8 -> 182`): `dyn_ops = 150,022` vs `scratch_hop = 847,450`, `ratio_bps = 1770` (`17.70%`), `allocs = 0` (`dyn_ns = 497,100`, `hop_ns = 2,465,400`)
- `N = 1024` (`tiers = 16/8/8/0`, `classes: 8 -> 284`): `dyn_ops = 152,946` vs `scratch_hop = 1,509,317`, `ratio_bps = 1013` (`10.13%`), `allocs = 0` (`dyn_ns = 620,500`, `hop_ns = 3,886,400`)
- `N = 2048` (`tiers = 16/8/8/0`, `classes: 8 -> 203`): `dyn_ops = 133,469` vs `scratch_hop = 2,845,462`, `ratio_bps = 469` (`4.69%`), `allocs = 0` (`dyn_ns = 606,900`, `hop_ns = 8,226,800`)
- `N = 4096` (`tiers = 16/8/8/0`, `classes: 8 -> 174`): `dyn_ops = 127,855` vs `scratch_hop = 5,529,300`, `ratio_bps = 231` (`2.31%`), `allocs = 0` (`dyn_ns = 690,900`, `hop_ns = 14,726,800`)

## Claim Hygiene Summary

1. **What it supports**: Across the `C = 3` aliased Moore family (`N <= 1024`), the two `|C| = 8` scratch families (`aliased_bursty_k16` and `deep_chain_splitter`), Wave-3 sparse modular single-transition updates (`N in {64..1024}`, `64` updates/size), and Wave-4 batched adaptive 4-edge transition updates (`N in {256..4096}`, `32` batches/size = `128` edits/size), `RadixWorkspace`, `HopcroftWorkspace`, and `DynamicHopcroftWorkspace` match `Moore::behavioral_partition()` canonically with `0` steady-state heap allocations; at `N = 4096`, batched dynamic repair uses `231 bps` (`2.31%`, `127,855` vs `5,529,300`) of per-batch scratch `HopcroftWorkspace` ops, while Control 11 (`repair:adaptive_tier2_direct_hopcroft_switch`) triggers `DirectFullHopcroft` on both full-saturation (`cone = 64 = N`: `1,776` adaptive vs `2,288` non-adaptive ops) and partial-saturation (`cone = 24`, `k = 44`, `2*(24+20) = 88 > 64`) cyclic edits followed by clean DAG recovery.
2. **What it does not support**: It does not establish that `HopcroftWorkspace` dominates `RadixWorkspace` asymptotically on fixed-diameter bounded-`K` families (Family A `aliased_bursty_k16` remains linear at `3140 bps`), nor does it establish dynamic update speedup on dense graphs or large cyclic batches where backward cones saturate `N / 2` (in which case adaptive `DirectFullHopcroft` avoids the ~`1.73x` supernode overhead of `ReducedSuperNodeHopcroft` on saturated cones, rather than beating scratch Hopcroft), nor does it cover non-deterministic automata or infinite-state presentations.
3. **Narrowest defensible claim**: In this finite Moore benchmark setting (`N <= 4096`), pre-allocated `HopcroftWorkspace`, `RadixWorkspace`, and `DynamicHopcroftWorkspace` achieve canonical equivalence parity with `Moore::behavioral_partition()` at zero steady-state heap allocations; scratch `HopcroftWorkspace` drops to `0.36%` of `RadixWorkspace` ops on $\Theta(N)$-depth delay chains at `N = 1024`, 3-tier dynamic cone maintenance uses `2.06%..3.68%` of scratch `HopcroftWorkspace` ops on sparse modular single-edge sequences (`N = 64..1024`), and batched adaptive repair uses `2.31%..17.70%` of per-batch scratch `HopcroftWorkspace` ops on sparse `4`-edge batches (`N = 256..4096`) while falling back cleanly to in-place `DirectFullHopcroft` whenever `2 * (cone.len() + k) > n`.
4. **Next test needed**: Extend sparse dynamic behavioral quotient workloads to general heterogeneous real-world transition graphs (e.g., extracted AST/CFG/AutoP transition systems) with simultaneous state additions/removals alongside batched edge edits, and benchmark cache/memory behavior beyond `N > 4096`.
