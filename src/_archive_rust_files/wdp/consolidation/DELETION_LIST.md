# wdp consolidation — Slice B deletion list (orphan tree + retired duplicates)

`AuthorityEffect: None`. **Nothing in this list has been deleted.** This is
the evidence packet for Jeremy's keep-as-reference-or-delete decision on
the orphan tree, plus the record of duplicate bodies retired by Slice B's
staged dedupes. Staged edits live under
`~/workspace/wdp_consolidation/stage/code/rust/wdp/...`; the mirror under
`src/` is untouched and nothing is pushed.

## 1. Orphan tree — 73 files / 10,159 lines, proposed for deletion pending Jeremy's decision

### Evidence

- **Reachability (re-derived this slice, static `mod`-closure):** closure
  from `lib.rs` = **316 `.rs`**; closure from the 26 Cargo target roots
  (9 `bin/` + 12 `examples/` + 4 `tests/` roots + `build.rs`, plus
  `tests/common/` pulled in by a test target) and closure from root
  `mod.rs` = **73 `.rs` / 10,159 lines**, with **zero overlap** between
  the orphan closure and lib ∪ targets, and zero `.rs` files in the
  mirror (415 total) left unaccounted for. This reproduces
  `INVENTORY.md` / `DUPLICATES.md` §1 exactly. Root `mod.rs` is declared
  nowhere: `lib.rs` has no `mod` for it (it instead shadows two orphan
  names via `#[path]`: `pub mod cochains` → `engine_cochains.rs`,
  `pub mod obstruction` → `engine_obstruction.rs`), and no target
  references it. The orphan tree is therefore not compiled, not tested
  (its only 2 `#[test]` attributes, both in `linalg.rs`, never run), and
  not part of `engine_wdp`'s public API.
- **Zero mirror-internal consumers:** grep over the whole mirror for
  `crate::<orphan-module>::` / `engine_wdp::<orphan-module>::` over all
  17 orphan-only module names (`canonical_chapters`, `clock_comparison`,
  `core_types`, `digest`, `discrete_gauge_and_topology`,
  `genesis_and_sn`, `linalg`, `observer_completion`,
  `quantum_foundations`, `rejection_and_compression`,
  `sameness_and_refinement`, `swap_coherence`, `witness`, `chapters`,
  `genesis_bridges`, `standalone_calculi`, and the orphan root files)
  returns **no hits outside the orphan tree itself**; the only `mod`
  declarations naming orphan modules are inside root `mod.rs` and the
  orphan sub-`mod.rs` files. `include_str!`/`include_bytes!` sites in
  the mirror (7 files) point at fixtures, own source, an example, and
  paths outside `wdp/` — none into the orphan tree. Filename-string
  references to orphan paths occur only inside orphan files (their
  Python-port provenance comments).
- **Competing live owners** (why re-wiring is not a file move; detail in
  `DUPLICATES.md` §1 and in the banner now staged at the top of
  `mod.rs`): `cochains.rs` vs `engine_cochains.rs` (divergent
  `FiniteComplex`: `i64`/tetrahedra/unvalidated vs named-`String`/
  validated, the latter re-exported at `lib.rs`); `obstruction.rs`
  (self-contained LP/signature stack, zero common top-level names) vs
  `engine_obstruction.rs` (ℚ quotient via `engine_solvers`);
  `core_types.rs` vs `types.rs` + `error.rs`; `digest.rs` (hand-rolled
  SHA-256 + Python canonical JSON) vs `types.rs` `sha2`/`blake3` digests;
  `linalg.rs` vs external `linear_algebra`; `witness.rs` +
  `standalone_calculi/witnessed_reasoning.rs` vs live
  `witnessed_reasoning.rs`/`witnessed_reasoning_replay.rs` (disjoint
  APIs). The tree is internally almost duplicate-free (`DUPLICATES.md`
  §9b: two internal clusters); its cost is competing ownership, not
  internal duplication. Capabilities that exist *only* in the orphan
  tree and would be lost on deletion (or would need porting as new lib
  functionality, not dedupe): d2/tetrahedra cochain layer
  (`cochains.rs`), the LP/signature obstruction stack
  (`obstruction.rs`), `GaussianRational` ℚ(i) and the
  `Outcome`/`Refused` railway (`core_types.rs`), and the richer
  standalone proof-checker (`standalone_calculi/witnessed_reasoning.rs`,
  860 lines). Whether the Python originals under `code/python/src/wdp/`
  remain available as the reference of record is outside this mirror.
- **External-reference fence (what this evidence does not establish):**
  consumers outside the mirror are not visible here. Another workspace
  crate cannot `use` orphan items through `engine_wdp` (they are not in
  its module tree), but external references by *path* — docs, scripts,
  `include_str!` from another crate, governance/policy file lists, or
  a human treating the tree as reference — cannot be ruled out from
  this mirror. Deletion should be preceded by a repo-wide grep for the
  73 paths / orphan module names at the pinned commit
  `5e0eb8dc0bb26700af80554e3945a2ec8710c1ee`, which this slice did not
  run. Reachability is static `mod`-closure, not compiler-verified
  (full build is fenced per `BASELINE.md`: 24 missing sibling path
  deps, cargo exits 101 at manifest loading).
- **Interim state staged by Slice B:** a retirement/reference banner at
  the top of staged `mod.rs` (73 files unreachable, competing owners
  named, deletion decision Jeremy's, do-not-wire warning). The orphan
  tree was **not** wired into `lib.rs` and no file was deleted.

### The 73 files

### `(root)` — 16 files, 2872 lines

| file (relative to `code/rust/wdp/`) | lines |
|---|---:|
| `canonical_chapters.rs` | 89 |
| `clock_comparison.rs` | 51 |
| `cochains.rs` | 242 |
| `core_types.rs` | 379 |
| `digest.rs` | 172 |
| `discrete_gauge_and_topology.rs` | 87 |
| `genesis_and_sn.rs` | 216 |
| `linalg.rs` | 110 |
| `mod.rs` | 51 |
| `observer_completion.rs` | 143 |
| `obstruction.rs` | 635 |
| `quantum_foundations.rs` | 121 |
| `rejection_and_compression.rs` | 187 |
| `sameness_and_refinement.rs` | 80 |
| `swap_coherence.rs` | 170 |
| `witness.rs` | 139 |

### `chapters/` — 23 files, 2714 lines

| file (relative to `code/rust/wdp/`) | lines |
|---|---:|
| `chapters/ch01_admitted_cut.rs` | 164 |
| `chapters/ch02_residuals_witness.rs` | 164 |
| `chapters/ch03_symmetry_retention.rs` | 172 |
| `chapters/ch04_cochains_quotients.rs` | 96 |
| `chapters/ch05_quantum_carriers.rs` | 247 |
| `chapters/ch06_succession_order.rs` | 142 |
| `chapters/ch07_duration_clocks.rs` | 80 |
| `chapters/ch08_multiplicity_weight.rs` | 76 |
| `chapters/ch09_probability_fences.rs` | 59 |
| `chapters/ch10_layered_observer.rs` | 136 |
| `chapters/ch11_intersubjective_descent.rs` | 79 |
| `chapters/ch12_observation_ladder.rs` | 93 |
| `chapters/ch13_measurement_extension.rs` | 75 |
| `chapters/ch14_self_reference.rs` | 59 |
| `chapters/ch15_authority_isolation.rs` | 55 |
| `chapters/ch16_spatial_curvature.rs` | 92 |
| `chapters/ch17_weighted_histories.rs` | 104 |
| `chapters/ch18_quantum_audit.rs` | 352 |
| `chapters/ch19_unpaid_interfaces.rs` | 228 |
| `chapters/ch20_relative_completeness.rs` | 71 |
| `chapters/ch21_open_obligations.rs` | 51 |
| `chapters/ch22_synthesis_calculus.rs` | 53 |
| `chapters/mod.rs` | 66 |

### `genesis_bridges/` — 25 files, 1128 lines

| file (relative to `code/rust/wdp/`) | lines |
|---|---:|
| `genesis_bridges/adapter_completeness.rs` | 14 |
| `genesis_bridges/admission_count.rs` | 17 |
| `genesis_bridges/causal_poset_swaps.rs` | 105 |
| `genesis_bridges/character_quotient.rs` | 58 |
| `genesis_bridges/context_floor.rs` | 25 |
| `genesis_bridges/difference_boundaries.rs` | 103 |
| `genesis_bridges/foundational_bridges.rs` | 17 |
| `genesis_bridges/gauge_and_transport.rs` | 74 |
| `genesis_bridges/guarded_chain.rs` | 22 |
| `genesis_bridges/legacy_adapters.rs` | 14 |
| `genesis_bridges/local_observation.rs` | 25 |
| `genesis_bridges/mod.rs` | 81 |
| `genesis_bridges/observer_future_compression.rs` | 144 |
| `genesis_bridges/original_observer.rs` | 9 |
| `genesis_bridges/policy_adapter.rs` | 19 |
| `genesis_bridges/presentation_completion.rs` | 23 |
| `genesis_bridges/presentation_duality.rs` | 30 |
| `genesis_bridges/primitive_floor.rs` | 17 |
| `genesis_bridges/proposal_admission.rs` | 38 |
| `genesis_bridges/refinement_factorization.rs` | 27 |
| `genesis_bridges/scale_factor_operators.rs` | 84 |
| `genesis_bridges/schedule_topology.rs` | 20 |
| `genesis_bridges/self_reference.rs` | 14 |
| `genesis_bridges/source25_transport.rs` | 13 |
| `genesis_bridges/vacuum_inscription.rs` | 135 |

### `standalone_calculi/` — 9 files, 3445 lines

| file (relative to `code/rust/wdp/`) | lines |
|---|---:|
| `standalone_calculi/axiom_auditor.rs` | 171 |
| `standalone_calculi/calculi.rs` | 264 |
| `standalone_calculi/dual_witness_lps.rs` | 334 |
| `standalone_calculi/lean_text.rs` | 409 |
| `standalone_calculi/mod.rs` | 55 |
| `standalone_calculi/prime_triad_router.rs` | 380 |
| `standalone_calculi/pyjson.rs` | 418 |
| `standalone_calculi/receipt_verifiers.rs` | 554 |
| `standalone_calculi/witnessed_reasoning.rs` | 860 |

## 2. Retired duplicate bodies (Slice B staged dedupes — bodies removed, files kept)

These are not file deletions; each file remains, with the copy replaced
by a re-export/wrapper preserving its public API and behaviour exactly.
Listed here so the retirement record is in one place.

| retired copy | single owner now | preservation |
|---|---|---|
| `genesis_guarded_history.rs::rational_text` body | `types.rs::rational_text` | `pub use crate::types::rational_text;` — bodies identical for every input (`is_integer()` is `denom == 1` in num-rational 0.4) |
| `ddc/parser.rs::format_fraction` body | `types.rs::rational_text` | `pub use crate::types::rational_text as format_fraction;` — owner body is the parser body verbatim (modulo parameter name) |
| `observation_cost.rs::rational_text` body | `types.rs::rational_text` | wrapper reducing first, then delegating — **not** a plain re-export: the observation copy canonicalized `BigRational::new_raw` unreduced/negative-denominator values (417 of 1,201 harness cases incl. raw constructions differ from the other two copies), and the wrapper preserves that exactly |
| `genesis_ongoing_adapter.rs::canonical_marked_triple` (private method) | `genesis_source_execution.rs::canonical_triple` (`pub(crate)`, unchanged) | call site now calls the owner; bodies were normalized-text identical, no literals |
| `coda/q/mod.rs` test fixtures `valid_packet`/`valid_qheld_request` bodies | `coda/q/mod.rs::test_fixtures` (`#[cfg(test)] pub(crate)`) | thin wrappers passing the original literals `"q:test"` / `"candidate:test"`; builder bodies moved verbatim modulo the id parameter |
| `coda/q/admission.rs` test fixtures `valid_packet`/`complete_qheld_request` bodies | same `test_fixtures` owner | thin wrappers passing `"q:admission:test"` / `"candidate:admission:test"`; the now-unused `ResidualSpec`/`TransportSpec` test import removed |

Not retired (checked, left alone): `ddc/mub_cochain.rs::rational_string`
(private, `value.to_string()`; `DUPLICATES.md` §6 lead only, outside this
slice's named scope) and the `engine_cochains`/`engine_obstruction`
triangle fixtures (hash-identical only because literals were blanked;
the complexes differ — `DUPLICATES.md` §8).

## 3. Verification performed (Slice B)

- Standalone `rustc --edition 2021 --test` on each affected file before
  (mirror) and after (staged files overlaid on a full mirror copy in
  `/tmp`): all 9 fail identically at the first unresolved external/crate
  import (`num_bigint`, `num_rational`, `linear_algebra`, `crate::…`),
  as `BASELINE.md` predicts — no affected file is std-only, so this
  establishes no compile proof, only that staging introduced no earlier
  failure. Full-crate build remains fenced per `BASELINE.md`.
- Extracted-body harness (offline cargo, `num-rational 0.4` from cache):
  old three rational bodies vs new owner + observation wrapper over
  1,201 values (normalized and `new_raw`, signs, zero, large) — exact
  agreement per copy, including the 417 raw-unreduced cases where
  observation differs from the other two; canonical-triple owner over
  all 512 triples in `0..8³`.
- Textual identity checks: staged `types::rational_text` body = old
  parser body modulo parameter name; staged `test_fixtures` builders =
  both old fixture copies modulo the id parameter; triple bodies
  normalized-identical. `rustfmt` parse (skip-children) clean on all 9
  staged files.
