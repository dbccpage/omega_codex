# wdp consolidation — Slice 1 inventory

`AuthorityEffect: None`. Inventory only; nothing pushed, nothing modified upstream.

## Provenance / fences

- Repo `dbccpage/omega_codex`, subtree `code/rust/wdp`, pinned at commit `5e0eb8dc0bb26700af80554e3945a2ec8710c1ee` (the ref in the first directory listing's URLs; every subsequent fetch passed this SHA explicitly).
- Fetched recursively and sequentially via `/opt/hatch/bin/github call-read-tool get_file_contents` (17 directory listings + 422 file bodies + 1 parent `code/rust/Cargo.toml` + 1 PR read). No 429 encountered; no partial fence needed.
- Mirror: `~/workspace/wdp_consolidation/src/code/rust/wdp/...` preserving repo paths. Every mirrored file's git blob SHA-1 (`blob <len>\0` + bytes) matches the listing SHA: **422/422, 0 mismatches, 0 errors, 0 skipped**. No file exceeds 200 KB (largest: `prime_algos/prime_algorithm_2.rs`, 123,505 B; second `solver_of_solvers.rs`, 100,823 B), so the >200 KB binary-skip rule never triggered; there are no binary files at all.
- Fetch bookkeeping: `~/workspace/wdp_consolidation/_listing.json`, `_fetch_state.json`, `_pr1133.json`.
- Line counts are newline-based; test counts are `#[test]`-attribute occurrences (regex `#\[(\w+::)?test\b`), not executed tests. No build was run in this slice; reachability below is static `mod`-declaration closure, not compiler-verified.

## Totals

- **422 files** (415 `.rs`, 2 `.md`, 2 `.py`, 1 `.toml`, 1 `.json`, 1 extensionless `LICENSE`), **4,272,448 bytes**, **121,289 lines**, **902 `#[test]` attributes**.
- 17 directories: root + `bin, chapters, coda, coda/q, ddc, examples, fixtures, fixtures/genesis_derivation, genesis_bridges, genesis_report_runtime, guarded_chain_transport, prime_algos, standalone_calculi, tests, tests/common, tests/derivation_controls`.
- Root holds 115 files (112 `.rs` + `Cargo.toml` + `LICENSE` + `po000_24g2.md`).
- No two files are byte-identical (0 duplicate blob SHAs). Duplicate basenames: `mod.rs` ×9; `genesis_bell.rs`, `genesis_construction.rs`, `guarded_chain_transport.rs`, `question_preserving_encoding.rs`, `types.rs`, `witnessed_reasoning.rs`, `witnessed_reasoning_replay.rs` ×2 each (root module vs example/standalone namesakes).

## Per-directory counts

| directory | files | .rs | lines | #[test] | bytes |
|---|---:|---:|---:|---:|---:|
| `(root)` | 115 | 112 | 49,837 | 185 | 1,822,775 |
| `tests` | 159 | 159 | 25,355 | 302 | 831,782 |
| `coda` | 36 | 36 | 11,549 | 132 | 417,416 |
| `ddc` | 16 | 15 | 9,979 | 149 | 350,646 |
| `prime_algos` | 13 | 13 | 8,364 | 110 | 298,488 |
| `standalone_calculi` | 9 | 9 | 3,445 | 0 | 123,408 |
| `bin` | 9 | 9 | 3,300 | 4 | 117,421 |
| `chapters` | 23 | 23 | 2,714 | 0 | 103,125 |
| `fixtures` | 3 | 0 | 2,661 | 0 | 57,442 |
| `examples` | 12 | 12 | 1,970 | 12 | 77,708 |
| `genesis_bridges` | 25 | 25 | 1,128 | 0 | 40,450 |
| `guarded_chain_transport` | 1 | 1 | 713 | 0 | 22,954 |
| `genesis_report_runtime` | 1 | 1 | 274 | 8 | 8,833 |
| **total** | **422** | **415** | **121,289** | **902** | **4,272,448** |

Sub-directory detail: `coda` = 15 files/2,954 lines/22 tests + `coda/q` 21/8,595/110; `tests` = 4/1,416/19 + `tests/common` 1/121/0 + `tests/derivation_controls` 154/23,818/283; `fixtures` = `records.json` (49,385 B, 2,406 lines) + `fixtures/genesis_derivation/{model.py,observe.py}` (255 lines).

## Cargo / workspace structure

- Exactly **one** `Cargo.toml` under `wdp/` (no nested crates, no `[workspace]` table in it): package **`engine_wdp`** v0.1.0, edition 2021, `[lib] path = "lib.rs"`, `doctest = false`.
- `autobins = false`, `autoexamples = false`, `autotests = false` — all targets are explicit: **9 `[[bin]]`** (all of `bin/`), **12 `[[example]]`** (all of `examples/`), **4 `[[test]]`** (all four root files of `tests/`). Comment in the manifest: "Upstream unit tests and examples are not built here; code/rust only links the library."
- Parent `code/rust/Cargo.toml` is the workspace root (82 member entries incl. a `checks/*` glob; `exclude = ["anomalon"]`, resolver 2): `"wdp"` is a member (line 56), not a default-member, and `[workspace.dependencies]` re-exports `engine_wdp = { path = "wdp" }`. Workspace lints deny `non_snake_case`/`non_camel_case_types`/`non_upper_case_globals`.
- Dependencies (all path deps are siblings under `code/rust/`, outside this slice's mirror): 22 workspace path crates (`engine_wire_primitives`, `engine_policy`, `engine_types`, `engine_certifiers`, `engine_epk`→`lggr/evaluation`, `lggr_derivations`→`lggr`, `engine_measurement`, `engine_homotopy_type_theory`, `engine_functional`, `engine_homology`, `linear_algebra`, `engine_holonomy`, `engine_kernel`, `engine_combinatorics`, `engine_quantum_physics`, `engine_finite_probability`, `engine_number_theory`, `engine_solvers`, `engine_category_theory`, `engine_general_relativity`, `engine_replay`, `omega_ooutwire_primitives`) + crates.io `nalgebra 0.33`, `num-bigint/num-rational 0.4` (serde), `num-traits 0.2`, `serde/serde_json`, `thiserror 2`, `blake3 1.8`, `sha2 0.10`, `hex 0.4`. Build-dep: `governance` (path). Dev-deps: `engine_homology`, `engine_majorana`, `serde_yaml 0.9`.
- `build.rs` (5 lines) is the byte-identical workspace governance hook (`governance::verify_crate_contracts!()`), pinned by SHA-256 in `governance/policy.json` per its own comment — do not edit it in consolidation.

## Licensing

- `code/rust/wdp/LICENSE` (4,644 B): **PolyForm Noncommercial License 1.0.0**, `Required Notice: Copyright 2026 Jeremy H. Carroll (https://github.com/dbccpage)`. It is the only LICENSE file in the subtree.
- The sole `Cargo.toml` declares `license = "PolyForm-Noncommercial-1.0.0"` — consistent with the LICENSE file. No `license-file` field, no per-file SPDX headers were checked in this slice (fence: header scan not run).
- Consolidation consequence: any code moved *out* of `wdp/` into a differently-licensed crate, or *into* `wdp/` from one, crosses this license boundary; moves within `wdp/` do not.

## PR #1133

- **Merged.** "DDC: one home in `code/rust/wdp/ddc`, close symbol_game letter drift" — created 2026-12-08T12:29:02Z, merged/closed 2026-12-09T00:58:08Z by `dbccpage`, head `arlo/ddc-one-home` @ `a46114cf204316d60ab3b7b074396a02f8b5a3c5`, base `main` @ `6bb3c74792ed40acd5ee9ab5dd481d4a91855fc7`, 1 commit, 4 files, +231/−7, not a draft.
- Its `ddc/DDC_HOME.md` and `ddc/tape_rules.rs` are present in the pinned tree; `ddc/mod.rs` declares `pub mod tape_rules;`. The DDC home decision is landed, not pending — consolidation should treat `code/rust/wdp/ddc/` as the settled DDC home.

## Module tree

- `lib.rs` (425 lines) declares **98 `pub mod`s**; static closure from `lib.rs` reaches **316 of 415 `.rs` files**. Two declarations use `#[path]` renames: `pub mod cochains` → `engine_cochains.rs`, `pub mod obstruction` → `engine_obstruction.rs`; one reaches into the tests tree: `pub mod paper_derivation_controls` → `tests/derivation_controls/mod.rs`, which makes the 154 derivation-control files (23,818 lines, 283 tests) **library modules**, not integration tests — despite living under `tests/` and `autotests = false`.
- Sub-tree `mod.rs` files: `chapters` (22 mods), `coda` (15, incl. `q`), `coda/q` (20), `ddc` (14), `genesis_bridges` (24), `prime_algos` (12), `standalone_calculi` (8), `tests/derivation_controls` (154, mostly explicit `#[path]`). `guarded_chain_transport/sparse.rs` and `genesis_report_runtime/tests.rs` are submodules of the same-named root files; `tests/common/genesis_bell_cases.rs` is pulled in by a test target.
- Cargo target roots (9 bin + 12 example + 4 test + `build.rs`) reach 27 files. One unresolved `mod` in that closure points outside the subtree: `tests/reconstruction_certificate_guard.rs` → `../../reconstruction_certificate.rs` (= `code/rust/reconstruction_certificate.rs`, not mirrored; fence).

### Headline finding: an orphaned legacy tree (73 files)

- Root `mod.rs` (51 lines) is **not declared anywhere** — `lib.rs` has no `mod` for it and no target references it. Its closure is exactly **73 files / 10,159 lines / 2 tests**, with **zero overlap** with the `lib.rs` closure. These are precisely the 73 `.rs` files unreachable from lib + all Cargo targets:
  - root (16): `mod.rs`, `canonical_chapters.rs`, `clock_comparison.rs`, `cochains.rs`, `core_types.rs`, `digest.rs`, `discrete_gauge_and_topology.rs`, `genesis_and_sn.rs`, `linalg.rs` (the only 2 tests in the orphan tree), `observer_completion.rs`, `obstruction.rs` (635 lines), `quantum_foundations.rs`, `rejection_and_compression.rs`, `sameness_and_refinement.rs`, `swap_coherence.rs`, `witness.rs`
  - `chapters/` (23 files, 2,714 lines, 0 tests), `genesis_bridges/` (25, 1,128, 0), `standalone_calculi/` (9, 3,445, 0)
- Per its own doc comment, root `mod.rs` is the 2026-11-12 port of `code/python/src/wdp/` "consolidated together with `genesis_bridges` and `standalone_calculi` directly under `code/rust/wdp/`". The live crate has since grown around it (`engine_cochains.rs`/`engine_obstruction.rs` shadow the orphan `cochains.rs`/`obstruction.rs` under the same module names via `#[path]`). Whether the orphan tree is dead weight, a reference port, or awaiting re-wiring is the first consolidation decision; this slice only establishes that nothing in the crate compiles it.
- Fence: reachability is static `mod`-closure. `include_str!` references exist (`question_preserving_encoding.rs` includes its own source, the example of the same name, and two files outside `wdp/`; `coda/q/finite_qm_types.rs` includes its own source) — none points into the orphan tree, but a full text-reference scan (docs, string literals, external crates referencing orphan paths) was not run.

## Largest files

| file | lines | #[test] |
|---|---:|---:|
| `prime_algos/prime_algorithm_2.rs` | 3,327 | 49 |
| `solver_of_solvers.rs` | 2,659 | 22 |
| `genesis_guarded_history.rs` | 2,575 | 0 |
| `fixtures/records.json` | 2,406 | — |
| `dag_witnesses.rs` | 2,234 | 3 |
| `ddc/mod.rs` | 2,070 | 64 |
| `ddc/mub_cochain.rs` | 1,924 | 18 |
| `institution.rs` | 1,831 | 3 |
| `ddc/agent_contract.rs` | 1,214 | 7 |
| `coda/q/product_vertical_slice.rs` | 1,166 | 10 |
| `ddc/op_verification.rs` | 1,004 | 20 |
| `po000_24g2.rs` | 980 | 16 |

Most-tested files: `ddc/mod.rs` (64), `prime_algos/prime_algorithm_2.rs` (49), `solver_of_solvers.rs` (22), `ddc/op_verification.rs` (20), `coda/q/mod.rs` (18), `ddc/mub_cochain.rs` (18), `po000_24g2.rs` (16), `coda/q/bridge_admission.rs` (16). Zero-test directories: `chapters`, `genesis_bridges`, `standalone_calculi` (all orphan-tree), `fixtures`.

## Appendix: `lib.rs` modules by size (closure lines/tests)

| module | file | files in closure | lines | #[test] |
|---|---|---:|---:|---:|
| `paper_derivation_controls` | `tests/derivation_controls/mod.rs` | 155 | 23,964 | 286 |
| `coda` | `coda/mod.rs` | 36 | 11,549 | 132 |
| `ddc` | `ddc/mod.rs` | 15 | 9,922 | 149 |
| `prime_algos` | `prime_algos/mod.rs` | 13 | 8,364 | 110 |
| `solver_of_solvers` | `solver_of_solvers.rs` | 1 | 2,659 | 22 |
| `genesis_guarded_history` | `genesis_guarded_history.rs` | 1 | 2,575 | 0 |
| `dag_witnesses` | `dag_witnesses.rs` | 1 | 2,234 | 3 |
| `institution` | `institution.rs` | 1 | 1,831 | 3 |
| `guarded_chain_transport` | `guarded_chain_transport.rs` | 2 | 1,641 | 0 |
| `po000_24g2` | `po000_24g2.rs` | 1 | 980 | 16 |
| `gauge_classification` | `gauge_classification.rs` | 1 | 907 | 8 |
| `wdp_source_packet` | `wdp_source_packet.rs` | 1 | 904 | 0 |
| `genesis_report_runtime` | `genesis_report_runtime.rs` | 2 | 893 | 8 |
| `kan_wdp_bridge` | `kan_wdp_bridge.rs` | 1 | 837 | 6 |
| `application_kernel` | `application_kernel.rs` | 1 | 765 | 2 |
| `joint_support_recovery` | `joint_support_recovery.rs` | 1 | 733 | 0 |
| `empirical_adapter` | `empirical_adapter.rs` | 1 | 730 | 0 |
| `genesis_primitive_execution` | `genesis_primitive_execution.rs` | 1 | 730 | 0 |
| `stochastic_package` | `stochastic_package.rs` | 1 | 720 | 0 |
| `distinct_image_completion` | `distinct_image_completion.rs` | 1 | 697 | 0 |
| `wdp_rust_routes` | `wdp_rust_routes.rs` | 1 | 692 | 9 |
| `legacy_observer_adapters` | `legacy_observer_adapters.rs` | 1 | 689 | 0 |
| `retention` | `retention.rs` | 1 | 688 | 5 |
| `covering_edge_descent` | `covering_edge_descent.rs` | 1 | 660 | 0 |
| `authority_gap` | `authority_gap.rs` | 1 | 657 | 8 |
| `po000_exact` | `po000_exact.rs` | 1 | 650 | 4 |
| `measurement_packet` | `measurement_packet.rs` | 1 | 631 | 0 |
| `genesis_admission_execution` | `genesis_admission_execution.rs` | 1 | 598 | 0 |
| `observation_cost` | `observation_cost.rs` | 1 | 596 | 0 |
| `composition` | `composition.rs` | 1 | 577 | 0 |
| `bridges` | `bridges.rs` | 1 | 561 | 6 |
| `quantum_geometries` | `quantum_geometries.rs` | 1 | 558 | 4 |
| `genesis_future_compression` | `genesis_future_compression.rs` | 1 | 524 | 0 |
| `question_preserving_encoding` | `question_preserving_encoding.rs` | 1 | 522 | 0 |
| `amplitude_bridge` | `amplitude_bridge.rs` | 1 | 517 | 0 |
| `genesis_carrier` | `genesis_carrier.rs` | 1 | 516 | 0 |
| `phi1_d_sel` | `phi1_d_sel.rs` | 1 | 516 | 5 |
| `cochains` | `engine_cochains.rs` | 1 | 512 | 6 |
| `observer_site` | `observer_site.rs` | 1 | 511 | 4 |
| `instrument_adapter` | `instrument_adapter.rs` | 1 | 510 | 0 |
| `genesis_observer` | `genesis_observer.rs` | 1 | 500 | 0 |
| `policy_observer_adapter` | `policy_observer_adapter.rs` | 1 | 494 | 0 |
| `institution_ic` | `institution_ic.rs` | 1 | 491 | 0 |
| `genesis_questions` | `genesis_questions.rs` | 1 | 482 | 0 |
| `genesis_geometry` | `genesis_geometry.rs` | 1 | 481 | 2 |
| `obstruction` | `engine_obstruction.rs` | 1 | 469 | 3 |
| `presheaf` | `presheaf.rs` | 1 | 453 | 6 |
| `observer` | `observer.rs` | 1 | 446 | 2 |
| `genesis_ongoing_adapter` | `genesis_ongoing_adapter.rs` | 1 | 444 | 0 |
| `observer_adapter_completeness` | `observer_adapter_completeness.rs` | 1 | 429 | 4 |
| `calibrated_reports` | `calibrated_reports.rs` | 1 | 428 | 0 |
| `genesis_source_execution` | `genesis_source_execution.rs` | 1 | 418 | 0 |
| `primitive_axiomatics` | `primitive_axiomatics.rs` | 1 | 401 | 5 |
| `genesis_balance_transition` | `genesis_balance_transition.rs` | 1 | 386 | 0 |
| `carrier_binding` | `carrier_binding.rs` | 1 | 384 | 10 |
| `self_reference_adapter` | `self_reference_adapter.rs` | 1 | 377 | 0 |
| `mutation_suite` | `mutation_suite.rs` | 1 | 369 | 7 |
| `profile_evaluator` | `profile_evaluator.rs` | 1 | 367 | 0 |
| `genesis_computation` | `genesis_computation.rs` | 1 | 362 | 0 |
| `action_observation` | `action_observation.rs` | 1 | 353 | 6 |
| `genesis_construction` | `genesis_construction.rs` | 1 | 340 | 0 |
| `clock_adequacy_adapter` | `clock_adequacy_adapter.rs` | 1 | 329 | 4 |
| `connection` | `connection.rs` | 1 | 326 | 3 |
| `genesis_passage` | `genesis_passage.rs` | 1 | 326 | 0 |
| `genesis_gauge_result` | `genesis_gauge_result.rs` | 1 | 315 | 0 |
| `proposal_admission_bridge` | `proposal_admission_bridge.rs` | 1 | 301 | 0 |
| `genesis_refusal` | `genesis_refusal.rs` | 1 | 298 | 0 |
| `genesis_bell` | `genesis_bell.rs` | 1 | 296 | 0 |
| `empirical_repair` | `empirical_repair.rs` | 1 | 294 | 4 |
| `phi1_coda_adapter` | `phi1_coda_adapter.rs` | 1 | 267 | 0 |
| `calibration_adapter` | `calibration_adapter.rs` | 1 | 266 | 4 |
| `functional_classification` | `functional_classification.rs` | 1 | 249 | 0 |
| `types` | `types.rs` | 1 | 245 | 1 |
| `legacy_six_observer` | `legacy_six_observer.rs` | 1 | 236 | 0 |
| `relational_retention` | `relational_retention.rs` | 1 | 231 | 2 |
| `observer_world_adapter` | `observer_world_adapter.rs` | 1 | 213 | 0 |
| `difference` | `difference.rs` | 1 | 210 | 3 |
| `genesis_joint_dynamics` | `genesis_joint_dynamics.rs` | 1 | 187 | 0 |
| `fenchel_duality` | `fenchel_duality.rs` | 1 | 184 | 1 |
| `genesis_marked_result` | `genesis_marked_result.rs` | 1 | 171 | 0 |
| `tolerance_retention` | `tolerance_retention.rs` | 1 | 165 | 1 |
| `genesis_translation` | `genesis_translation.rs` | 1 | 165 | 0 |
| `path_kernel_gluing` | `path_kernel_gluing.rs` | 1 | 162 | 0 |
| `error` | `error.rs` | 1 | 148 | 0 |
| `po000_projection_obstruction` | `po000_projection_obstruction.rs` | 1 | 126 | 1 |
| `genesis_transport_descent` | `genesis_transport_descent.rs` | 1 | 122 | 0 |
| `witnessed_reasoning` | `witnessed_reasoning.rs` | 1 | 114 | 0 |
| `meron_time_adapter` | `meron_time_adapter.rs` | 1 | 113 | 0 |
| `genesis_guard_report` | `genesis_guard_report.rs` | 1 | 108 | 0 |
| `meron_field_adapter` | `meron_field_adapter.rs` | 1 | 96 | 0 |
| `witnessed_reasoning_replay` | `witnessed_reasoning_replay.rs` | 1 | 92 | 0 |
| `wdp_lggr_chromatic` | `wdp_lggr_chromatic.rs` | 1 | 88 | 0 |
| `finite_cost_report` | `finite_cost_report.rs` | 1 | 75 | 0 |
| `rational_phase_bridge` | `rational_phase_bridge.rs` | 1 | 72 | 0 |
| `genesis_realification_adapter` | `genesis_realification_adapter.rs` | 1 | 58 | 0 |
| `dyadic_character_adapter` | `dyadic_character_adapter.rs` | 1 | 57 | 0 |
| `wdp_kernel_check` | `wdp_kernel_check.rs` | 1 | 51 | 1 |
| `sql_normal_form` | `sql_normal_form.rs` | 1 | 44 | 0 |

Note: closure sums double-count shared submodules across rows (e.g. derivation controls are counted once, under `paper_derivation_controls`); rows are for relative sizing, not additive totals.

