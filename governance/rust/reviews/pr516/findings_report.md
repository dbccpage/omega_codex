# PR #516 Behavioral Review & Governance Record Audit Report

- **Reviewed revision:** `7a4429c99` (`campaign/rust-migration-m5-m7`, PR #516) against base `dd49bc46a` (`main`)
- **Worktree / branch:** `C:\Users\a343o\source\repos\omega_codex\.agents\worktrees\pr516-review` (`feat/pr516-review-and-governance-records`)
- **Toolchain & runtime versions:** `rustc 1.99.0 (b940084d7 2026-09-28)`, `cargo 1.99.0 (5f94df478 2026-08-27)`, Python `3.12` (`sqlite3 3.50.4` with `fts5`)
- **Machine-readable companion ledgers:**
  - [coverage_ledger.json](coverage_ledger.json) (`omega.pr516-coverage-ledger.v2`)
  - [pr516_recovery_manifest.json](../../manifests/pr516_recovery_manifest.json) (`omega.pr516-recovery-manifest.v1`)
  - [delta_manifest.csv](../../manifests/delta_manifest.csv) & [delta_manifest.json](../../manifests/delta_manifest.json)
  - [history_ledger.jsonl](../../history/history_ledger.jsonl) & [tfqm_terminal_assessments.json](../../history/tfqm_terminal_assessments.json)

---

## 1. Executive Summary

PR #516 eliminates `code/rust/src/tfqm_import/` (`0` files remaining under that path at `7a4429c99`) across `1,988` changed Git paths (`1,200` Rust entries: `703` `R100` byte-identical moves, `155` added/modified survivors, `342` deletions), cleanly builds the `76`-member Cargo workspace (`cargo metadata --offline --locked`), and preserves passing tests in `governance`, `tfqm_genesis_tm`, `omega_qed`, `engine_state`, and `omega_mub` (`367 passed; 0 failed` under default features plus `mub_normalized_triples` `9 passed`).

However, source and runtime verification expose concrete governance regressions and pre-existing defects that should be repaired and consolidated before treating PR #516 as governance-complete:

1. **P1 — `354` combined records deleted (`536` contract + `548` scoring history entries lost):** PR #516 deleted `354` `.contract.score.yaml` files (`351` Rust, `2` Python, `1` TOML subjects) whose `536` `contract_history` and `548` `scoring_history` entries have no matching kind and SHA-256 in the `620` surviving combined records. All `354` have now been recovered byte-for-byte from `dd49bc46a` (`329` mapped to surviving successors, `25` retired).
2. **P1 — Two vendored Szollosi MUB tests fail mathematically when un-gated:** `test_special_replay_calibration_and_krawczyk_isolation` (`120` roots) and `test_generic_sample_cover_isolating_84_rays` (`84` roots) in `code/rust/src/mub/native/mub6_szollosi_t5_cover.rs` were hidden behind `#[cfg(feature = "external_mub_certificates")]` with a false "unvendored external artifacts" comment despite both JSON fixtures existing under `atlas/archive/quantum_like_files/mub6/research/five_derivations_20261015/`. Executing them fails on root `0` (`0 passed; 2 failed`, exit `101`) with `MissingCertificate(RationalBox5D::unit_cube())` because the RUR root boxes are ultra-anisotropic (`aspect ratio > 10^100` up to $\approx 2^{2641}$ on `101/120` special and `5/84` generic roots), causing raw Krawczyk box contraction $K(X) \subset \operatorname{int}(X)$ to fail in the narrowest coordinates.
3. **P1 — Hardcoded `3 == 3` in `verify_dim3_f3_unbiased_ray_pair_exists` & leaked MUB temp dirs on panic:** `mub6_szollosi_t5_cover.rs:684-687` still evaluates `let raw_overlap_sq = 3; raw_overlap_sq == 3`, and `6` MUB test files (`d6_exact_path_b_gate_candidates.rs`, `d6_exact_second_basepoint_probe.rs`, `mub6_atlas_c2.rs`, `mub6_chm_registry.rs`, `mub6_r1_parametric_cover.rs`, `szollosi_triad_solver.rs`) clean up temp directories only via post-assertion `remove_dir_all` rather than RAII `Drop`.
4. **P1 — Lost build-script coverage from retired `tfqm_import` aggregate:** `dd49bc46a:code/rust/src/tfqm_import/Cargo.toml` invoked `code/rust/build.rs`, covering `../algebraic_fields`, `../homology/src/tfqm`, and all `53` `[[test]]` targets. At `7a4429c99`, `code/rust/build.rs` sits uninvoked; `omega_mub/Cargo.toml` declares `governance` in `[build-dependencies]` and has `src/mub/build.contract.score.yaml`, yet `src/mub/build.rs` is missing. `algebraic_fields`, `engine_homology`, `omega_qed`, `engine_quantum_physics`, and `engine_wdp` also lack `build.rs`.
5. **P1 — Stale bindings and orphaned companions (`224` digest mismatches, `219` absent paths, `cli_review`):** Of `620` surviving combined records, `224` have bound vs actual SHA-256 mismatches (`142` inherited stale unchanged, `40` inherited stale & modified in #516, `41` introduced in #516 without rebinding including `genesis_tm.rs`, `1` new `src/mub/Cargo.toml`), `60` have top-level `artifact` vs `contract.artifact.path` mismatches (e.g., `lggr_evaluation`), `219` name absent paths (`216` inherited `.rs`, `2` inherited `.toml`, `1` #516-introduced `code/rust/tests/cli_review.rs` whose `.rs` moved to `src/quantum_physics/tests/cli_review.rs`), and `3` `tests/*.rs` have duplicate active `.contract.score.yaml` companions.

---

## 2. Executed Verification Ledger (Measured on `7a4429c99`)

All Cargo commands ran single-threaded (`-j 1`) with `--offline --locked`, `CARGO_INCREMENTAL=0`, `CARGO_PROFILE_DEV_DEBUG=0`, `CARGO_TARGET_DIR=$env:TEMP\target_pr516_review`.

| Command Scope | Exit | Outcome & Counts | Classification & Notes |
|---|---:|---|---|
| `cargo metadata --offline --locked --format-version 1` | 0 | `76` ws members (`65` explicit + `13` glob), `12` standalone manifests, `73` lib / `153` bin / `809` test / `14` custom-build / `64` example targets | Reproduced pass; `0` Cargo cycle errors; `62` ws crates lack `build.rs` |
| `cargo test ... -p governance` | 0 | `58 passed; 0 failed` (`lib`), `10 passed; 0 failed` (`governance-check`) | Reproduced pass |
| `cargo test ... -p tfqm_auth_incompleteness --all-targets` | != 0 | `lib` `0`, `main` `0`, `--test carrier_candidates`: **`0 passed; 8 failed`** (`NotFound` on `PREFIX_MAP` old `atlas/archive/papers/foundations/authorization_incompleteness/`) | **Pre-existing failure on `dd49bc46a`** (zero diff in `src/auth_incompleteness`; broken since `f12fe4721` archive move) |
| `cargo test ... -p tfqm_genesis_tm` | 0 | `18 passed; 0 failed; 0 ignored` (`lib`), `0` doc-tests | Reproduced pass; emitted `[BINDING]` SHA-256 mismatch & `[COMPLETENESS]` warnings due to 1-line #516 doc-comment edit |
| `cargo test ... -p omega_qed --all-targets` | 0 | `26 passed; 0 failed` (`lib`), `12 passed; 0 failed` (`fqcd_strong_coupling_area_law_test`) | Reproduced pass |
| `cargo test ... -p engine_state --all-targets` | 0 | `29 passed; 0 failed` (`lib`) | Reproduced pass (`CARGO_MANIFEST_DIR` anchored, 5 `ancestors()` levels verified in source) |
| `cargo test ... -p omega_mub --lib --features external_mub_certificates -- test_special_replay_calibration_and_krawczyk_isolation test_generic_sample_cover_isolating_84_rays` | 101 | **`0 passed; 2 failed`** (`398 filtered out`, `5.81s`) | **Reproduced PR #516 / native MUB failure:** both panic at `MissingCertificate(RationalBox5D::unit_cube())` on root `0` due to extreme RUR anisotropy |
| `cargo test ... -p omega_mub --lib` | 0 | `367 passed; 0 failed; 18 ignored` (`866.22s` debug) | Reproduced pass; `18` `#[ignore]`d tests audited individually in Section 4 |
| `cargo test ... -p omega_mub --test mub_normalized_triples` | 0 | `9 passed; 0 failed` (`0.24s`) | Reproduced pass |
| `cargo test ... -p omega_mub --test dita_torus_replay -- source_receipt_and_full_gauge_domain` | 0 | `1 passed; 0 failed; 2 filtered out` (`0.02s`) | Reproduced pass; all `15/15` `sources_sha256` in `replay.rust-workspace.json` match Git blobs |
| `cargo test ... -p engine_quantum_physics --all-targets`, `engine_wdp`, `checks_g02`, `checks_g03`, `checks_g04 --test tripartite` (`task-2415`) | cancelled | `engine_quantum_physics` lib finished compiling; test execution cancelled when pivoting to consolidated Phase 0/1 plan | **Not completed at `7a4429c99`** (explicitly marked unverified) |

---

## 3. Target Reconciliation & PR #516 Count Discrepancies

- **Former `53` `[[test]]` targets from `dd49bc46a:code/rust/src/tfqm_import/Cargo.toml`:** `51/53` are registered by target name at `7a4429c99`. The remaining `2/53` (`c500_archive` -> `code/rust/tests/tfqm_fqm_archive/c500.rs` and `finite_qm_publication` -> `code/rust/tests/tfqm_fqm_archive/publication.rs`) exist on disk unregistered because `atlas/archive/finite_quantum_mechanics/` is absent at both `dd49bc46a` and `7a4429c99` (`0` files).
- **M6 subtotal vs headline (`4,434` vs `4,444`):** The `17` printed M6 package/target subtotals (`1089 + 70 + 43 + 176 + 29 + 295 + 367 + 3 + 9 + 1481 + 38 + 149 + 196 + 290 + 54 + 122 + 23`) sum to **`4,434`**, leaving an exact **`10`-test gap** relative to the `4,444` headline claim.
- **`engine_contracts` build warnings:** Emits `CONTRACT_BINDING_AUDIT_NOT_RUN` (missing Anomalon path `omega_engine/crates_rs/Cargo.toml`), `PROJECTION_RECONCILIATION_INCOMPLETE: 83 reviewed, 262 unreconciled`, and `NON_V1_CONTRACT_ACCOUNTED_NOT_VALIDATED` warnings during compilation.

---

## 4. Feature-Gated & Ignored MUB Tests Audit

- **`18` `#[ignore]`d tests in `omega_mub`:** `1` in `deep_run/tests.rs` (external export receipt), `2` in `d10_gtfoc_cross_validation.rs` (expensive transport audits), `4` in `d6_sos_float_sdp.rs` (Stage B f64 diagnostics), `2` in `local_transport.rs` (external export receipts), `7` in `mub6_cover_run.rs` (heavy 5-torus covers), `1` in `mub6_dita_seed_cover.rs` (reasonless `#[ignore]` on `single_presplit_chunk_can_complete_at_moderate_depth`), and `1` in `mub6_f6_external_b3.rs` (heavy $24\times 24$ F6 lattice census).
- **`15` `#[cfg(feature = "external_mub_certificates")]` tests:**
  - `13` tests (`3` in `mub6_basis_extension_packet.rs`, `6` in `mub6_dita_seed_cover.rs`, `4` in `mub6_moduli_atlas.rs`) reference `code/rust/tests/mub/artifacts/{gauge_fixed_5_torus_*,dita_seed_F6_*}` JSON files that do not exist in git history; keep gated with explicit missing-artifact comments.
  - `2` tests (`test_special_replay_calibration_and_krawczyk_isolation`, `test_generic_sample_cover_isolating_84_rays`) load vendored `special_replay.json` (`120` roots) and `generic_replay.json` (`84` roots); un-gate with uniform box enclosure around RUR midpoints (`min_half_width = 10^-20`), pairwise disjointness checks, strict Krawczyk contraction, and a negative-control test verifying raw anisotropic `root[0]` returns `MissingCertificate`.

---

## 5. L4/D Acceptance-Floor Breakdown Across `code/rust`

Under `governance/policy.json` (`is_complete == true`, `level ∈ {L4, L5}`, `composite_grade >= D`):

- **Base (`dd49bc46a`):** `974` combined records — **`81` pass** (`80 L4D`, `1 L4C`); **`893` fail/incomplete** (`872` with 5 unassessed gates, `1` with 4 unassessed gates, `15 L1D`, `2 L2D`, `3 L3D`).
- **PR #516 (`7a4429c99`):** `620` combined records — **`81` pass** (`80 L4D`, `1 L4C`); **`539` fail/incomplete** (`524` with 5 unassessed gates, `1` with 4 unassessed gates, `13 L1D`, `1 L3D`).
- **Consolidated view (`4,011` live `.rs` files in `delta_manifest.csv` including recovered + TFQM matches):** `78 L4D`, `1 L4C`, `3 L3D`, `2 L2D`, `5 L1D`, `636 INCOMPLETE(L1)`, `1 INCOMPLETE(UNSET)`, `3,285 UNTRACKED`.
- **Unowned non-workspace `.rs` sources under `code/rust/src/`:** `298` `.rs` files lie outside all `76` Cargo workspace members (`spine`: `161`, `wdp`: `39`, `wdp_genesis_bridges`: `26`, `presentation`: `20`, `wdp_quantum_supplements`: `14`, `po`: `11`, `wdp_standalone_calculi`: `11`, `tools`: `7`, `gauge_selection`: `5`, root `src/`: `4`).

---

## 6. Wider Design & Architecture Notes

1. **Workspace `build.rs` vs `toml_edit`:** Restoring pinned-boilerplate `build.rs` (`governance::verify_crate_contracts!()`) across split crates works best by extending `governance::buildtime` with a zero-dependency Cargo manifest path extractor for `[lib]`/`[[test]]`/`[[bin]]`/`[[example]]` targets so `--offline --locked` requires zero new dependencies and keeps `pinned_boilerplate` SHA-256 unchanged.
2. **Unified folder-per-source governance layout:** Relocating all Rust `.contract.score.yaml` and `71` `.doc.yaml` files into `governance/rust/records/<rel_path_under_code_rust>/` (with `governance/rust/retired/` for historical/absent subjects) keeps `code/rust/src` uncluttered during upcoming Anomalon/TFQM crate consolidations, prevents silent deletes via reverse `--changed-since` resolution, and feeds the disposable `.cache/rust_governance_records.sqlite3` FTS5 index.
3. **Standalone non-workspace manifests:** `12` `Cargo.toml` files (`src/tools/der117_bridge` + `11` under `tests/`) remain outside the root workspace and should be tracked explicitly in `gaps` / M7 follow-up.

---

## 7. Claim Hygiene Summary

1. **What this report supports:** Exact Git diff/record counts between `dd49bc46a` and `7a4429c99`, complete byte recovery of all `354` deleted combined records (`0` unmatched history entries), exact rename-aware attribution of all `224` digest mismatches, L4/D floor gaps across `4,011` live `.rs` sources, and executed Cargo results for `governance`, `tfqm_auth_incompleteness`, `tfqm_genesis_tm`, `omega_qed`, `engine_state`, and `omega_mub`.
2. **What this report does not support:** Full workspace test passage across unexecuted crates (`engine_quantum_physics`, `engine_wdp`, `checks_g02`–`g10`, `normal_forms`, `engine_majorana`, etc.) or `L4D+` semantic certification for modules whose score records are incomplete or stale.
3. **Narrowest defensible claim:** PR #516 cleanly removes `src/tfqm_import/` and compiles the `76`-member Cargo workspace offline, while dropping `354` combined records, masking `2` failing Szollosi MUB tests behind `external_mub_certificates`, leaving `verify_dim3_f3_unbiased_ray_pair_exists` hardcoded, and losing aggregate `build.rs` test/source coverage — all of which are indexed and ready for Phase 1 remediation commits.
4. **Next test needed:** Execute `governance/rust/test_index_records.py`, apply the Phase 1 MUB/governance/`build.rs`/migration commits, and re-run the scoped Phase 1 Cargo verification suite (`-p governance`, `-p omega_mub --lib -- mub6_szollosi_t5_cover`, `-p omega_mub --test mub_normalized_triples`, `-p tfqm_genesis_tm`, `-p omega_qed --all-targets`).
