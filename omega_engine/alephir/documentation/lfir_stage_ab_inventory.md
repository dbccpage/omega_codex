# LFIR Stage A+B — Inventory, Enumeration Census, and Repair Receipt

AuthorityEffect: None. Toolchain: Lean `leanprover/lean4:v4.35.0` (both
`lean-toolchain` files at the pin), Python 3.12.3, cargo via rustup (offline).

## Pin and delta

- Inventory pin (live main at launch): **`6fa8c1ce9752ff13ab8b3ca7baf9169a39b03476`**
  ("Arlo/anomalon problem sets condense (#1683)", 2026-12-26T19:59:21Z).
  Before the PR was created, main advanced again to
  **`508e3cfb5d48b74302870a6e5fce747f1e15b665`** (#1684 merged, #1685
  archive-Rust deletion sweep), which is this PR's base. Recomputed at
  `508e3cfb`: the file-list delta vs `6fa8c1ce` is exactly **one added
  file** (`omega_engine/moscow/pmo/plans/moscow_govt_sap_cogops_tao_10_claim_attack.md`),
  the `.lean` total is unchanged (228,654), and every LFIR owner path
  below is byte-identical between the two pins (owner-tree count 1,347
  at both). All owner counts and test results below therefore hold at
  the PR base; the only stale figure is tracked-files total, 312,621 at
  `6fa8c1ce` vs 312,622 at `508e3cfb`.
- Jeremy's clone confirmation named base `0f986374` (#1682). Main moved by
  exactly one PR between confirmation and execution. Delta
  `0f986374..6fa8c1ce` = 8 files, all under
  `experiments/.anomalon_problem_sets/` — **no LFIR owner path changed**.
  The inventory below is against `6fa8c1ce`, stated prominently per the
  launch brief.
- Method fence: the clone is blobless. A full checkout was attempted and
  killed by the runtime after ~21 minutes; the census therefore used
  `git ls-tree -r HEAD` for repo-wide counts (tree objects, mechanical) and
  a sparse checkout of the owner paths below for line counts and test runs.
  Test results are labelled with that environment; a full-tree rerun of the
  Python suite is owed (see Residuals).

## Collision census at the pin

- Open PRs at launch: exactly one — **#1684** ("updated v002 of moscow govt
  sap cogops plan", head `b0886fdd`, base `6fa8c1ce`). Its paths
  (COGOPS/Moscow plan) do not overlap any path in this PR. No merge-order
  constraint.
- This PR touches exactly: `fm/lean/lakefile.toml` (repair),
  `omega_engine/alephir/documentation/lfir_stage_ab_inventory.md` (this file; moved from `omega_engine_one_aleph_ir/LFIR_STAGE_AB_INVENTORY.md`),
  `omega_engine/alephir/documentation/lfir_rf_mapping.md` (moved from `omega_engine_one_aleph_ir/LFIR_RF_MAPPING.md`). No root files.

## Repository totals at the pin (recomputed, `git ls-tree -r`)

| Quantity | Count |
|---|---:|
| Tracked files, whole repo | 312,621 |
| Tracked `.lean` files, whole repo | 228,654 |
| `.lean` under `fm/lean/` | 220,330 |
| `.lean` outside `fm/` | 8,324 |
| `fm/lean/Math` files / `.lean` | 190,833 / 190,783 |
| `fm/lean/External` files / `.lean` | 28,084 / 28,059 |
| `fm/lean/Aleph` files / `.lean` | 1,203 / 1,177 |
| `fm/lean/Sciences` files / `.lean` | 168 / 166 |

## Owner inventory

### 1. Rust engine — `src/alephir/` — WORKING

- 10 files, 8,189 lines total; Rust sources 6,440 lines
  (`expr.rs` 1,899, `store.rs` 3,218, `inventory.rs` 958, `outcome.rs` 191,
  `lib.rs` 174) plus bins `aleph_ir`, `aleph_ir_subst_verify`,
  `Cargo.toml`/`Cargo.lock`, `tests/inventory_parity.py`.
- Evidence: `cargo test --offline` in `src/alephir` — **39 passed, 0 failed**
  (this run, at the pin). CLI subcommands and the
  `MathematicalOutcome` type (`Accepted / Obstructed / Refused / Unresolved /
  BudgetExhausted`, `src/outcome.rs`) are the live Rust outcome surface.
- `src/aleph/` and `src/aleph/ir`: **absent** at the pin (0 files in
  `ls-tree`). The `src/aleph/ir → src/alephir` rename is complete; no shim.

### 2. Python engine — `omega_engine_one_aleph_ir/` — PARTIAL

- 113 files, 39,937 lines: `aleph_ir/` package 36 modules / 21,070 lines
  (`verify.py` 2,369, `transport_ir.py` 1,965, `detect.py` 1,799,
  `production.py` 1,774, `inventory.py` 1,575, `corpus_pipeline.py` 1,051,
  `evaluate.py` 870, `index.py` 809, `compression.py` 709, `worker.py` 668,
  `reconstruction.py` 656, plus `ir.py`, `schemas.py`, `obstruction.py`,
  `lift_forget.py`, `generalize.py`, `converge.py`, `conditions.py`,
  `refine.py`, `omega_compress.py`, `corpus.py`, `llr.py`, `one*.py`, …),
  `llr/` (6 modules — the LLR baseline's surviving home; see §4),
  `tests/` (35 test modules), `distinctions/`, `bridge/`, `experiments/`,
  `ballc.py`.
- Evidence: `python3 -m unittest discover -s omega_engine_one_aleph_ir/tests -t .`
  — **Ran 524 tests in 92s: 471 passed, 8 failures, 29 errors, 16 skipped**
  in the sparse-checkout environment at the pin. Failure classes observed
  (sampled, not exhaustively classified):
  - fixtures/records outside the sparse set or absent from the tree
    (e.g. `test_digests_match_raw_files` reads a research-packet file;
    `test_toolchain_mismatch_flagged_not_promoted` reads a
    `*.record.json` fixture that does not exist beside the `.lean` fixtures);
  - LLR harness expectations against the deleted `fm/aleph_llr` home
    (`test_harness_present`: `llr/README.md` absent — the `llr/` directory
    here carries code only);
  - Rust-parity tests requiring the engine binary at its expected path
    (`test_rust_engine_parity`, `test_store_compat_and_recovery`,
    `test_dual_vertical_v1` Rust-bridge cases).
  These are inventory findings, not a full-tree verdict: **status PARTIAL**,
  full-tree rerun owed.

### 3. Lean AlephIR — `fm/lean/AlephIR/` — PARTIAL → repaired in this PR

- 21 files, 2,144 lines; 18 `.lean`: 5 top-level modules (`DemandCheck`,
  `ExportIR`, `KernelCongruence`, `ReconstructIR`, `SubstDemand`),
  `DeclarationTools/` (2 probes + its own lakefile), `Pilot/` (`Bridge`,
  `Checked`), `Fixtures/` (9 altered-declaration fixtures).
- Evidence before repair: `lake build AlephIR` at the pin **FAILED** —
  the `AlephIR` library roots in `fm/lean/lakefile.toml` still listed
  `AlephIR.FiniteLiftObstruction` and `AlephIR.MarkedPartition`, whose files
  no longer exist here: both were absorbed into canonical Aleph as
  `fm/lean/Aleph/0.8.1.0.10.FiniteLiftObstruction.lean` and
  `fm/lean/Aleph/0.8.1.0.9.MarkedPartition.lean` (Phase 1 / B1). The other
  four roots built. `SubstDemand.lean` existed but was registered nowhere.
- **Repair (this PR, the only code change):** lakefile roots now
  `DemandCheck, ExportIR, KernelCongruence, ReconstructIR, SubstDemand` —
  stale roots removed (no shim; the absorbed modules' canonical owner is
  `fm/lean/Aleph`), the orphan module registered.
- Evidence after repair: `lake build AlephIR aleph-demand-check` —
  **Build completed successfully (9 jobs)** on Lean v4.35.0.
  `SubstDemand` compiles clean standalone (`lake env lean`, exit 0).
  Axiom info printed during the build for DemandCheck: two theorems depend
  on `[propext]` only, two on no axioms. No `sorry` introduced; this PR
  changes no Lean source.

### 4. LLR baseline — `fm/aleph_llr` ABSENT; successor located

- `fm/aleph_llr/` and `fm/aleph_ir/`: **absent** at the pin (0 files).
- The LLR functionality survives in two places, and the mapping document
  treats them as the schema baseline: `omega_engine_one_aleph_ir/llr/`
  (canonical_check, compiler_audit, differential_check, import_audit,
  reference_sweep) and `omega_engine_one_aleph_ir/aleph_ir/llr.py`.
  No third LLR home exists at the pin.

### 5. Canonical Aleph — `fm/lean/Aleph/` — inventory only

- 1,203 files / 1,177 `.lean`, including `AlephExternal/` (201 `.lean`,
  all 201 files — the Phase 2 residue population, §Phase 2 below),
  `Sciences/` annex (62 `.lean` per manifest), `Education/`
  (`aleph_dag.json`, `build_aleph_dag.py`, `validate_taxonomy.py`).
  Full Aleph build was **not run** in this stage (sparse checkout);
  no build claim is made for it.

## Enumeration census (Stage B) — drift RESOLVED at this pin

Manifests: `fm/lean/Aleph/_aleph_tree.json` and `_aleph_tree.yaml`, schema
`aleph_address_tree_v1`, both emitted by one run of
`fm/lean/Aleph/build_aleph_tree.py` over one tree state.

Recomputed at `6fa8c1ce` (manifest contents cross-checked against
`git ls-tree`, not inherited):

| Count | JSON | YAML |
|---|---:|---:|
| address_files | 826 | 826 |
| address_nodes | 809 | 809 |
| shared_addresses | 16 | 16 |
| non_address_lean_modules | 351 | 351 |
| total_files | 1,203 | 1,203 |
| sciences_annex_lean_files | 62 | 62 |
| sciences_external_lean_files | 102 | 102 |
| file_inventory entries | 1,203 | 1,203 |

`git ls-tree` count for `fm/lean/Aleph/` = **1,203**, matching both
manifests exactly. The Dec 25 drift figures (797 JSON vs 896 YAML) are
**superseded**: at this pin the two editions agree with each other and
with the tree. Authoritative source: neither file by itself — the
generator `build_aleph_tree.py` is authoritative; both manifests are its
outputs and must be regenerated together. Regeneration was not run here
(sparse checkout would corrupt the census); the parity above is a
read-back check, labelled as such.

## Phase 2 residue — re-verified at this pin (was: supplied, pin `ba857ce6`)

Ledger: `~/workspace/aleph_external_absorption/phase2_residue_ledger.md`
(workspace record, not a repo file). Recomputed at `6fa8c1ce`:

- Chain population: files under `fm/lean/Aleph/AlephExternal/` matching
  `0.4.4.0.*` / `0.4.5.0.*` = **82** — matches the ledger.
- Files in the chain whose text uses `Finset` = **50** — matches.
- Keystone `0.4.4.0.48.Finite.lean` imports exactly
  `Mathlib.Data.Finset.Card`, `Mathlib.Data.Finset.Image`, `Mathlib.Tactic`
  (plus one Aleph import) — matches.
- Distinct `Finset.<name>` surface by this run's grep
  (`Finset\.[A-Za-z_][A-Za-z0-9_.]*`, unique) = **96**, vs the ledger's
  ~85 — a counting-method difference (dotted continuations), reported
  as-is; the ledger's claim "on the order of 85 operation names" stands
  as supplied, this run's 96 as recomputed-by-grep. Neither is an
  elaborated census.
- AlephExternal population has moved since the ledger pin: **201** `.lean`
  at `6fa8c1ce` vs 212 at `ba857ce6` (Phase 0/1 deletions and moves).
- Disposition unchanged: Phase 2 remains **fenced/refuted** — `Finset`
  absent from Lean core v4.35.0, the residue is a core-only FSet port
  commission, and it is a fence for LFIR, not a prerequisite.

## Coverage denominators for Stages C–N (definitions only)

No corpus run and no Mathlib checkout were performed in this stage.
Every later stage reports against these denominators, defined at a pin P:

- `files(X, P)` = tracked `.lean` files under root X in `git ls-tree -r P`.
- `decls(X, P)` = declarations extracted by the elaborated-environment
  extractor over `files(X, P)`; files that fail elaboration stay in the
  denominator and count as F02/F03, never excluded.
- Corpora: **Omega Codex Lean** = `files(repo, P)` = 228,654 at this pin,
  reported in strata (`fm/lean/Math` 190,783; `fm/lean/External` 28,059;
  `fm/lean/Aleph` 1,177; `fm/lean/Sciences` 166; `fm/lean/AlephIR` 18;
  remainder of `fm/lean` and of the repo itemised at Stage C);
  **Lean standard library** = `.lean` files of the pinned toolchain's
  library at P's toolchain (v4.35.0), counted from the toolchain tree at
  Stage C; **Mathlib** = `.lean` files at the Mathlib revision pinned at
  Stage H, counted the same way. No denominator may be reduced by
  excluding unsupported declarations.

## Tests run / not run

Run at the pin (sparse-checkout environment as fenced above):
`cargo test --offline` in `src/alephir` (39/39);
`python3 -m unittest discover -s omega_engine_one_aleph_ir/tests -t .`
(524 ran, 471 passed / 8F / 29E / 16 skipped);
`lake build AlephIR` before repair (failed, stale roots) and
`lake build AlephIR aleph-demand-check` after repair (success, 9 jobs);
`lake env lean AlephIR/SubstDemand.lean` (exit 0).

Not run: full `fm/lean` lake build; `build_aleph_dag.py --check`;
`check_import_boundary.py`; inventory parity script end-to-end;
DeclarationTools probes' own lake build. Each is named as owed in the
mapping document's residuals, not silently skipped.
