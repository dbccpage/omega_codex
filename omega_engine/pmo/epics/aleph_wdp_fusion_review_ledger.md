# Aleph & WDP 9-Directory Review Ledger

**AuthorityEffect:** None  
**Machine-readable full ledger (772 files):** [`aleph_wdp_fusion_review_ledger.tsv`](aleph_wdp_fusion_review_ledger.tsv)  
**Companion epic:** [000_epic_aleph_wdp_fusion.md](000_epic_aleph_wdp_fusion.md)

This ledger records an exhaustive file-by-file inventory across all 9 directories requested for the WDP → Aleph/AlephIR consolidation pass. Zero files were deleted; retirement candidates and Mathlib/Classical fences are explicitly marked.

## 1. Coverage & Disposition Summary (772 / 772 Files)

| Directory | Files | `CANONICAL_OWNER` | `DUPLICATE_CANDIDATE` | `MATHLIB_FENCED` | `HISTORICAL_FROZEN` | `GAP_TO_CLOSE` | `SUPPORTING_ASSET` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `atlas/ANA-000-ALEPH/levels` | 209 | 0 | 12 | 0 | 0 | 0 | 197 |
| `atlas/ANA-000-ALEPH/images` | 88 | 0 | 0 | 0 | 0 | 0 | 88 |
| `atlas/ANA-000-ALEPH/docs` | 151 | 0 | 2 | 0 | 0 | 0 | 149 |
| `atlas/ANA-000-ALEPH/archive_historical` | 4 | 0 | 0 | 0 | 4 | 0 | 0 |
| `atlas/ANA-000-ALEPH/code` | 92 | 14 | 0 | 0 | 0 | 0 | 78 |
| `atlas/ANA-004-WDP/docs` | 86 | 1 | 0 | 0 | 0 | 0 | 85 |
| `atlas/ANA-004-WDP/lean4/WitnessedDifference` | 12 | 0 | 1 | 11 | 0 | 0 | 0 |
| `atlas/ANA-000-ALEPH/lean4/AlephCore` | 37 | 29 | 5 | 0 | 0 | 3 | 0 |
| `atlas/documentation` | 93 | 4 | 2 | 0 | 4 | 0 | 83 |
| **Total** | **772** | **48** | **22** | **11** | **8** | **3** | **680** |

*Note:* `atlas/ANA-000-ALEPH/lean4/AlephCore` had 36 pre-existing files plus `AlephCheckMain.lean` added for the Lean↔Rust differential binary (`37` total).

Term counts observed across the 9 directories (file-level match counts):

- `One`: 131 | `WDP`: 109 | `PrimDiff` (`primitive difference`): 60 | `Terms` (`Terms`/`holds_on`/`supplies_terms`): 59
- `AlephIR`: 51 | `GenOngoing` (`genesis ongoing`): 40 | `U0`: 16 | `U1`: 11 | `Alpha` (`alpha_engine`/`alpha_kernel`): 6 | `WIR`: 5

## 2. Key Findings by Directory

### 2.1 `atlas/ANA-004-WDP/lean4/WitnessedDifference` (12 files) — Mathlib Fence Confirmed

Direct inspection and import scanning confirm that **all 12 files are transitively Mathlib-dependent** and must remain fenced outside the zero-Mathlib `fm/lean/Aleph` core:

- **11 files directly `import Mathlib`** (or `Mathlib.*`): `AmplitudeBridge.lean`, `ClassicalCorner.lean`, `ClassicalPackage.lean`, `Composition.lean`, `DyadicCompactOpen.lean`, `EmpiricalModel.lean` (also uses `Classical.choice`), `InstrumentAdapter.lean`, `PresentationCompletion.lean`, `PresentationDuality.lean`, `ProtectedCharacterQuotient.lean`, `ToleranceAdapter.lean` (also uses `Classical.choice`).
- **1 file transitively imports Mathlib:** `PacketAdapter.lean` imports `WitnessedDifference.EmpiricalModel` alongside `Aleph.«1.1.0.0.117.Measurement»` (its header explicitly notes rational/empty-set notation collision between Mathlib and core modules).
- **Zero proof `sorry`/`admit`/`axiom` declarations:** A targeted declaration-line check (`^\s*axiom |^\s*sorry\b|^\s*admit\b`) returned 0 hits across both `AlephCore/` and `atlas/ANA-004-WDP/lean4/WitnessedDifference/`. (Earlier raw-text flags on `ClassicalCorner.lean`, `AlephCheckMain.lean`, and others came from prose/comments or the string literal `"admit"` in JSON parsing.)

### 2.2 `atlas/ANA-000-ALEPH/lean4/AlephCore` (37 files)

- **Repaired build defect:** `030_HostCommitmentsAndBoundary.lean` line 495 (`congrArg Fin.val h` → `Fin.mk.inj h`) now compiles cleanly via `lake build AlephCore.«030_HostCommitmentsAndBoundary»`.
- **Remaining recorded gaps (`GAP_TO_CLOSE`):**
  - `4.0.ConstructiveSynthesis.lean` line 1952: `Unknown identifier Idx3` — `Idx3` is defined at line 612 inside `namespace MinusOne` (closed line 702), while `namespace LiftForgetAndCohomology` (line 1641) opens `MinusOne`; verify namespace shadowing/disambiguation before editing.
  - `5.4.SnSyntaxDescent.lean`: conservatively retained (12 unmapped declarations noted in prior audit).
- **Stem overlaps (`DUPLICATE_CANDIDATE`, verify parity before retiring):** `1.0.Core.lean`, `2.2.Transport.lean`, `3.3.IrLedgerCore.lean` (26-byte forwarding import to `Aleph.IrLedgerCore`), `3.4.IrLedgerCounterexamples.lean` (37-byte forwarding import to `Aleph.IrLedgerCounterexamples`), `9.0.PhysicsAscent.lean` (27-byte forwarding import to `Aleph.PhysicsAscent`).
- **New Lean executable added:** `AlephCheckMain.lean` builds cleanly to `.lake/build/bin/aleph-lean-check.exe` using `AlephCore.«1.0.Core»` and `Lean.Data.Json`.

### 2.3 Exact SHA-256 Duplicate Groups Across the 9 Directories (6 groups)

1. Six identical empty/stub `__init__.py` files under `atlas/ANA-000-ALEPH/levels/mssn/{ansi_sql,computation,cosmology_astrophysics,llms,mathematics,physics}/code/__init__.py`.
2. `atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/README.md` == `atlas/ANA-000-ALEPH/levels/mssn/physics/databases/README.md`.
3. `atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/hypothesis_ledger.md` == `atlas/ANA-000-ALEPH/levels/mssn/physics/hypothesis_ledger.md`.
4. `atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/lean4/CosmologyAstrophysicsCore.lean` == `.../CosmologyCore.lean`.
5. `atlas/ANA-000-ALEPH/docs/followup_import_audit.txt` == `atlas/ANA-000-ALEPH/docs/import_audit.txt`.
6. `atlas/documentation/long_horizon_v4_pilot/m2a_m3/canonical_hashes_out_a.json` == `.../canonical_hashes_out_b.json` (expected paired-run hash receipt — keep both).

### 2.4 `atlas/ANA-000-ALEPH/images` (88 files)

- **66 of 88 SVGs** under `images/{gen,mssn,sn}/` (22 each) had no matching filename reference in `.md`/`.tex`/`.json`/`.yaml`/`.py`/`.html`/`.toml` files scanned across `ANA-000-ALEPH`, `ANA-004-WDP`, and `atlas/documentation`. Keep them in place pending a reader-tab or external-link check before any archival decision.

### 2.5 `atlas/ANA-004-WDP/docs` (86 files)

- `WDP_DERIVATION_DAG.md` reports 68 core WDP/WD2 nodes (50 `PROVED_LEAN`, 18 `DEFINITION`, 0 `PROVED_PROSE`, 0 `OPEN`) and 151 nodes with upstream prerequisites (114 `PROVED_LEAN`, 33 `DEFINITION`, 2 `ADMITTED_PRIMITIVE`, 2 `SOURCE_RECORD`). This is the prose DAG summary; it links to `dag/derivation_dag.json` and does not itself re-run Lean builds.

### 2.6 `atlas/ANA-000-ALEPH/code` (92 files) & `archive_historical` (4 files)

- `aleph_finite_models.py` supplies the finite controls (`near`/`separated`, `memory_report`, `HistoryEvent`, EK `table_count`) mirrored in `src/aleph/src/finite_models.rs`.
- `archive_historical` (4 files) remains frozen and read-only (`HISTORICAL_FROZEN`).

### 2.7 `atlas/documentation` (93 files)

- Active canonical records: `anomalon_cosmos/canonical_aleph_alignment.md`, `math_aleph_merge/CENSUS_AND_RECEIPT.md`, `math_aleph_merge/DELETION_LEDGER.md`, and this ledger.
- Note that `canonical_aleph_alignment.md` records `ANA-000`–`ANA-003` alignment and CODA boundaries explicitly: no second cosmos beside `fm/lean/Aleph`, and `O` is symmetric while arbitrary WIR is not.

## 3. Claim Hygiene Summary

1. **What this ledger supports:** Exact enumeration, byte hashes, import scanning, and disposition tagging for all 772 files on disk across the 9 requested directories, plus confirmation that all 12 `ANA-004-WDP/lean4/WitnessedDifference` modules directly or transitively depend on Mathlib.
2. **What it does not support:** It does not prove semantic equivalence across prose docs, nor does it delete/merge duplicate files or discharge remaining `fm/lean/Math/WitnessedDifference` declaration-level duplicates (289 files outside the 9-dir scope).
3. **Narrowest defensible claim:** All 772 files in the 9 requested directories are accounted for in `aleph_wdp_fusion_review_ledger.tsv` with machine-checked hashes, import tags, and fence classifications.
4. **Next test needed:** Run `fm/lean/AlephIR/ExportIR.lean` declaration-level deduplication across `fm/lean/Math/WitnessedDifference/`, `fm/lean/Math/Imported/`, and `fm/lean/Aleph/` before executing Tranche 2/2+ lakefile moves.

