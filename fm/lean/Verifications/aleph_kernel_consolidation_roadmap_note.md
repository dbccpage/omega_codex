# Reviewer Note: Roadmap for Sorting `fm/lean/Aleph/` Toward a Path-Enumerated Kernel

AuthorityEffect: None.
ExecutionAuthority: NONE

- **Base commit (`origin/main`):** `2ff5f71567429b04af9d45fb427965242d2bb6e2`
- **Branch:** `antigravity/aleph-tree-dedup-and-alephir-audit`
- **Pull request:** `#1823`
- **Companion audit files in this PR:**
  - `fm/lean/Verifications/aleph_tree_dedup_and_alephir_audit.md`
  - `fm/lean/Verifications/aleph_tree_dedup_report.json`

## 1. Root Diagnosis: Why `fm/lean/Aleph/` Is Sprawl-Heavy

Post-dedup inventory (`fm/lean/Aleph/_aleph_tree.json`, `3,403` files total) contains:

- `826` numeric path-enumerated `.lean` files
- `2,563` unenumerated `.lean` files
- `14` non-`.lean` files (manifests, scripts, audit docs, and Python check helpers)

Direct inspection on disk points to two structural causes:

1. **Unpinned Mathlib imports mixed into an Init-only Lean package:** `fm/lean/lake-manifest.json` has `"packages": []` (as documented in `fm/lean/Aleph/AlephExternalCensus/CENSUS.md`). Modules in `Sciences/`, `Sciences2/`, `SciencesTFQMPaper/`, and `AlephExternal/` import Mathlib directly and therefore cannot elaborate inside `fm/lean/` as-is. By contrast, `Core/`, `WitnessedDifference/`, and `49` of `50` files in `Discovery/` have zero direct Mathlib imports.
2. **Three competing "Sciences" directories plus unenumerated parallel spines:** `SciencesTFQMPaper/` alone holds `1,789` flat `.lean` files (`70%` of all unenumerated `.lean` files) with `0` `lakefile.toml` lines and substantial overlap with the rest of the tree:
   - `<root> <-> SciencesTFQMPaper`: `163` same-stem pairs, `21` normalized-exact groups
   - `Sciences <-> SciencesTFQMPaper`: `98` normalized-exact groups, `29` same-stem pairs
   - `AlephExternal <-> SciencesTFQMPaper`: `79` same-stem pairs, `10` normalized-exact groups
   - `Sciences2 <-> SciencesTFQMPaper`: `22` dependency-blocked byte-identical groups, `12` three-way (`Sciences <-> Sciences2 <-> SciencesTFQMPaper`) normalized-exact groups, `8` same-stem pairs
   - `SciencesTFQMPaper <-> WitnessedDifference`: `18` same-stem pairs
   - `Discovery <-> SciencesTFQMPaper`: `1` dependency-blocked byte-identical `Core.lean` group, `8` same-stem pairs

## 2. Audited Directory-by-Directory Snapshot (Post-Dedup State)

Measured directly on the `antigravity/aleph-tree-dedup-and-alephir-audit` working tree after removing the `83` safe duplicates from PR `#1823`:

| Directory | `.lean` Files | Total Bytes | Direct Mathlib Imports | Header Core-Only (Zero-Import) | Raw `sorry`/`admit` File Hits | `lakefile.toml` Refs (Exact / Substring) | Layout / Key Lake Targets |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `Sciences/` | 164 | 2,498,423 | 66 | 62 (60) | 12 | 11 / 13 | `<flat>`: 157, `JordanQubit`: 7; `Aleph.lean` imports `Aleph.Sciences`; targets include `SpineNumberedReplays`, `SpineReferenceModules`, `SpineReferences` |
| `Sciences2/` | 97 | 983,041 | 15 | 0 (0) | 2 | 0 / 0 | `<flat>`: 90, `JordanQubit`: 7 (+ `README.md`); already dropped 69 unreferenced duplicates in this PR |
| `SciencesTFQMPaper/` | 1,789 | 15,717,451 | 269 | 314 (278) | 354 | 0 / 0 | Flat `1,789` files (+ `lake-manifest.json`, `lean-toolchain`) |
| `AlephExternal/` | 99 | 955,488 | 14 | 0 (0) | 4 | 0 / 0 | Flat `99` files; top-level numbered gaps (`0.4.4.0.*`, `0.4.5.0.*`) |
| `AlephExternalCensus/` | 0 | 33,372 | 0 | 0 (0) | 0 | 0 / 0 | Audit files only (`CENSUS.md`, `census.py`) |
| `Core/` | 40 | 1,135,126 | 0 | 17 (0) | 13 | 41 / 60 | Parallel numbered spine (`0.1.*`–`8.1.*`); `AlephCore` lib + `aleph-lean-check` exe |
| `Discovery/` | 50 | 501,399 | 1 | 22 (20) | 0 | 2 / 8 | `ProjectionObstruction`: 42, `<flat>`: 8; `AnomalonCosmosMathWDCore`, `LpCochains`, `ProjectionObstructionInit`, `AlephProjectionBridge`, `AlephDualWitnessSources`, `DiscoveryCoordinateWiseAdditivity` |
| `WitnessedDifference/` | 297 | 5,962,004 | 0 | 84 (75) | 1 | 0 / 66 | Flat `297` files; targets include `AlephSrcMathWitnessedDifference`, `AnomalonCosmosMathWDWitnessedDifference`, `CheckpointMathWitnessedDifference`, `SpineWitnessedDifferenceReplays`, `WdpExecutableReasoning` |
| `<root>` unenumerated | 27 | — | — | — | — | — | Utility/aggregator and unnumbered modules (`AlephPhysics.lean`, `AxiomAudit.lean`, `Core.lean`, `Sciences.lean`, `Counterexamples.lean`, `ContextualCongruence.lean`, `Contraction.lean`, `ExtremalQuotient.lean`, `HadamardGate.lean`, `HamiltonJacobi.lean`, `Spectrum.lean`, `Transport.lean`, etc.) |

> **Important metric qualification:** The `Raw sorry/admit File Hits` column counts files matching the raw text regex `\b(sorry|admit)\b`. That regex matches comments, prose, docstrings, and constructor or identifier words (for example, `AlephExternalCensus/CENSUS.md` explicitly records that `AlephExternal`'s `sorry`/`admit` tokens were doc-comment and word/constructor uses, not tactic holes). These numbers are **not** kernel-elaborated `sorryAx` proof counts. Also, "Exact" `lakefile.toml` refs count lines matching `Aleph.<Dir>` or `Aleph/<Dir>/`, while "Substring" refs include `srcDir`, library names, and module references without the `Aleph.` prefix. Note that `fm/lean/Aleph/Sciences2/` and `fm/lean/Aleph/SciencesTFQMPaper/` have zero `lakefile.toml` matches of either kind.

## 3. Recommended Target Architecture

To keep the mathematical foundation clean and buildable, separate the Init-only Kernel from Mathlib-dependent physics/bridge code and unbuilt paper dumps:

1. **Inside `fm/lean/Aleph/` — Pure Init-Only, Flat Path-Enumerated Aleph Kernel**
   - Zero Mathlib imports anywhere under `fm/lean/Aleph/`, enforced by an automated import-boundary check.
   - Every mathematical proof file uses a canonical numeric path (`a.b.c.d.e.Name.lean`), carries no `Paper` prefix in filenames or namespaces, contains zero `sorryAx`, and uses standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) verified via `#print axioms`.
   - Holds: the consolidated numbered root (`0.*`–`1.*`), absorbed Init-only `Discovery/` modules (`49`/`50` currently have zero direct Mathlib imports), consolidated and enumerated `WitnessedDifference/` modules (`297` files, `0` direct Mathlib imports), and any unique verified Init-only theorems rescued from `Core/`, `Sciences/`, and `AlephExternal/` (porting finite Mathlib leaves to `Init` where appropriate, matching the pattern already used in `AlephExternalCensus/CENSUS.md` Promotion Batch 1).
   - Non-theorem tooling (`_aleph_tree.json`, `build_aleph_tree.py`, `check_import_boundary.py`, `AxiomAudit.lean`) stays minimal and explicitly excluded from numeric theorem enumeration (or moves to `fm/lean/Verifications/` / `fm/lean/Tools/`).

2. **Outside `fm/lean/Aleph/` — Two Clean External Homes**
   - **`fm/lean/Sciences/` (single consolidated Mathlib-backed sibling package):** One package with its own `lakefile.toml` and pinned Mathlib dependency that absorbs genuinely Mathlib/continuum-dependent modules from `Sciences/`, `Sciences2/`, `SciencesTFQMPaper/`, and `AlephExternal/`. It imports the Init-only `Aleph` Kernel rather than sitting inside it.
   - **`fm/lean/Archive/` (or `atlas/` historical snapshot archive, excluded from active Lake targets):** Quarantine home for superseded or unbuilt paper dumps (especially the non-canonical remainder of `SciencesTFQMPaper/`), preserving git history without deleting unreviewed proofs before declaration-level reconciliation.

## 4. Proposed Disposition per Directory

- **`Sciences2/` — RETIRE:** `0` `lakefile.toml` refs. Rewire or fold its remaining `22` dependency-blocked pairs and any unique non-duplicate files into the unified external `fm/lean/Sciences/`, then delete `Sciences2/`.
- **`SciencesTFQMPaper/` — QUARANTINE & PRUNE OUTSIDE `Aleph/`:** `0` `lakefile.toml` refs. Move out of `fm/lean/Aleph/` immediately (removing `1,789` unenumerated `.lean` files / `15.7 MB` from the Kernel tree). Strip verified overlaps with `<root>`, `Sciences`, `WitnessedDifference`, and `AlephExternal`, then promote only unique verified results into `fm/lean/Sciences/` (Mathlib) or the numbered Kernel (Init-only).
- **`Sciences/` — SPLIT & MOVE OUTSIDE `Aleph/`:** Evaluate its `62` header-core-only modules (`60` zero-import) for numbered Kernel promotion; move its `66+` Mathlib-bound modules to the sibling `fm/lean/Sciences/` package and update the `11` exact `lakefile.toml` entries plus `Aleph.lean` (`import Aleph.Sciences`).
- **`AlephExternalCensus/` — MOVE TO `fm/lean/Verifications/` (OR RETIRE):** `0` `.lean` files. Audit scripts and reports do not belong inside the Lean source tree.
- **`AlephExternal/` — PORT FINITE LEAVES OR MOVE OUTSIDE `Aleph/`:** Deduplicate against `SciencesTFQMPaper/` (`79` same-stem, `10` normalized-exact). For numbered address gaps (`0.4.4.0.*`, `0.4.5.0.*`) whose only blocker is finite Mathlib leaves (`Fintype`, `Finset`, `ZMod`, `Cardinal`), port those finite leaves to `Init` and promote back to their canonical Kernel addresses; move genuinely continuum/analysis-dependent files to `fm/lean/Sciences/` (or a sibling `fm/lean/AlephExternal/` package).
- **`Core/` — RECONCILE AGAINST ROOT `0.*`–`1.*` & RETIRE:** Audit all `40` files (`41` exact `Aleph.Core` lines across `AlephCore` and `aleph-lean-check`) declaration-by-declaration against root `0.0.*`–`1.*`. Absorb unique verified theorems into the root Kernel, repoint `AlephCore` and `aleph-lean-check` to canonical root modules, and retire `Core/`.
- **`Discovery/` — ABSORB & ENUMERATE INTO KERNEL:** `49`/`50` files have zero direct Mathlib imports and `0` raw `sorry`/`admit` text hits. Split out the single Mathlib-importing file, resolve the `ProjectionObstruction/.../Core.lean` duplicate against `SciencesTFQMPaper/Core.lean`, assign canonical numeric addresses (for example under the projection-obstruction rung), update its Lake references, and verify with `lake build` and `#print axioms`.
- **`WitnessedDifference/` — CONSOLIDATE & ENUMERATE INTO KERNEL:** `297` files, `0` direct Mathlib imports, `66` `lakefile.toml` substring lines across five dedicated library targets. Run AlephIR declaration-level inspection (`ExportIR.lean` + `aleph-ir`) over compiled `.olean` artifacts to surface internal repetition, assign canonical numeric addresses in small slices, update the five Lake library targets, and retire the subdirectory.
- **`<root>` unenumerated (`27` `.lean` files) — CLASSIFY & ENUMERATE OR REHOME:** Assign canonical numeric addresses to standalone mathematical modules (`ContextualCongruence.lean`, `Contraction.lean`, `ExtremalQuotient.lean`, `HadamardGate.lean`, `HamiltonJacobi.lean`, `Spectrum.lean`, `Transport.lean`, etc.), fold any duplicates, and keep pure audit/aggregator helpers outside numeric theorem enumeration (with `Aleph.lean` as the package entrypoint).

## 5. Recommended Phased Execution Order

1. **Phase 0 — Land or reconcile open PRs first:** Complete review/merge sequencing for PR `#1821` (Phase II first 100 files), PR `#1822` (early `0.0.*` alignment with Yoneda, Lawvere, Galois, and discrete descent), and PR `#1823` (83 duplicates removed + JSON-only `_aleph_tree.json`) before moving directories, to minimize merge churn.
2. **Phase 1 — Zero-Lake-risk cleanout:** Move `AlephExternalCensus/` to `fm/lean/Verifications/`, retire `Sciences2/` (`0` `lakefile.toml` refs), and move `SciencesTFQMPaper/` out of `fm/lean/Aleph/` (`0` `lakefile.toml` refs). This reduces unenumerated `.lean` files inside `fm/lean/Aleph/` by `1,886` with no `lakefile.toml` target edits required.
3. **Phase 2 — Mathlib firewall:** Create the sibling `fm/lean/Sciences/` package (with its own `lakefile.toml` and pinned Mathlib), split `Sciences/` (Init-only promoted to Kernel; Mathlib moved out) and `AlephExternal/` (finite leaves ported to `Init` or moved out), and enable an automated zero-Mathlib import gate for `fm/lean/Aleph/`.
4. **Phase 3 — Kernel unification in verified slices:**
   - Reconcile and retire `Core/` (`40` files) against root `0.*`–`1.*`.
   - Absorb and enumerate `Discovery/` (`50` files) into canonical numeric addresses.
   - Continue root numbered refactoring (Phase III+: files `101+`) alongside `WitnessedDifference/` (`297` files) and the `27` unenumerated `<root>` modules, aligning constructions with standard mathematics where exact correspondences hold.
5. **Phase 4 — AlephIR-assisted compression:** Build `src/alephir` with `--release`, run `ExportIR.lean` and `aleph-ir ingest`/`detect` on compiled `.olean` artifacts of the unified Init-only Kernel to surface expression-level duplicates and compress redundant proofs.

### Decisions Requested from Reviewer

1. **Quarantine path for `SciencesTFQMPaper/`:** Prefer `fm/lean/Archive/SciencesTFQMPaper/` or a historical location under `atlas/`?
2. **Unified Mathlib sibling package:** Approve creating one sibling `fm/lean/Sciences/` package (with its own `lakefile.toml` and pinned Mathlib) to absorb the Mathlib-dependent subsets of `Sciences/`, `Sciences2/`, `SciencesTFQMPaper/`, and `AlephExternal/`?
3. **Kernel absorption targets:** Confirm retiring `Core/` after declaration-level reconciliation into root `0.*`–`1.*` and enumerating `Discovery/` plus `WitnessedDifference/` directly into the flat numbered Kernel?
4. **Immediate next PR:** Confirm whether Phase 1 (`AlephExternalCensus/` + `Sciences2/` + `SciencesTFQMPaper/`) should be the immediate follow-up PR after PRs `#1821`–`#1823` are reconciled.

## 6. Claim-Disciplined Summary

1. **What this supports:** File counts, byte totals, direct Mathlib import counts, header-core-only counts, raw `sorry`/`admit` text-hit counts, `lakefile.toml` reference counts, and cross-directory overlap counts measured directly on `antigravity/aleph-tree-dedup-and-alephir-audit` (base `2ff5f71567429b04af9d45fb427965242d2bb6e2`) together with the recorded census in `fm/lean/Aleph/AlephExternalCensus/CENSUS.md`.
2. **What this does not support:** Does not verify Lean elaboration status of `Sciences2/`, `SciencesTFQMPaper/`, or `AlephExternal/`; does not establish kernel `sorryAx` proof counts from raw text regex hits; and does not execute any of the proposed directory moves, deletions, or Lake target migrations.
3. **Narrowest defensible claim:** Measured import headers, `lakefile.toml` references, and duplicate-overlap reports indicate that `fm/lean/Aleph/` can be partitioned into a zero-Mathlib flat path-enumerated Kernel and external Mathlib/archive packages, beginning with zero-Lake-ref cleanout of `AlephExternalCensus/`, `Sciences2/`, and `SciencesTFQMPaper/`.
4. **Next test needed:** After reviewer sign-off on destination paths, execute Phase 1 in a dedicated PR, regenerate `_aleph_tree.json` via `build_aleph_tree.py`, re-run `LeanInventory.scan()`, and verify canonical Kernel modules with targeted `lake build` commands.
