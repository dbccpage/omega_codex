# Aleph Tree Deduplication & AlephIR Capability Audit

AuthorityEffect: None.

- **Base commit (`origin/main`):** `2ff5f71567429b04af9d45fb427965242d2bb6e2`
- **Branch:** `antigravity/aleph-tree-dedup-and-alephir-audit`
- **Canonical manifest:** `fm/lean/Aleph/_aleph_tree.json` (schema `aleph_address_tree_v2`; `_aleph_tree.yaml` retired)
- **Full machine-readable report:** `fm/lean/Verifications/aleph_tree_dedup_report.json`

## 1. Deduplication & `_aleph_tree.json` Verification Summary

Harvested via AlephIR's `omega_engine/alephir/aleph_ir/infrastructure/inventory_lean.py:LeanInventory.scan` (`3,472` `.lean` files, `8,211` dependency edge visits, `import-parser/v3`, `dep-fp/v1`).

| Metric | Count | Bytes |
| --- | ---: | ---: |
| Pre-deletion files on disk under `fm/lean/Aleph/` (excl. `__pycache__`) | 3,487 (`3,472` `.lean`) | — |
| Byte-identical `.lean` duplicate groups found | 106 | 1,893,104 extra bytes |
| Verified safe duplicates deleted (`git rm`) | **83** | **1,052,951 saved** |
| Dependency-blocked byte-identical duplicate groups retained | **23** | 840,153 remaining |
| Post-deletion files on disk = `_aleph_tree.json` entries | **3,403** (`826` enumerated, `2,563` unenumerated `.lean`, `14` non-`.lean`) | — |
| Previously missing from old `_aleph_tree.json` | 2,197 | — |
| Stale entries in old `_aleph_tree.json` (not on disk) | 240 | — |

Deleted by rule:

- `neither_referenced_keep_tfqm_drop_sciences2`: 59 files (665,439 B)
- `tfqm_referenced_over_unreferenced_sciences2`: 10 files (265,284 B)
- `root_canonical_over_unreferenced_tfqm`: 10 files (91,601 B)
- `discovery_canonical_over_unreferenced_tfqm`: 4 files (30,627 B)

Post-deletion `LeanInventory.scan()` check: `resolved_import_edges` `1,386 → 1,386`, `missing_import_edges` `161 → 161`, `ambiguous_import_edges` `0 → 0`, `external_import_edges` `6,664 → 6,254` (0 newly broken imports).

Verification of `_aleph_tree.json`: `_aleph_tree.yaml` absent, 100% path equality (`3,403` entries), 0 byte-size/SHA-256 mismatches (self-manifest has `byte_size: null, sha256: null, self_manifest: true`), idempotent re-generation verified.

## 2. Remaining Deduplication Targets (Report Only — Not Deleted)

- **Dependency-blocked byte-identical groups:** 23 groups (840,153 B) — 22 `Sciences2 ↔ SciencesTFQMPaper` where both copies have local importers, plus 1 `Discovery/ProjectionObstruction/ProjectionFactor/Fibers/Core.lean ↔ SciencesTFQMPaper/Core.lean` (14 files import `Core`).
- **Comment/whitespace-normalized exact groups (distinct raw SHA-256):** 151 groups (`Sciences ↔ SciencesTFQMPaper`: 98, `<root> ↔ SciencesTFQMPaper`: 21, `Sciences ↔ Sciences2 ↔ SciencesTFQMPaper`: 12, `AlephExternal ↔ SciencesTFQMPaper`: 10, `Sciences ↔ Sciences2`: 9, `<root> ↔ WitnessedDifference`: 1).
- **Same-stem near-duplicates (token Jaccard ≥ 0.40):** 329 pairs (`<root> ↔ SciencesTFQMPaper`: 163, `AlephExternal ↔ SciencesTFQMPaper`: 79, `Sciences ↔ SciencesTFQMPaper`: 29, `Sciences ↔ Sciences2`: 18, `SciencesTFQMPaper ↔ WitnessedDifference`: 18, `Discovery ↔ SciencesTFQMPaper`: 8, `Sciences2 ↔ SciencesTFQMPaper`: 8, `<root> ↔ WitnessedDifference`: 3, `<root> ↔ <root>`: 1, `<root> ↔ Discovery`: 1, `AlephExternal ↔ AlephExternal`: 1).
- **Cross-directory high name similarity (`>= 0.88`, token Jaccard `>= 0.50`):** 2 pairs (`0.4.4.0.2.AuthIncompleteness.lean` and `0.9.1.0.1.AuthIncompleteness.lean` vs `SciencesTFQMPaper/AuthIncompletenessCore.lean`).

Full lists appear in `fm/lean/Verifications/aleph_tree_dedup_report.json`.

## 3. Missing, Stale, and Unenumerated File Summaries

- **Previously missing from old `_aleph_tree.json` (2,197):** `SciencesTFQMPaper` (1,805), `Sciences2` (167), `Sciences` (164), `Discovery` (48), `WitnessedDifference` (9), `<root>` (4).
- **Stale in old `_aleph_tree.json` (240):** `AlephExternal` (102), `Sciences` (70), `Discovery` (51), `WitnessedDifference` (9), `<root>` (4), `Education` (4).
- **Currently unenumerated `.lean` files (2,563):** `SciencesTFQMPaper` (1,789), `WitnessedDifference` (297), `Sciences` (164), `AlephExternal` (99), `Sciences2` (97), `Discovery` (50), `Core` (40), `<root>` (27).

Full path lists appear in `fm/lean/Verifications/aleph_tree_dedup_report.json`.

## 4. AlephIR Capability Assessment (Source-Inspected; No README Reliance)

### Direct Answers

1. **Construct or harvest a Lean syntax AST?** **Partial (headers only, not full syntax AST).** `omega_engine/alephir/aleph_ir/domain/module_identity.py` (ported in `src/alephir/src/domain/inventory.rs:module_components, display_module, components_from_relpath, canon_module`) parses import headers (`import-parser/v3`). There is no full Lean surface-syntax AST harvester (`Lean.Parser` / `Syntax` tree exporter); elaborated trees are harvested instead.
2. **Extract elaborated `Lean.Expr` and `Lean.Environment` data?** **Yes (implemented).** `fm/lean/AlephIR/ExportIR.lean` (`ExportIR.tree`, `binders`, `deps`, `record`, `scan`, `envQuery`) extracts `ConstantInfo` records from `.olean` files (including `.server`/`.private` parts via `readModuleDataParts`) or live imported environments (`--env-query --module ... --decl ...`) into JSONL with numbered universe parameters and erased binder names.
3. **Inspect `.olean` artifacts and declaration dependencies?** **Yes (implemented).** `ExportIR.lean:scan` + `depsJson`, `omega_engine/alephir/aleph_ir/infrastructure/corpus_oleans.py:classify_olean_artifacts, partition_live_and_orphan_oleans` (separates `orphan`, `source_matched`, `build_verified`), `fm/lean/AlephIR/DeclarationTools/GraphAuditProbe.lean:writeAudit` (uses `LeanGraph` for `signature`/`proof`/`value` edges and redundant imports), and `omega_engine/alephir/aleph_ir/infrastructure/declaration_audit.py:audit`. Note: `ExportIR.lean:artifactDigestFields` computes **FNV-1a 64**, not SHA-256; SHA-256 is computed on the Python/Rust side.
4. **Normalize expressions and identify equivalent or structurally similar declarations?** **Yes for structural hashing & syntactic leads; bounded for proof-level equivalence.**
   - Normalization & hash-consing: `omega_engine/alephir/aleph_ir/domain/ir.py` (`exact_key`, `type_key`, `skeleton`, `skeleton_key`, `Interner`, `node_content_key`) and Rust `src/alephir/src/domain/expr.rs` (`canonical_json`, `peel_pi`, `compute_structural_sig`, `ExprInterner`).
   - Exact/near duplicate leads: `omega_engine/alephir/aleph_ir/domain/detect_pairs.py` (`exact_matches`, `bucket_pairs`, `name_similarity`), Rust `src/alephir/src/domain/detect.rs` (`ExactRational`, `CONFIDENCE = "syntactic-lead"`), and `fm/lean/AlephIR/DeclarationTools/DuplicateAuditProbe.lean` (wraps Mathlib's `DuplicateDecls`).
   - Anti-unification: `omega_engine/alephir/aleph_ir/domain/generalize.py` (first-order statement schemas only; explicitly not least-general and not proof generalization).
   - Lean replay: `omega_engine/alephir/aleph_ir/infrastructure/verify_replay.py` + `verify_elaborated.py:classify_elaborated_contract` (`rfl` / explicit proof replay + axiom parsing).
5. **Identify assumptions, axioms, `sorry`, and proof gaps?** **Yes (implemented across specific paths, with gaps).** `verify_replay.py:_parse_axioms` parses `#print axioms`; `omega_engine/alephir/aleph_ir/domain/compression.py:FORBIDDEN_AXIOM_MARKERS` flags `sorryAx` and `Lean.ofReduceBool`; `production_discovery.py:_theorem_holes` flags theorems whose `body_tree` is `None` (only meaningful when `--include-proofs` is enabled); `verify_common._FORBIDDEN_TOKENS` rejects `sorry`/`admit`/`native_decide`/`axiom` in preambles.
6. **Trace mathematical claims back to their formal sources?** **Partial (provenance metadata & staging projection).** `index_schema.py` (`SCHEMA_VERSION = 4`) tracks `inventory`, `module_build`, `declaration`, `checked_edge` (with `proposition_json`, `axiom_audit_json`, `evidence_complete`), and `counterexample`. `pg_dag_bridge.py:export_staging_bundle` projects SQLite to zero-NULL staging JSON for `omega_memory.claim_versions` / `codex_derivations.dag_morphism` without touching live PostgreSQL.
7. **Industrial-scale ingestion, indexing, search, deduplication, and reconstruction?** **Implemented at prototype/single-node SQLite scale.** Rust binary `aleph-ir` (`src/alephir/src/bin/aleph_ir.rs`, `corpus_ops.rs:ingest_jsonl`, `dag_ops.rs:analyze_jsonl`, `tree_scanner.rs:scan_git_tree`) streams bounded JSONL into SQLite WAL with prepared statements, `KEY_CACHE_LIMIT = 32_768`, budgets (`max_time_ms`, `max_decls`, `max_record_bytes`, `max_input_bytes`), and `debug` binary present on disk (`src/alephir/target/debug/aleph-ir.exe`; `release` binary not built). `worker.py` adds single-node incremental SQLite job tracking. `corpus.py:mine` performs dictionary-pattern cost mining. `declaration_search.py` links external `lean-xplore` leads to audit names.
8. **What is missing before commercial viability?**
   - Distributed / multi-node ingestion, Postgres/columnar index backend (currently single-node SQLite + read-only staging JSON in `pg_dag_bridge.py`).
   - Multi-toolchain build farm & sandboxing (`declaration_audit.py` pins one Lean version `TOOLS/lean-toolchain`; `worker.py` refuses mismatched versions).
   - Definitional/modulo-associativity/typeclass-aware normalization (current `exact_key` is syntactic on elaborated `Expr`, not e-graph/defeq-aware).
   - Production authentication, multi-tenant API/UI, incremental CI hooks, release-built binaries (`target/release/aleph-ir.exe` absent), and end-to-end provenance verification (currently `ExportIR.lean` uses FNV-1a 64 while `corpus_oleans.py` uses SHA-256).
   - Real corpus benchmarks on 100k+ files (unverified at that scale in this repo).

### Three-Perspective Evaluation

1. **Professional Software Engineer:** Clean separation of concerns across Lean exporter (`ExportIR.lean`), Rust engine (`src/alephir/src/`), and Python orchestration (`omega_engine/alephir/aleph_ir/`), with explicit budget guards, fail-closed JSON envelopes, schema version refusals (`index_schema.py:init_db`), and exact-key collision checks (`NodeKeyCollision`). Weak spots: SQLite single-writer bottleneck, subprocess-per-call overhead (`engine_client.py`), FNV-1a-64 vs SHA-256 mismatch in `ExportIR.lean`, and absence of a compiled `release` binary or distributed queue.
2. **Professional Mathematician & Lean Researcher:** Strong epistemic hygiene — distinguishes `syntactic-lead` from kernel replay, refuses to treat hashes as proofs, separates `orphan`/`source_matched`/`build_verified` `.olean`s, handles `.server`/`.private` module parts, and refuses to overclaim `generalize.py` as proof generalization. Weak spots: no full surface `Syntax` AST (loses tactic/source provenance), no definitional-equality canonicalizer beyond syntactic `Expr` + explicit `rfl` replay, and `DuplicateAuditProbe.lean` requires Mathlib's `DuplicateDecls` (incompatible with Init-only packages without separate probe environment).
3. **Adversarial Reviewer:**
   - **Working (verified directly in this run):** `LeanInventory.scan()` over `3,472` files (`30s`), `module_identity` import parsing/resolution, `detect_pairs.name_similarity`, `build_aleph_tree.lean_code`.
   - **Implemented in source but NOT executed in this audit:** `ExportIR.lean`, `GraphAuditProbe.lean`, `DuplicateAuditProbe.lean`, `src/alephir` Rust binary (`debug` only exists), `verify_replay.py`, `worker.py`, `production_run.py`, `corpus.py:mine`, `expr_dag.py`.
   - **Scaffolding / partial / read-only staging:** `pg_dag_bridge.py` never connects to live PostgreSQL; `declaration_search.py` wraps external `lean-xplore` leads; `compression.py` notes `CHECKER_VALIDATION_UNAVAILABLE_REASON` (no certificate-payload checker exists in this tree).
   - **Unsupported commercial claims to avoid:** Do not claim "hundreds of thousands of files" throughput, "automatic proof deduplication," or "certificate-validated compression" from current code; no benchmark receipt at 100k+ files exists here, `release` binary is unbuilt, and `compression.py` explicitly states declared costs are not measured ratios.

## 5. Claim-Disciplined Summary

1. **What this supports:** Reusing AlephIR's `LeanInventory.scan()` and `module_identity`, 83 verified zero-reference byte-identical `.lean` duplicates (`1,052,951` bytes) were deleted under `fm/lean/Aleph/` with identical post-deletion import-resolution counts (`1,386` resolved, `161` missing, `0` ambiguous). `_aleph_tree.yaml` is retired, and `build_aleph_tree.py` now emits idempotent JSON-only `_aleph_tree.json` covering 100% of `3,403` surviving files with byte size, SHA-256, and numeric-enumeration status.
2. **What this does not support:** Does not delete any of the 23 dependency-blocked byte-identical groups (`840,153` B) or any of the 151 normalized-exact / 329 same-stem / 2 high-namesim near-duplicate findings; does not verify Lean compilation of `Sciences2` or `SciencesTFQMPaper`; does not benchmark AlephIR at 100k-file scale; and does not execute `ExportIR.lean` or the Rust `aleph-ir` binary.
3. **Narrowest defensible claim:** Deterministic deduplication of `fm/lean/Aleph/` removed 83 unreferenced byte-identical duplicates (1,052,951 B) with zero change to parsed import resolution, upgraded `_aleph_tree.json` to verified 100% SHA-256 coverage (`3,403` files), and documented AlephIR's implemented vs partial/missing capabilities from source inspection.
4. **Next test needed:** Build `src/alephir` in `--release` mode, run an end-to-end `ExportIR.lean` + `aleph-ir ingest` benchmark over `fm/lean/Aleph/` (including `WitnessedDifference` and `Sciences`), and decide whether to consolidate the 23 dependency-blocked `Sciences2`/`SciencesTFQMPaper` pairs by updating their local imports.
