# Moscow Operads (`omega_engine/moscow/operads`)

**AuthorityEffect:** None.

Operad Python modules and tests live here under the `omega_engine.moscow.operads` import namespace. Existing data, manifests, and historical receipts remain under `omega_engine_operads/`. New patterns and skill documents go here. The `.agents/` and `.codex/` hosts use relative symlinks for projected scripts and tests, so check out the repository with symlink support before running host entry points.

The existing Rust operads crate is documented in [ANA-005](../../../atlas/ANA-005-OPERADS/README.md). The Anomalon v000 companion Rust parity crate is deferred.

## Contents

- `anti_pattern_hunter/lean_comment_stripper.py` — Nested Lean 4 block comment, line comment, and string-literal stripper (repairs `CM33`(d)).
- `anti_pattern_hunter/scanner.py` — Deterministic anti-pattern scanner (`PatternFinding`, `ScanReceipt`, `scan_file`, `run_hunter`).
- `patterns/` — Anti-patterns and their healthy twins, from `AP_LN_005` on. Earlier ones are in `omega_engine_operads/patterns/`.
- `patterns/anti_skill_catalog.v1.json` — One record per anti-pattern of both folders, written by `infrastructure/anti_skill_catalog_compiler.py`. The copy in `omega_engine_operads/skill_operad/json/` is no longer updated; `skill_operad/json` here is a symlink to that folder.
- `skills/techne-code-lean4-anti-patterns/SKILL.md` — Lean 4 skill with checks `AP_LN_005` to `AP_LN_008`.
- `tests/test_lean_comment_scanner.py` — Unit and real-corpus regression tests for `CM33`(d).

