# Moscow Operads (`omega_engine/moscow/operads`)

**AuthorityEffect:** None.

Canonical location for new and repaired operad Python modules and tests.
Companion Rust implementations are slated for `src/omega_engine_v0/moscow/operads/` (currently deferred per user instruction).

Legacy copies under `omega_engine_operads/`, `.agents/`, and `.codex/` are not target locations for new operad development.

## Contents

- `anti_pattern_hunter/lean_comment_stripper.py` — Nested Lean 4 block comment, line comment, and string-literal stripper (repairs `CM33`(d)).
- `anti_pattern_hunter/scanner.py` — Deterministic anti-pattern scanner (`PatternFinding`, `ScanReceipt`, `scan_file`, `run_hunter`).
- `tests/test_lean_comment_scanner.py` — Unit and real-corpus regression tests for `CM33`(d).

