# Phase 08 fixtures

AuthorityEffect: None.

`project/` is a two-module Lake package (`AuditFix.Base`, `AuditFix.Use`) with the
TARGET 008 adversarial cases: (a) a `native_decide` axiom reached through five hops
across modules, plus a `sorry` and a custom axiom; (b) `@[simp]` duplicates, one used by
`simp` in the other module; (c) a universe-specialized false duplicate
(`idEq.{u}` over `Sort u` versus `idEqType` over `Type`); (d) genuine duplicate theorems.
It also has a duplicate made `@[simp]` only by `attribute [simp]` in `Use.lean`, a
duplicate used only by a private declaration (both invisible in the per-module export),
instance/coercion duplicates, universe-swapped duplicates and same-type
definitions with different bodies.

`base.jsonl` and `use.jsonl` are the shards `aleph-ir audit --project project ...`
exported with the native `aleph-export-ir` (Lean 4.35.0, environment mode,
`--include-proofs`). Used by `tests/r13_phase08_audit.rs`. Frozen: regenerate both
together (`lake build` in `project/`, then rerun the audit and copy the two shards).
The live end-to-end run, with Lean replay, is
`omega_engine/alephir/tests/test_phase08_audit_live.py`.
