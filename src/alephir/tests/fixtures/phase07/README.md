# Phase 07 fixtures

AuthorityEffect: None.

`P07Taint.lean` compiled with Lean 4.35.0 (`lean -o P07Taint.olean P07Taint.lean`)
and exported with the native `aleph-export-ir --include-proofs`:

* `taint_env.jsonl`: environment mode (`--pairs P07Taint <olean>`), records carry Lean's
  collected axiom census and queried attributes;
* `taint_scan.jsonl`: scan mode (`<olean>` only), no collected census.

Used by `tests/r12_phase07_normalization.rs`. Frozen: regenerate both together.
