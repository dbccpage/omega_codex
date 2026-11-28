# Slice 3: canonical standard-form LP pairings

The [pre-edit routine](slice3_standard_lp_dot_routine.jsonl) binds the source
before editing. Focused inspection found a generic zipped rational dot kernel
in a previously clean audit row. The max-form batch records the same new
finding but leaves it open; this independent batch remediates only that
primitive, with no dependence on the new max-form API.

Replace the three helper calls and inline transpose-column sum with direct
canonical exact matrix::dot calls. Keep the constructor, private shapes,
positive-denominator and negative-primal checks, unrestricted dual signs,
ordered row/column/objective checks and boolean refusal surface. Existing
shape invariants make provider length errors unreachable; such errors map to
false. A cloned column vector only adapts storage. Retire the private helper
and add no public facade or dependency.

Add four focused unit methods: literal fractional and 200-bit values, shape
and malformed-scalar refusals, violated constraints/objectives with valid
negative dual cases, and explicit zero dimensions. Retain all three original
solver unit methods and every other original function body, including simplex
search and pivot-budget behavior. CI selects seven solver methods and one
canonical dot method. The finding stays open until those methods actually run.

The [receipt](slice3_standard_lp_dot_receipt.json) records source, artifact and
execution bindings. Regenerate/check discovery and complete ownership, verify
raw Git inputs, and keep all original verified receipts frozen. No local
native build resumes; per-file 85 percent unit-only coverage remains
outstanding.

Hosted execution at `1d8968eb9` passed all eight selected unit methods: seven
solver methods, including the four new regressions, and one canonical dot.
All retained selected groups passed too: 174 executions, with the dot method
repeated once across commands. The exact Cargo-target breakdown is 28 unit
executions and 146 integration executions. Zero failures or ignores occurred.
The standard-form primitive finding is resolved and its file is clean. Rust,
governance and Lean passed; the separate Vercel quota failure still holds the
PR from merge. Original receipts and the pre-edit routine remain frozen, and
per-file unit-only coverage remains unmeasured.

Current focused local verification

Local verification at 55dbdb0653fc6a233706b3cd3023fe64e79b0c59: 8 unit and 0
integration methods passed, zero failed or ignored. The actual --lib/--test
commands and reversible raw logs are recorded in
standard_lp_dot_local_verification.json. Per-file unit-only coverage remains
unmeasured.

The [local integration record](standard_lp_dot_local_verification.json) binds
the current ownership artifacts and verifies the original receipt at its own
historical revision. Original plans and published evidence remain frozen. The
user authorizes local Rust tests and review as the merge gate, ignoring CircleCI
credit failures and app goal status.
