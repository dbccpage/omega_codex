# Slice 3: move generic LP verification into mathematics

The [routines](slice3_lp_verifier_routines.jsonl) bind both current Core
findings before editing. The planning base is PR #641's verified-source
publication `1643e2d52`, now merged as `a6a64bc71`. Its original dot receipt
and pre-edit routines stay frozen.

Create the missing max-form primal/dual pair-verification capability in the
existing `engine_solvers` math crate before changing Core. The math function
checks `x,y >= 0`, `A x <= b`, `A^T y >= c` and matching objectives. It returns
only the two exact rational objective values or one of the existing mathematical
refusal meanings. Existing quotient-L1 and equality-standard-form APIs do not
silently substitute for this contract.

Core keeps its public constructor, argument conversion order, witness clones,
error variants and certificate/authority metadata. It delegates the entire
mathematical check to the new API. Preserve shape-first, negative-variable,
primal-row, dual-column and objective-gap ordering; retain all zero dimensions,
signed coefficients/bounds and arbitrary precision. No new raw-rational
validation is introduced, and no theorem or authority status is promoted.

Use canonical matrix::dot for all four kinds of pairing. A single temporary
column vector adapts the nested input rows for the dual check; it adds no
parallel scalar/matrix type or arithmetic implementation. The resolved old
dot finding stays structurally resolved and its caller evidence is refreshed.
The LP finding stays open until actual focused checks pass.

Add direct math regressions for literal objectives, signed data, negative
variables, all shape families, empty/zero-row/zero-column cases, ordered
feasibility/gap refusal and shape-before-malformed-scalar behavior. Retain the
complete seven-test Core group and canonical provider test. Re-review all
changed source, inspect dependency direction, regenerate census/ownership and
verify raw Git input bytes. No local native build resumes after the disk stop;
per-file 85 percent unit-only coverage remains outstanding.

Source revision `16d40cde4` contains the real math API before its caller change,
then the Core delegation and merged prerequisite. All other 32 Core function
bodies, its public signature/conversions and certificate construction bytes are
unchanged. Full offline locked Cargo metadata resolves 369 packages and 92
workspace members, with no normal/build dependency path from solvers back to
certifiers in the resolved current graph. No all-feature or future graph claim
is made.

The actual standard-form verifier was also compared: it minimizes `c.x` under
`A x = b`, allows unrestricted dual signs, uses `A^T y <= c` and validates raw
scalar encodings differently. Those terms are not a drop-in substitute. Its
private generic `dot` is nonetheless a duplicate primitive; this review adds a
separate open finding without changing that source or claiming it remediated.

The new hosted selection expects 14 unit methods: six math, seven retained Core
and one primitive-provider method. Existing CI groups stay enabled. The LP
finding remains open until those checks execute. The
[receipt](slice3_lp_verifier_receipt.json)
records source/artifact bindings and actual verification state.

Hosted verification at `c8f8eec9b` passed all 14 focused unit methods: six new
math, seven retained Core and one canonical dot. Retained groups also passed;
there are 180 selected executions, including eight repeated methods across
commands, rather than 180 distinct methods. No failures or ignores occurred.
The LP finding is resolved and Core's adapter is now clean; the separate
standard-form primitive finding remains open. Rust, governance and Lean passed,
while Vercel's daily deployment quota still prevents merge. This verifies the
mathematical extraction, not an all-four-green merge decision. The original
inner-product receipt and both pre-edit routine records remain frozen.

Current focused local verification

Local verification at dceb496db57cbf2ca5e874d371596e055901ec1c: 14 unit and 0
integration methods passed, zero failed or ignored. The actual --lib/--test
commands and reversible raw logs are recorded in
lp_verifier_local_verification.json. Per-file unit-only coverage remains
unmeasured.

The [local integration record](lp_verifier_local_verification.json) binds the
current ownership artifacts and verifies the original receipt at its own
historical revision. Original plans and published evidence remain frozen. The
user authorizes local Rust tests and review as the merge gate, ignoring CircleCI
credit failures and app goal status.
