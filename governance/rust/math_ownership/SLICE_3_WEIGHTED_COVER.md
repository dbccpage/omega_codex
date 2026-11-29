# Slice 3: canonical bounded weighted set cover

The [pre-edit routine](slice3_weighted_cover_routines.jsonl) records a newly
identified generic optimizer in the WDP mutation suite. Its bounded weighted
set-cover dynamic program belongs in the math solver crate. No matching API was
located in the existing solvers crate; add a real canonical implementation and
leave domain incidence conversion and refusal text in WDP.

The [historical counterexample](weighted_cover_preexisting_counterexample.json)
extracts the exact old Rust bodies at the recorded revision. A single covering
test priced at u64::MAX - 1 panics on a redundant transition. The ordinary-price
control and panic-payload assertion both pass. These two source-extraction
fixture methods are reproduction evidence, not installed-package verification.
The defect predates the preceding GCD repair, which explicitly did not certify
the optimizer. The repository release profile enables overflow checks.

Skip transitions adding no new points before checked addition. Preserve the
20-point bound, positive prices, checked suite-price and nonempty sentinel
refusal, empty-universe behavior, stable ascending-state/column first-reached
witness and sorted unique indices. This order does not promise a globally
lexicographically smallest optimal witness. Keep JSON schemas, status, authority
effects, existing refusal text and all other old functions unchanged. The WDP
crate already has the normal solver dependency; Cargo files stay fixed.

Add independent bounded subset-enumeration comparisons, literal overlap/tie,
full-width, empty, invalid and cap-boundary cases to the actual math provider.
Exercise the repaired full-width cost through public WDP JSON and retain all
five existing WDP mutation-suite units. Keep the new ownership finding open
until focused native package tests pass. Preserve all historical receipts.
Per-file unit-only coverage remains unmeasured; no whole-workspace, Lean,
general theorem or physical claim is made.

 Current focused local verification

Local verification at 5cbf4372c2cb58f34d8d6d13face2e32e8b19706: 13 unit and 0
integration methods passed, zero failed or ignored. The actual --lib/--test
commands and reversible raw logs are recorded in
weighted_cover_local_verification.json. Per-file unit-only coverage remains
unmeasured.

The [local integration record](weighted_cover_local_verification.json) binds the
current ownership artifacts and verifies the original receipt at its own
historical revision. Original plans and published evidence remain frozen. The
user authorizes local Rust tests and review as the merge gate, ignoring CircleCI
credit failures and app goal status.
