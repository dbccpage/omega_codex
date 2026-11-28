# Slice 3: retire the unused PO Gaussian carrier

The [routines](slice3_po_core_routines.jsonl) bind all three PO core findings
before editing the dirty file. Only `PO-CORE-001` is ready for implementation;
the matrix and L1 routines are concrete proposed follow-ups and remain open.
The frozen [pre-edit consumer inventory](po_gaussian_consumers.json) records
syntactic imports at that revision,
alias/glob routes and qualified names across all 4,718 census paths. Its only
PO Gaussian import is the existing port-unit test. Compilation remains required;
this inventory is not a proof about arbitrary macro expansion or external users.

Retire the public PO `GaussianRational` struct and its arithmetic methods.
Migrate the test directly to `engine_number_theory::cyclotomic::GaussianRat`
and `engine_number_theory::scalar::divide`. The canonical fields are `re/im`.
Use the checked scalar API for division: the inherent Gaussian `inv` method
panics on zero. The ported test now observes canonical `ScalarError::ZeroInverse`
instead of the removed PO API's `Refused`. This intentionally removes a public
duplicate; no compatibility carrier, alias or forwarding facade is added.

Add an exact fractional regression with independently calculated product,
quotient and norm values. Retain the old integer arithmetic expectations.
Use only a kernel dev dependency for this test migration. Run the two existing
cyclotomic Gaussian tests, the scalar field-law test and the two selected port
Gaussian tests in hosted CI. All other original function bodies must remain
byte-identical. Matrix, L1, domain refusal and authority code stays intact.

Re-review both changed Rust files, refresh discovery/ownership and provider
bindings, and verify every census input against raw Git bytes. Keep the selected
finding open until actual focused execution passes; the core file remains dirty
for its matrix and L1 findings afterwards. Historical receipts remain frozen.
No local native build resumes after the disk stop; no theorem or per-file
85 percent unit-only coverage result is inferred.

Hosted source verification at `bb72b7a40` passed all five Gaussian methods:
three provider unit methods and two port-fixture methods, with zero failures or
ignores. All 127 retained selected methods also passed and all four checks were
green. The Gaussian finding is now resolved; `core_types.rs` remains dirty for
the open matrix and L1 findings. The [verified receipt](slice3_po_gaussian_receipt.json)
records the exact log hashes and executed names. Original routines and the
pre-edit consumer inventory remain frozen. A later integration publication must
preserve this tested snapshot and record its combined checks separately.


Current focused local verification

Local verification at e6823acca9c814869fe644fd06305fe334e84fa4: 3 unit and 2 integration methods passed, zero failed or ignored. The actual --lib/--test commands and reversible raw logs are recorded in po_gaussian_local_verification.json. Per-file unit-only coverage remains unmeasured.

The [local integration record](po_gaussian_local_verification.json) binds the current ownership artifacts and verifies the original receipt at its own historical revision. Original plans and published evidence remain frozen. The user authorizes local Rust tests and review as the merge gate, ignoring CircleCI credit failures and app goal status.

Current main already supplies the normal number-theory dependency. This integration removes the redundant dev entry from the original plan. PO matrix and L1-norm findings remain open.
