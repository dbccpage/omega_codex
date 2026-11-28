# Slice 3: canonical functional sum storage and normalization

The [pre-edit routine](slice3_functional_sum_routine.jsonl) binds the one current
finding before editing. The witness records the reduced sum of three integer numerators over one
positive denominator. Its former pair of scalar fields and private Euclidean
GCD loop are retired. The original token search across all 4,718 Rust files
found the two public names only in this root file.

Store the result in the real num_rational::Rational64 type and use the existing
number-theory checked_positive_gcd_i64 directly. Keep the public constructor and
parts() signatures, denominator refusal before arithmetic, two ordered checked
additions, magnitude-overflow and checked-division behavior. The positive
denominator guard makes canonical (0,0) refusal unreachable. Construct new_raw
only after those checks establish the reduced positive-denominator pair.

The private representation and derived Debug text change; external Debug-format
compatibility is not claimed. This is a functional record wrapper around the
canonical rational type, with no new scalar operations or public facade.
Dependencies and root exports stay intact.

Add four focused unit methods for signed reduction/cancellation, invalid
denominator precedence, intermediate/magnitude overflow, maximum values and
error display. CI selects those four and the three existing checked-GCD unit
methods. All other original function bodies remain byte-identical. Keep the
original publication state in the frozen
[receipt](slice3_functional_sum_receipt.json). All seven selected local unit
methods now pass and the finding is resolved; the local verification below
records the current evidence. Per-file 85 percent unit-only coverage and other
findings remain outstanding.


Current focused local verification

Local verification at b2d440d7127d0b0388278d58203b7ab4f6cd6f02: 7 unit and 0 integration methods passed, zero failed or ignored. The actual --lib/--test commands and reversible raw logs are recorded in functional_sum_local_verification.json. Per-file unit-only coverage remains unmeasured.

The [local integration record](functional_sum_local_verification.json) binds the current ownership artifacts and verifies the original receipt at its own historical revision. Original plans and published evidence remain frozen. The user authorizes local Rust tests and review as the merge gate, ignoring CircleCI credit failures and app goal status.
