# Slice 3: canonical functional sum storage and normalization

The [pre-edit routine](slice3_functional_sum_routine.jsonl) binds the one current
finding before editing. The witness stores the reduced sum of three integer
numerators over one positive denominator. It currently owns another pair of
scalar fields and a private Euclidean GCD loop; token search across all 4,718
Rust files finds the two public names only in this root file.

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
finding open until actual native verification and bind its result in the
[receipt](slice3_functional_sum_receipt.json). No local native build resumes;
per-file 85 percent unit-only coverage and other findings remain outstanding.
