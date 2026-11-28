# Slice 3: unsigned GCD in science formulas

The [source-bound routines](slice3_science_gcd_routines.jsonl) precede Rust
edits and bind all 14 selected files at `8d83ecacf`. They contain 15 call sites
across biology, chemistry, economics and machine learning. Each selected audit
row has one open finding. The independent PR starts from merged main
`eda9fbe6d`; all selected pre-edit file hashes match that main revision. It
contains no changes from the separately reviewed inner-product PR #641.
Existing domain formulas and fraction carriers stay
with their disciplines; only their generic Euclidean kernels are replaced.

The number-theory module currently offers native `usize` GCD and a separately
checked positive signed GCD. Neither is the full native `u64` contract on all
platforms. Add `rational::gcd_u64` using the existing `num_integer::Integer`
implementation. Its zero/zero result is zero; all other results are the
nonnegative greatest common divisor. No narrowing, floating arithmetic, new
scalar carrier or domain forwarding facade is needed.

Remove each private Euclidean body and call that API directly. Seven helpers
return one for zero/zero: retain this convention by applying `.max(1)` at their
call sites. Preserve the two callers that already apply `.max(1)`. The surface
occupancy helper returns a Result around checked unsigned remainder; its only
failure is unreachable because each loop iteration establishes a nonzero
divisor. Remove that private Result wrapper and its call-site question mark;
retain every actual domain guard and error, checked product/division and order.
All other old function bodies must be byte-identical except direct provider
substitutions in the 15 listed callers.

Add native-u64 provider boundary and bounded independent divisor-search tests.
Add a focused regression at each domain consumer, exercising literal reduction,
zero numerators or domain refusal/overflow where applicable. Run complete unit
groups for each selected module and the provider group in hosted CI. Retain
prior CI groups; no local native build resumes after the disk stop.

Regenerate the census after committing production source, bind the current
provider file without resealing historical receipts, re-review every changed
source and verify all manifest inputs against Git objects. Keep findings open
until the actual provider and consumer commands pass. At reviewed head
`32e221db0`, both provider tests and all 41 selected consumer units passed, with
zero selected failures or ignores. All 14 findings now have verified routines
and are resolved. These scoped tests do not
measure the outstanding per-file 85 percent unit-only coverage floor.
