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


Current local integration

The [current integration record](science_gcd_current_integration_local_verification.json)
reuses the 43 science unit passes at `d42227601101dc0ec22bf27ca9923121d2c41b07`.
The 15 raw command logs are published reversibly alongside that record. All
13 workspace packages in the five tested roots' dependency closures have
identical source, and all 68 resolved dependency lock entries, profiles,
workspace dependency settings and ancestor Cargo/toolchain configuration match.
No new native build was started for this integration. The seven canonical-root
and 30 RREF passes in the original reconciliation remain results at that
original source. Both original records and the pre-edit routines stay frozen.

Current main's probability-power, Farkas and diagonal-state resolutions remain
resolved. The current ownership totals come from review_progress.json. The
user's local Rust/review gate governs merging; CircleCI free-plan failures and
the app's goal status are outside that gate. Per-file unit-only line coverage
remains unmeasured.
