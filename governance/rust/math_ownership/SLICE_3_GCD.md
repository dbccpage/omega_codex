# Slice 3, batch 2: checked signed GCD

## Source and intended result

The base is merged PR #620 at
`582fcc28b9c34b811338b1a9b45472a05c930401`. The
[source-bound routines](slice3_gcd_routines.jsonl) were recorded before editing
Rust. They identify all 27 selected findings, original hashes/spans, callers,
actions, contracts and verification commands. All 27 helper bodies have the
same SHA-256: `d32a3e72924d6e0003cfaf309bb4adebb898f2c3c6122bda0c6c5abe30c351b8`.
Six bodies have one call each; 21 have no calls in their source syntax trees.

## Remediation

Extend `engine_number_theory::rational` with `checked_positive_gcd_i64` and a
`PositiveGcdError` enum. The existing `num_integer::Integer::gcd` supplies the
Euclidean implementation. The new API checks signed magnitudes before calling
it and rejects `(0, 0)`. No integer widening or representation change is needed.
It returns a positive `i64` on success and never takes the absolute value of
`i64::MIN` unchecked. The existing `gcd_usize` API remains unchanged.

Replace the six active calls directly with that API. Each consumer converts
its typed error into its existing private `ClaimError` through `From`:
`SignOverflow { value }` becomes `gcd sign / value / 0`; `BothZero` becomes
`gcd / 0 / 1`. Left operand validation remains first. After valid magnitudes,
the old checked-remainder failure was unreachable because both operands were
nonnegative and the divisor was nonzero. Add consumer refusal tests through
the actual conversion used by `?`.

Remove the 21 unused helper bodies without introducing imports or forwarding
functions. Preserve all files and every other existing function. Original
findings remain in the ledger with current source evidence and original
hash/span lineage in the batch receipt.

## Tests and limits

Provider unit tests cover signed/zero inputs, both extrema, both refusal cases,
and all pairs in `-64..=64` against an independent bounded divisor-search oracle.
A single `engine_runtime` integration target includes all 27 existing test
modules, preserving their private scopes and file-relative fixtures. This runs
the previously unrouted `suite_report.rs` as well. The test target uses existing
runtime dependencies plus an explicit test-only `algebraic_fields` dependency
for the existing Hilbert test and `tfqm_fsp` for the suite report. No
math-to-domain dependency is added.

Use one Cargo job and the shared target cache after checking active builds.
The routines contain the two focused Cargo commands. Refresh discovery at the
implementation commit; re-review all changed/new Rust files and compare the
remaining decisions byte for byte. Independently rescan syntax for removed
local bodies and six direct canonical calls. Run both reproducibility checks
and the inspection integrity suite before publication.

The integration harness is not counted as unit-only coverage. The 85 percent
per-file coverage floor remains outstanding. This batch targets only the 27
selected GCD findings; other arithmetic and physical claims retain their scope.

## Verification history

The provider's three unit tests passed, including all 16,641 bounded input pairs.
The first consumer build exposed the pre-existing quantum module-route failure;
that prerequisite was repaired and merged as PR #624. A second local consumer
build used zero debug information for the quantum and runtime packages while
retaining test assertions and overflow checks. It was stopped before disk
exhaustion; it supplies no passing consumer result. No local native build is
continued after that stop.

The hosted Rust job now runs both focused commands. Its consumer command uses
zero debug information for quantum, WDP and runtime packages. The WDP
setting reuses the prerequisite test build; assertions and overflow checks remain
enabled. Source-reviewed findings
stay open with routines in progress until the actual consumer run passes.
No historical score or coverage result is promoted to cover changed source.

Source review also caught and repaired a new import preceding the measurement
module inner documentation. Rustfmt reproduced E0753 before the repair and
parsed the corrected source successfully; the documentation bytes are preserved.

The first hosted consumer attempt failed before tests on the missing WDP lock
include. Its three provider tests passed. PR #628 repaired that prerequisite
and verified runtime compilation plus the binding regression before merge.
The [failure](wdp_source_bindings_failure.json) and
[passing prerequisite](wdp_source_bindings_verification.json) preserve both
outcomes. At that point the consumer run remained pending; prerequisite compilation
alone closed none of the 27 findings.

The next hosted attempt passed the provider tests and source-binding regression,
then exposed two unresolved crate references in the formerly unrouted suite
report. The [preserved failure](slice3_gcd_consumer_failure_1c5caab98.json)
identifies both E0433 diagnostics. Use the current `engine_quantum_physics`
crate name and declare the real `tfqm_fsp` package as a test-only dependency.
The dependency graph passes locked offline metadata validation without a local
build. All 114 consumer tests remain in the target; none is filtered or removed.
This changes one existing `library_agrees` body only to correct its crate name;
645 other existing consumer function bodies remain byte-identical.

## Verified result

At tested head `a62853222c4fa1f3301f4aa6d502ad6b8038fd42`, CircleCI job
`6ef583d8-b4ff-4f6f-9ab9-b283a1c94d59`, step 107 passed the three provider
unit tests (268 filtered out), then all 114 consumer integration tests with no
failures, ignored tests or filters. The actual test-name inventory covers all
27 source modules and all six new refusal-mapping tests. All four PR checks
were green at that tested head.

The receipt retains both failed hosted attempts, the stopped local attempt,
and the passing result with its exact log hash. All 27 selected findings now
have verified routines. The original pre-edit plans remain frozen. This final
verification publication changes audit/docs only; Rust and Cargo inputs remain
byte-identical to the passing head. No local native build resumed. Independent
source review found no remaining actionable issue in this batch. Per-file
unit-only line coverage and all other ownership findings remain outstanding.
