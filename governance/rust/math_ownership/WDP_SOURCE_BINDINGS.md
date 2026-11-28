# WDP source bindings: compilation prerequisite

## Observed failure

The [preserved failure](wdp_source_bindings_failure.json) identifies PR #627 at
`085f6f3bf0f266d18ff4854b2e2c8ce38682edee`, CircleCI job
`099ddd48-7276-4cfe-96bc-ab05cfa6d284`, step 106. The three GCD provider tests
passed. Consumer compilation then failed because
`wdp_engine/question_preserving_encoding.rs` included a per-crate `Cargo.lock`
that does not exist. No consumer test ran.

## Repair

Use the shared workspace lock at `../Cargo.lock`. The emitted lockfile binding
already names `code/rust/Cargo.lock`; its bytes must come from that actual file.
Update the five other emitted names from pre-flattening paths to the current
repository-relative locations of their included bytes. Old receipts and source
snapshots remain unchanged. Current output now reports current paths; it does
not silently promote historical source bindings to the new source.

Keep all experiment algorithms and refusal rules unchanged. The existing
integration target gains one focused regression: call the actual public binding
function, resolve each emitted path from the repository root, and independently
hash the file read at runtime. Check that the six-input bundle includes the
workspace lock. This exercises the public result against filesystem bytes,
including the relocated source names and stale-build detection.

The hosted Rust job gains an explicit runtime-library check, which reaches WDP,
and runs that focused regression. The test command suppresses debug information
for the quantum and WDP packages while retaining assertions and overflow checks.
No new dependency or source file is needed in the Rust workspace.

## Verification state

No local native build was started after the recorded disk stop. At reviewed
head `1a235445f2793355bf7e4ddbebf540d07bd25279`, hosted CI compiled the runtime
library and passed the focused binding test: one passed, zero failed, nine
filtered out. All four PR checks were green before PR #628 merged at
`98aed97caaf220398c84200fc10f9e8c65b0c928`. The
[verification record](wdp_source_bindings_verification.json) identifies the
exact job, steps and log hashes. The original publication receipt retains its
pre-CI pending state and original artifact bindings.

The audit was refreshed at the implementation commit, with two current-hash
re-reviews and both reproducibility checks. Neither source resolved a math
finding; classifications and ownership dispositions remained unchanged.
Type checking and digest equality do not establish authentication, a theorem,
a score promotion or unit coverage. The GCD consumer target still requires its
own complete passing run after integrating this prerequisite.
