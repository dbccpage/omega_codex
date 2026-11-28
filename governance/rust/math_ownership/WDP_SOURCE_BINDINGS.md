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

No local native build is started after the recorded disk stop. Hosted CI must
compile the runtime library and pass the focused source-binding test before
this prerequisite is merged. The audit is refreshed at the implementation
commit, with two current-hash re-reviews and both reproducibility checks.
Neither source is changed to resolve a math finding; classifications and
ownership dispositions remain unchanged. Type checking and digest equality do
not establish authentication, a theorem, a score promotion or unit coverage.
