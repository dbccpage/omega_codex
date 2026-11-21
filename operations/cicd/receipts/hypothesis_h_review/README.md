# Hypothesis H review: current workspace bindings

This folder records the current source bindings needed to complete the full Rust
workspace checks for the Hypothesis H repair. The repair starts from main
`daa9cec2eb58801d859bf38ee8b737960dd1c066`. Original receipts, source manifests,
firmware bundles and figure exports remain at their original paths, unchanged.

The new LGGR, F2 score, activation FOC and EPK manifests identify their predecessor
and list each changed input digest. Cargo/Lake registration changes make an old
whole-workspace input hash stale without changing its original execution record.
The current checks use these explicit new records and retain their original
fixture, source inventory, refusal and numerical assertions. Legacy source
revisions remain provenance; the `current_source_review` field describes the
new binding. No deletion-eligibility or complete-import flag is promoted.
The proposal-recovery check's current EPK test digest is also updated; its
historical recovery record is retained. Its 5,670-row independent corpus and
seven semantic refusal controls continue to run.

`synthetic_figures/` was produced by the existing native
`reproduce_lggr_synthetic_figures` command. It binds the current implementation
and lockfile and contains the same nine producer families. The earlier captured
exports remain historical evidence.

`firmware/` contains a fresh offline Arm release build and UF2 conversion. Its
manifest binds the eight actual build inputs, compiler, build environment,
identity fingerprint and image bytes. The recorded source base is the base of
the review worktree; its input digests identify the actual build. The pinned
picotool archive digest was checked before conversion. Tests still reject both
historical bundles as current-source evidence and retain corruption controls.
No device was opened, flashed or physically observed.

`s3_regression_lean_receipt.json` and `circuit_lean_receipt.json` were produced by
the existing explicit record mode after successful Lean/Rust comparisons and
semantic mutation checks. Normal required gates run with record mode unset and
verify these separate current records. Earlier S3/S4 receipts are retained.

The M1 test separately verifies historical Rust execution and note hashes against
the exact M1 Git snapshot, then checks current Lean receipts, current note anchors
and claim hygiene. Its historical receipt remains byte-identical. Current
Observer and ClockComparison theorem counts are 8 and 28, respectively; the
14-receipt chain contains 341 theorems.

The normal-form fixture tests preserve all reference cases. Relative paths are
normalized to `/` for reference lookup. A read refusal must retain its code,
locus, path details and refusal prefix; the trailing native OS error text may
differ between Windows and Unix.

The review's initial failed disk-limited attempt remains recorded in
[`verification.json`](../../../../dag/derivations/08_spine/hypothesis_h_review/evidence/verification.json).
The completion record and final check results belong beside that review, rather
than replacing its earlier evidence. Passing these checks establishes only their
declared finite/software terms, without closing an OWE or authenticating a
foreign runtime or physical performance.
