# Rust receipt and claim review repair

This follow-up repairs the 15 Rust receipt failures and eight stale
claim-to-proof reviews reported at PR #709 head
`a2309be3edf20710d60f21e46dd704d3de040f12`.

## Receipt identity and execution

| Claims | References | Repair |
| --- | ---: | --- |
| DER-340 | 2 | Verify unchanged bytes through the recorded moves. |
| DER-9127 | 2 | Verify unchanged bytes through the recorded moves. |
| DER-9711 through DER-9718 | 8 | Verify unchanged LGGR receipt bytes. |
| DER-9702, DER-9703, DER-9705 | 3 | Execute and record the current F2 suites. |

The store loader combines the retained Lean aliases with the recorded Rust
relocation and flattening inventories. It rejects unsafe paths and cycles,
and resolves current names to themselves. Current Rust inputs introduced
after those inventories keep their existing current paths; recorded move
entries take precedence. Versioned current receipts retain their modern
paths even when an input is missing, so a byte-identical old-path shadow
cannot replace it. The receipt verifier still
compares every bound source digest. The twelve moved references retain
their original receipt bytes.

The three F2 replays use current input manifests generated from the
preserved canonical manifests. They bind the source closure, current
custody helper, manifest, Cargo inputs and recorder. Their finite scope
limits remain in those manifests. FTC remains conditional on supplied
ordered-field, completion and cofinal-schedule terms. Dyadic schedules
retain their stated Archimedean and rational-host terms. Score bounds
retain the explicit visible bounds and Horner polynomial controls. The
flags for a complete F2 import, LGGR deletion, construction of a real host
and construction of a completion remain false. The recorder enables
ignored live tests
where required and keeps new receipts in a versioned directory. Optional
raw output capture preserves each attempt without overwriting earlier logs.

On Windows, run a byte-identical copy of the already built recorder outside
Cargo's target directory when recording a checks_g07 integration test.
Cargo may rebuild that crate's binaries, and Windows locks a running
executable. The first score attempt stopped before any tests at that lock;
its failed receipt and logs were retained before retrying the same source
revision from a copied recorder.

The explicit [replacement ledger](../../dag/v2/receipts/receipt_binding_updates.json)
retains each previous receipt and digest. Its checker requires the original
check identity, owner node, unchanged prior receipt bytes, a successful
zero-skip run, clean bound files and matching current and committed source
bytes. It hashes and parses the same freshly read receipt buffer.
Regression controls reject substituted checks, changed receipt bytes,
rehashed uncommitted sources, dirty runs, failed runs and skipped tests.

## Claim correspondence

The [source review](../../dag/v2/receipts/claim_alignment_source_review_2026_11_29.json)
binds the current statements for DER-10, DER-33, DER-67, TFQ-0566,
TFQ-0606, TFQ-0610, TFQ-0611 and TFQ-0612. It records precise source spans,
source digests, retained Lean receipt bounds and the prior reviews.
DER-33's registered checker path is corrected to its current location.

These are automated source and declaration correspondence reviews.
They retain the narrowed statements and their exclusions. They do not
report a fresh kernel replay for those eight claims or a human review.

## Verification

| Check | Result |
| --- | --- |
| Three live F2 suites | 15 passed; zero failures, errors or skips. |
| Statement source controls | 51 variants checked across the three suites. |
| Distinct replay inputs | 62 files matched current and committed bytes. |
| Rust DAG gate regressions | 20 passed; zero ignored. |
| Recorder and selector regressions | 13 passed; zero ignored. |
| Receipt replacement regressions | 5 Python tests passed. |
| Claim correspondence compiler regressions | 8 Python tests passed. |
| Taxonomy | 4,802 claims; 11,231 edges; 4,774 tracked references. |
| Active bindings and current replay manifests | Both checkers passed. |

The fresh replay input is
`4de0585ca3d0fe8a34a781a2685060f2b6b05b76`, with Lean 4.33.0
and rustc 1.99.0. The checkout must contain this Git commit for exact
source verification. A metadata-only successor reuses these results
only while every bound source still matches that recorded revision.

The allowed Lean dependencies remain `propext` and `Quot.sound`.
FTC's actual output reports 70 checked theorem types and dependency sets,
787 exact Lean/Rust rows agreeing and 20 rejected corruptions.
The source review for the eight other claims remains separate from
these three fresh executions.

All 968 indexed Lean source/receipt bindings match. Receipt replacement
controls reject substituted checks, stale cached hashes and uncommitted
source bytes.

With CARGO_TARGET_DIR set to the existing shared cache, build and run the
native full-store check:

```powershell
$toml = "code/rust/Cargo.toml"
$bin = "dag_v2_gate"
cargo build --offline --locked --manifest-path $toml -p checks_g03 --bin $bin
$gate = Join-Path $env:CARGO_TARGET_DIR "debug/dag_v2_gate.exe"
& $gate verify --repo-root . --root dag/v2 --mode migrated-baseline --json
```

The full-store command uses migrated-baseline mode. Its retained warnings
include unreviewed edge terms and legacy missing or Python-era Rust receipts.
It does not establish the strict graph's completion or approval.

## Hosted checks and ingestion

The [CircleCI diagnosis](circleci_diagnosis_2026_11_29.md) identifies
`free-plan-no-credits-available` on all three PR jobs and the same three jobs
on the exact main base. Those jobs failed before compiler or test execution.
Changing repository build commands cannot provide account credits.

Library ingestion remains paused. The read-only PostgreSQL check found
zero active selected-collection vector workers. No library ingestion,
vector backfill, hosted database sync or merge is part of this repair.
