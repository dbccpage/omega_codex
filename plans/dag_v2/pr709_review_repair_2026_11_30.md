<!-- markdownlint-disable MD013 -->

# PR 709 request-changes repair round

The review examined 3a7fb2158a63a21fed2a9ecc4072d3cc266e4df2.
These repairs build on the PostgreSQL head 47c219b73b63f694774872a5daecb66704663286.
The code and regression source commit is 7643d20c03365a55259b8b4e74807eb632611f2f.

All four findings use ACCEPT_AND_FIX. None asserts that earlier recorded
runs actually selected shadow files, and none changes the mathematical claims.

| Finding and disposition | Repair | Regression |
| --- | --- | --- |
| F-01 ACCEPT_AND_FIX P1 oracle custody | Each suite hashes and returns its canonical oracle buffer, then appends that same buffer to the generated Lean source. The historical resolver is unchanged. New manifests and receipt editions preserve prior bytes. | canonical_oracle_selection_has_no_historical_fallback in FTC, dyadic and score: canonical only, different shadow, canonical missing, canonical changed. Fresh gated executions recorded separately. |
| F-02 ACCEPT_AND_FIX P2 Connections runtime | Standalone reader renders labeled incoming/outgoing peer links directly and folds raw records. | Real Chromium selects Connections and follows outgoing/incoming peers at desktop and phone widths. Actual old renderer produces ReferenceError. |
| F-03 ACCEPT_AND_FIX P2 repair retry provenance | Plan and validate every transformation before writes; seal bounded preimages/postimages in a recovery journal; publish ledger after every output matches. | Missing later destination leaves all live inputs untouched. Interrupted/rewound/corrupted retries preserve original bindings or refuse publication. |
| F-04 ACCEPT_AND_FIX P2 cited revision | Require immutable cited commit; check current and cited blob digests plus strict integer spans at both. | Old two-commit mismatch is accepted by old loader and rejected by current loader; valid historical citations survive. |

The combined Python and browser regression run passed 53 tests.
The required offline Rust workspace build passed, with existing warnings.
The complete reader was also built from the source commit and exercised
on localhost for all three pilot claims at 1280 and 390 pixels.

The fresh current/v3 F2 receipts bind execution to source commit
7643d20c03365a55259b8b4e74807eb632611f2f. Each suite ran six tests, with zero
failures, errors or skips: eighteen test executions in total.

| Suite | Node | Bound files | Receipt SHA-256 |
| --- | --- | --- | --- |
| fundamental_calculus | DER-9702 | 37 | 41947855afaf54b54deb0671e5b6a14030b261b0a9fb63524023c3c248dcc889 |
| dyadic_schedules | DER-9703 | 38 | 190b0f0da0d419cb056e6b844e0c9ee34fe09bef320f08c68789b31e3e396912 |
| score_bounds | DER-9705 | 44 | 91d17f8f2e3510f6865be7c933fbf8d9d8d1a92542be93ac91827cbda0d169e5 |

The new oracle-selection regression runs all four requested cases in each
suite and checks raw CRLF preservation. The native old-source probe reproduced
the original defect in all three suites while all 62 original bound files
remained unchanged. This is a custody counterexample, not a historical
mathematical failure.

The FTC replay compared 787 exact Lean/Rust rows and rejected 20 corruptions.
All three mutation tests passed with their gate enabled; the registered
source-variant counts are 15 FTC, 18 dyadic and 18 score. The recorder's
12 focused library tests and the DAG gate's 20 focused tests also passed.
Tool versions were Lean 4.33.0 and rustc 1.99.0. No Lean source changed and no
full Lake build was required for this repair.

The first score-bounds attempt exited 101 before running any tests because
Windows locked the Cargo-target recorder executable. Its original FAIL
receipt is retained under current/v3/attempts. The successful retry used a
byte-identical recorder copy outside the target directory. Both attempts
and raw-log hashes are recorded in the control receipt; the failed attempt
is not attached as passing node evidence.

The code, fixture and manifest inputs are recorded in
[the repair control record](../../dag/v2/receipts/pr709_review_repair_controls_2026_11_30.json).
The three active node artifacts now point to the successful current/v3
receipts through
[the second immutable replacement ledger](../../dag/v2/receipts/receipt_binding_updates_v2.json).

Original source manifests, previous current/v2 execution receipts,
the original path-repair ledger and the first receipt-update ledger remain
unchanged. No historical evidence is rewritten. Renewed execution receipts
do not supply human review, a real host or completion of OWE-204.

Paper ingestion and embedding backfill remain paused.
The PR remains open and unmerged.

The final committed edition must be streamed directly into the default local
PostgreSQL store with the command below. No intermediate JSONL or SQLite
snapshot is part of this workflow.

```powershell
python apps/codex_search/atlas/omega_memory.py sync-dag --revision HEAD
```

Readback checks cover the three pilot packets, current F2 card bindings,
all stored receipt bodies, eight source correspondence reviews, prior query
editions, idempotent repeat publication and unchanged paper-library counts.
The native full-store check passed all nine checks with zero failures in
migrated-baseline mode. Strict edge-term approval and legacy warnings
retain their recorded status. The earlier
CircleCI diagnosis remains an account-credit scheduling failure; only
fresh job responses can establish the pushed head's hosted status.
