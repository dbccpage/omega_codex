# OEGOV003: carry attributed statements into native fixture input

AuthorityEffect: None.

Base: `0716e2b238eb7ab942f50d24cd9b5ad646826109` (merged PR #772).

The public fixture-observation route previously omitted the newly retained
authenticated statement ledger. A council's signed opposition could therefore
be present in its durable record but absent from the input sent to the native
governing-councils fixture. New captures use `oegov-fixture-input-v2`, adding the
complete statement ledger and its admission-provenance labels to the existing
motion, evidence, ballot, observation and reported-attendance snapshot.

The native adapter already carries the entire selected snapshot into the
governing-councils specialization. Its retained summary, input hash and native
receipt therefore bind the supplied statement records, including exact signed
text, signatures, citation/reply references, sequences and admission revisions.
No native source change or new runner is needed. These remain supplied inputs;
scripted fixture dialogue is not a conclusion derived from the statements.

## Versioning and continuity

Historical v1 input keeps its original exact field set and bytes. The missing
statement field means statement coverage is unknown, even if the meeting now
has statements; reads and retries do not rewrite old snapshots. New v2 input
always includes the statement field, including an explicit empty ledger. The
existing command, record and storage-envelope versions remain unchanged:
their input digest already binds the complete versioned input.

V2 input validation uses the same domain record parser and history validator
as statement storage. It checks exact record and signed-command fields,
digests, session/context/seat scope, contiguous sequence, unique requests,
increasing admission revisions before capture, backward replies and exact
provenance labels. This checks retained integrity without reauthenticating
historical HMAC grants or verifying the truth of cited evidence.

On save, reopen and retry, each v2 input must equal the complete actual
statement prefix admitted before its capture revision. Comparison includes
the whole record and metadata through canonical, type-sensitive bytes. Later
statements remain admissible and do not rewrite earlier captures. The full
current statement ledger is validated at the store's current or provisional
successor revision; the prefix comparison alone uses the earlier cutoff.
SQLite now decodes statements before this cross-ledger fixture validation.

The existing input bound remains 262,144 canonical bytes. Statements count
toward that limit; overflow refuses before native dispatch, without truncation.
The existing source compare-and-swap and recapture check still govern admission
after native execution. Committed exact retries retain their old result without
a runner or current statement grant. Mixed v1/v2 fixture histories preserve
their original prior-fixture references and raw artifacts.
Once a retained history reaches v2, a later v1 capture is refused: the current
builder always emits v2, and the former v1 reader could not read v2 history to
append another capture. This prevents a later entry from dropping statement
coverage. It does not authenticate a historical migration date or detect a
coordinated replacement of an entire trusted database history with v1 records.

The council vote receipt remains unchanged and does not yet bind statement
history. Fixture admission grants no council vote, attendance, execution,
promotion or live-provider authority. Procedure, motion amendments, appeals,
the decision-envelope consumer and other OEGOV epics remain separate work.

## Targeted verification

The initial new public-route test admitted a real signed opposition through
the statement endpoint and executed the pinned native fixture. HTTP 200
returned a snapshot without statements; the independent full-ledger assertion
failed (one failed, 18.02 s). This was an actual omission after native execution.

The existing local native executable was reused, SHA-256
`fa456585069e3866824257b2fb5e332c4985371c576ed7f65793846879467505`.
Its build receipt records Cargo/Rust 1.98.0 and source
`af813b4f4388a1073d3a0064e0fce714512ff310`. The binary hash was freshly checked,
and the Rust tree has no changes between that source and this slice's base.
No new native build or live provider run is claimed.

The directly affected statement integration file and existing public/native
fixture continuity test passed together (60 passed, 19.78 s), using Python
3.12.10, pytest 8.3.5, `-q -o addopts= --tb=short` and an owned external
`--basetemp`. The existing input oracle now explicitly expects v2 plus the
selected statement history; independent literal v1 compatibility is checked
by the new slice tests.

The new `test_council_statement_fixture_input.py` initially passed all seven
cases (7.26 s). They use real authenticated statement admission, SQLite and the
existing native adapter: complete input/raw-summary equality, explicit empty
history, later statement and capture with terminal offline replay, literal v1
input preservation, independently valid native omission/subset/changed-dissent
records spliced against the actual source ledger, standalone v2 semantic
refusals and over-limit refusal before dispatch. The later-statement test also
exercises a provisional in-memory save with a real retained fixture.

Migration review identified that a later v1 capture could regress coverage
after v2. An actual native v2 record followed by a valid native v1 record with
the correct prior-fixture links was accepted by GET instead of refusing (one
failed, 3.16 s). After adding the monotone schema guard, that negative control
and an expanded genuine v1-to-v2 migration control passed together (two passed,
3.75 s). The final file has eight cases with passing executions across these
runs; this is not a claim of one combined eight-case run.

A memory-only mutation bypassed the owning `_validate_record_scope` statement
prefix comparison. A replacement native record with its own valid input and
artifact hashes but omitted statements was then accepted by the public read;
the unchanged negative control failed (one failed, 2.90 s). A fresh unmodified
process passed that same omission/subset/replacement case (one passed, 3.57 s).
Production bytes remained identical, `fixture_observation.py` SHA-256
`2d3da9caf80044b1b2e2d2ca86a089f596edddb931f9500dc7f79e5c7dbb59c8`.

Scoped Ruff F/I/C901 checks at complexity limit 10 and `git diff --check`
passed. No full canonical CI, hosted dispatch or live/paid provider run was
performed.
Two independent Codex reviewers re-read the final source, migration controls
and evidence note and reported no remaining actionable findings.
