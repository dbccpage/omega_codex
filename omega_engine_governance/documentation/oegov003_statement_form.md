# OEGOV003: submit attributed council statements in the browser

AuthorityEffect: None.

Base: `931a06b5c63ee3cd01530fef27924b96f1de6fbf` (merged PR #771).

The decision page now submits a host-prepared signed EVIDENCE, QUESTION,
OPPOSITION or REPLY command through the existing statement endpoint. The
operator supplies a fresh operator credential and the complete thirteen-field
JSON command. This page has no signer, signing key, grant issuer or provider
call. The service owns HMAC verification and current grant admission. The
statement ledger retains configured authentication at admission, not legal
identity verification, evidence truth or present grant validity.

## Input and retry custody

The parser consumes the complete flat JSON object, including whole string
values. Apparent field syntax inside signed text remains literal. Duplicate
names, including escaped duplicates, unknown fields, containers, coercions and
noncanonical revision number tokens refuse dispatch. Both nullable fields must
be present. Decoded signed text is preserved exactly, including CRLF, CR and
non-BMP characters; no text normalization or browser signing occurs. Input is
limited to 65,536 UTF-8 bytes and text to 8,192 bytes; invalid Unicode refuses.

Fresh commands require the loaded session and context, a known roster seat,
the current safe integer storage revision, an active meeting and space in the
256-entry statement ledger. Observers and recused seats may speak without
voting. EVIDENCE requires a digest; REPLY names an earlier retained request.
History validation requires contiguous sequence, unique requests, increasing
admission revisions and backward replies. Digest fields are shape-checked;
this page does not recompute their hashes or authenticate stored signatures.

An exact thirteen-field historical match is evaluated before fresh-write
status, capacity and successor-revision gates. It remains retryable after
closure, at ledger capacity or at the largest safe browser revision. Unsafe
browser revisions disable submission; the service's integer range is wider.

After the first send, the serialized command stays pinned in memory even if
controls are changed by script. Network, JSON, refusal and unmatched-response
paths retain that body for a fresh-credential retry. Each credential is cleared
before parsing or sending. No credential or command enters persistent browser
storage. A new meeting read invalidates delayed fetch and JSON completions.

## Confirmation

HTTP 200 must return the same source session, frozen context, topic and motion,
with an exact matching signed statement and the original history prefix. Old
public ballot summaries must remain present by seat identity. An already
terminal source must retain its status, outcome, ballots and terminal receipt.
A response to an active source may legitimately include later statements,
votes and closure. Public ballot summaries are checked against the frozen
weights with the existing exact rational standard-policy arithmetic: strict
quorum and strict affirmative majority, abstentions participating, recusals
retaining the electorate denominator. This catches impossible reported
outcomes without claiming signature or receipt-hash verification.

Statements remain outside the existing decision receipt and native fixture
input. This browser slice adds no attendance, vote, quorum, authority or
execution effect. Procedure, motion revision, appeal routing and the remaining
OEGOV epics are not completed by this change.

## Targeted verification

The real binder initially had no statement submit handler. The independent
new test failed before implementation (one failed, 77.4586 ms).

```text
node --test omega_engine_governance/tests/frontend/council_statement_form.test.cjs
```

All 26 new browser tests passed (356.1037 ms) without correcting fixtures or
oracles after the run. They drive the real binder with independently prepared
context, signed command and retained-record fixtures. Coverage includes all
four kinds, literal JSON-looking text, exact UTF-8 boundaries, malformed
history, backward replies, every signed acknowledgement field, changed old
history and ballots, advanced terminal responses, terminal receipt custody,
historical capacity/revision retries, pinned uncertain requests, stale fetch
and JSON completion, literal DOM sinks and no persistent credential storage.
These are DOM and transport harness results; no backend, native, live provider
or full canonical CI run is claimed.

Both independent Codex reviewers identified the same outcome-consistency gap:
shape-valid responses could claim closure with incompatible public ballots.
Three new negative controls failed on those responses while an exact-fraction
positive passed (three failed, one passed, 165.2913 ms). The shared existing
review arithmetic now returns the full standard-policy outcome, which the
statement form compares to the reported outcome. Its existing support-only
interface delegates to that same calculation.

```text
node --test omega_engine_governance/tests/frontend/council_statement_form.test.cjs omega_engine_governance/tests/frontend/council_action_review_form.test.cjs
```

The repaired final source passed all 30 statement cases and 56 existing action
review cases in that targeted run (86 passed, 699.7391 ms). Before the outcome
repair, the adjacent decision-view and statement-display files also passed
(87 passed, 206.8352 ms).

A memory-only module-loader mutation omitted signed-text equality from the
actual statement comparison. The unchanged acknowledgement control then
rendered substituted text and failed (one failed, 115.7653 ms). A fresh process
using the unmodified module passed the same control (109.2913 ms). The loader
did not write production files. Final JavaScript SHA-256:
`25040d9e23a654e27f98413a49cebfc9274216b9fa1ecad55558c90886337e97`.
JavaScript syntax and `git diff --check` passed.
Both independent Codex reviewers re-read the final source, controls and this
note and reported no remaining actionable findings.
