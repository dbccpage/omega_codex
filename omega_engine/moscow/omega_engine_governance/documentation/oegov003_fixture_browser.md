# OEGOV003: fixture execution and retrieval in the council page

AuthorityEffect: None.

Base: `e9158ecad5a34b1df65c4a688c5a9b082b218bab` (persisted native fixture observations).

The existing recorded-decisions page can request a scripted fixture for a loaded
active meeting and display its retained output. The form binds the session,
context and storage revision from the opened record. The operator supplies a
request ID, exact evidence text and fresh credential. The existing authenticated
API checks the evidence against the frozen digest and executes only its
host-configured native fixture runner. No provider/model or output-path control
is exposed.

The form requires a known motion, a positive safely representable integer
revision, a canonical context digest and fewer than eight retained fixtures.
Evidence is bounded to 65,536 UTF-8 bytes; malformed surrogate text refuses before
dispatch. An optional original UTF-8 file takes precedence over textarea input.
Its bytes are decoded with fatal UTF-8 validation and BOM retention, so CRLF, CR
and BOM bytes survive submission. Textarea input uses the browser's normalized
LF line endings. Pending or invalid file reads disable dispatch, and late file
reads cannot populate a different opened session. The server remains responsible for exact digest
and revision validation. Terminal, legacy or numerically unsafe records remain
readable but cannot dispatch a new fixture through this form.

The credential is cleared before each request. An unconfirmed response retains
the original request ID, evidence, context and revision in page memory and makes
the text controls read-only. A retry uses that exact body and a fresh credential.
Reopening a session discards that pending page binding and retrieves current
stored state. A successful reply must identify the same session/context/motion
and one retained entry matching all four submitted command fields. Historical
replay may return a session that has advanced or closed since capture.

The fixture form shares the existing display generation guard with meeting
creation, retrieval, closure and resumption. A later display request owns the
page, including when an earlier fixture response or JSON decode finishes late.
Only one fixture request from this form is in flight at a time.

Retained history shows scripted provenance, receipt and input/record/native
hashes, disposition, routing terminal, artifact hashes, the decoded raw novella
and serialized return metadata. Text is assigned through `textContent`, including
markup-like source text. Invalid base64 or UTF-8 novella bytes display an explicit
unavailable message. Missing history is shown as unknown; an empty history is
shown as having no recorded fixture. The API remains the source for the complete
six-artifact byte bundle. This page does not independently recompute its hashes
or native receipt.

Scripted output is separate from council votes, decision receipts and other
event ordering. It neither derives conclusions from the supplied evidence nor
authorizes effects. There is no live-provider mode, deployment or action workflow
in this slice.

## Targeted verification

The initial named frontend test failed on the absent fixture-form submit handler
before implementation (Node v25.3.0, exit 1). The tests execute the production
page functions with an isolated DOM/transport harness; they do not claim browser
automation or a new native execution. The preceding slice supplies the real
native-backed API/storage checks. No full canonical CI or live provider run.

`node --test omega_engine_governance/tests/frontend/council_decisions.test.cjs`
with Node v25.3.0 exercised 83 cases. The final file run had 82 passes and one
test setup failure: it incorrectly expected file selection to populate the
textarea. The corrected case first populates a normalizing textarea double and
then imports the original file; its named rerun passed, exit 0. Every final case
therefore has a passing execution, without claiming a combined 83-pass rerun.
The harness includes the textarea's LF normalization explicitly and verifies
original file BOM/CR/CRLF preservation, invalid UTF-8 and oversized file refusal,
pending and stale file reads, exact retries, and stale transport/JSON responses.

The corrected case used:

```text
node --test --test-name-pattern="fixture file bytes preserve BOM CRLF and CR despite normalized textarea preview" omega_engine_governance/tests/frontend/council_decisions.test.cjs
```

`node --check omega_engine_governance/frontend/web_ui/council_decisions.js` and
`git diff --check` returned exit 0. These are syntax/whitespace checks only.

The reviewer-found hidden-form CSS override was repaired using the existing
scoped `display: none` rule. The second review found the textarea line-ending
limitation; the file source above addresses it without normalizing evidence.

The following in-memory mutation replaced the production response command-field
comparison with `false`, leaving source files unchanged:

```text
node --require C:/Users/a343o/.codex/visualizations/2026/10/11/01a12870-b97e-7013-bcc7-bfc551d77299/fixture-web-mutation.cjs --test --test-name-pattern='^fixture success with mismatched evidence is not confirmed$' omega_engine_governance/tests/frontend/council_decisions.test.cjs
```

Node v25.3.0 reported one failure, exit 1: the mutated page rendered the mismatched
novella. A fresh run of the same command without `--require` passed, exit 0.
Production JS SHA-256 before and after the mutation was
`a23bdd86b5e50a763c5955d1c024094978564b73ff8a7c1668da0cfcf9e8291a`.
The altered predicate was
`Object.keys(body).some(name => matches[0].command[name] !== body[name])`.
