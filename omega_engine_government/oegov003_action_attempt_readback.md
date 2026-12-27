# OEGOV003: source-bound downstream attempt observations

AuthorityEffect: None.

Base: `3158e0acad039f98ae25456b3df5a24fd052a890`.

A retained, accepted follow-up action can now capture an existing queued-halt
incident and a new read of the owning OEOS task store. The council record retains
the exact incident, task observation and derived result after restart. This
records a historical association; the capture operation never dispatches,
reconciles or finishes a halt incident, and does not close the action.

## Bind the downstream request before signing

An arbitrary genuine cancellation cannot be attached by supplying its incident
ID. The downstream request's signed `evidence_digest` must equal `sha256:` plus
the SHA-256 of the following council canonical JSON: sorted compact keys,
ASCII-escaped values, UTF-8 bytes.

```text
{
  "schema": "oegov-action-attempt-binding-v1",
  "session_id": <retained session>,
  "context_digest": <frozen context digest>,
  "source_receipt_digest": <resolved decision receipt>,
  "action_id": <retained action>,
  "proposal_command_digest": <exact proposal digest>,
  "owner_response_digest": <retained ACCEPT response digest>,
  "attempt_id": <stable attempt identifier>,
  "queued_halt_request": <request.signing_payload() without evidence_digest>
}
```

The last object includes the precise request/incident IDs, principal, action,
task/version/envelope, mandate digest and expiry. Excluding evidence and signature
avoids a digest cycle. The host computes this binding before signing the existing
queued-halt request. `action_attempt_binding_payload` exposes the source object;
it is not an authorization function. The downstream principal must equal the
configured principal in the retained ACCEPT response. Principal equality proves
neither human identity nor that acceptance was durably recorded before the
external effect. This slice does not issue a predispatch council intent.

The existing halt workflow still owns mandate/signature/expiry validation, intent
and effect admission. No council proposal or accepted assignment replaces that
authority. Capture validates historical structures and source bindings; it does
not reauthenticate expired downstream keys or renew a mandate.

## Capture and recover

`POST /api/councils/meetings/{session_id}/action-attempts` and its query alias
accept strict fields `request_id`, `expected_storage_revision`, `context_digest`,
`action_id`, `attempt_id`, `proposal_command_digest`, `owner_response_digest`,
`downstream_request_id`, `downstream_request_digest` and
`expected_incident_revision`. The downstream digest uses its existing `sha256:`
prefix; council digests are 64 lowercase hexadecimal characters. All revisions
are positive exact integers within the SQLite bound. Caller status, result or
evidence payload fields are forbidden.

The host configures `DecisionApiConfig.action_attempt_reader` with a read-only
incident getter (the existing `SqliteQueuedHaltIncidentStore` is supported) and
`action_attempt_readback` with the owning `OeosTaskReadback`. Both default absent.
Fresh capture without either dependency returns `ACTION_ATTEMPT_SOURCE_UNAVAILABLE`;
read failures return a typed unavailable result without fabricating an observation.
The operator bearer is checked before body parsing or storage access.

The workflow checks the session and request identity, exits that unit of work,
reads the exact requested incident revision and then the owning task store. It
reloads the session and repeats source/replay/revision checks before a CAS save.
Reading outside the meeting transaction avoids opening a competing governance
writer connection inside it. A concurrent meeting change refuses the capture;
no effect needs compensation because capture has no effect port.

Fresh readback must match task, envelope, expected version, repository, pinned
head and policy, and preserve the original queued prefix. Only the actual
request-bound cancellation event, recomputed by `observed_cancellation_matches`,
derives `OBSERVED_QUEUED_CANCELLATION`. Other matching-scope observations derive
`UNCONFIRMED`. Wrong scope or prefix refuses. The retained incident's separate
`REQUESTED`, `UNKNOWN`, `REFUSED` or `OBSERVED_APPLIED` status is preserved:
its label cannot manufacture a newly observed effect. Fresh means a read made
for this capture; no sensor-age policy or guarantee of state at later commit is
introduced here.

Each observation is immutable. Repeated captures may share an attempt ID only
with the same source and signed downstream request; a later incident revision
or observation appends another entry. At most 128 entries are retained per
meeting. Exact request replay returns current institutional history without
reopening either downstream source. Changed-key reuse, changed attempt identity,
stale storage revision and invalid retained history refuse before a write.

The additive nullable `action_attempts_json` column uses schema
`oegov-action-attempts-v1` with session/context and entries. Each command digest
binds schema `oegov-action-attempt-command-v1`, session/context, local request ID,
expected storage revision and every flat command field. Each record digest binds
schema `oegov-action-attempt-record-v1`, session/context and its entire payload
except `record_digest`, including both exact snapshots and the derived result.
Load/save checks ordering, unique local request IDs, stable attempt identities,
source-before-capture revisions, all digests and recomputed observations. The
original proposal, owner response, decision, votes and decree are unchanged.

NULL remains a compatible no-history value. Structural validation cannot prove
wholesale deletion or resist an administrator replacing an entire consistent
history; the configured databases remain trusted storage, without an external
witness. Historical retrieval does not claim that a retained snapshot is current.

The meeting view includes `action_attempts` with configured-readback provenance
and renders raw evidence as text. Each proposal's execution field reflects its
latest capture, or remains `NOT_REQUESTED` without one. Browser proposal/owner
retries accept those later observations when their source bindings match. Browser
checks are shape/binding checks, not independent hash, signature or owning-store
verification. Status remains `PROPOSED`, review is `NOT_RECORDED`, and a queued
cancellation never proves arbitrary work was fulfilled. Actual council review,
predispatch council intent and broader action adapters remain required work.

## Targeted verification

The independent accepted-action HTTP fixture first returned 404 for the missing
capture route (Python 3.12.10 / pytest 8.3.5, one failed). Its initial downstream
IDs were placeholders to witness route absence; final acceptance uses real
signed queued-halt execution and independent owning-store readback.

The new browser file initially produced three failures (missing evidence view
and disabled historical owner replay) and one passing refusal control. With the
view changes, that file and the two adjacent form files passed 39 cases:

```text
node --test omega_engine_governance/tests/frontend/council_action_attempts.test.cjs omega_engine_governance/tests/frontend/council_action_owner_response_form.test.cjs omega_engine_governance/tests/frontend/council_action_proposal_form.test.cjs
```

Independent review found that a retained attempt's binding helper revalidated
all proposal/owner history at the old storage revision during a later save. The
public capture-then-new-proposal-then-new-owner regression reproduced the failure
(`INVALID_ACTION_ATTEMPT_HISTORY`, one failed). The internal binding calculation
now uses the source validation already performed with the provisional save
revision; the public host helper still validates current history. Hash material
did not change. The regression passed in the final targeted file.

The integration file ran 44 cases: 43 passed and the rollback case failed because
its test expected a raw SQLite exception instead of the existing HTTP 503. The
test now asserts `DECISION_STORAGE_UNAVAILABLE`, unchanged snapshots and healthy
retry. Its exact node passed on rerun, without repeating unchanged tests:

```text
py -3.12 -m pytest omega_engine_governance/tests/integration/test_council_action_attempts.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-action-attempt-green-20261011 --tb=short
py -3.12 -m pytest omega_engine_governance/tests/integration/test_council_action_attempts.py::test_failed_postwrite_rolls_back_only_annotation_and_allows_exact_retry -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-action-attempt-rollback-green-20261011 --tb=short
```

The fixtures create a real signed halt, queued cancellation and owning-store
readback, with the incident in the same governance database as the accepted
action. Literal independent canonical hashes check source binding, command and
record bytes. Controls cover pending/refused incidents, unchanged task/queue and
unrelated task, later observation without incident reconciliation, missing or
declined acceptance, foreign source/principal, exact incident pins, unavailable
ports, disconnected scope/prefix, concurrent revision changes, rollback, canonical
redigested corruption, migration and historical replay without current sources.

The scratch driver `action-attempt-readback-mutation.py` bypassed the actual
fresh-effect classifier in `_observed_result`, without changing source files.
`test_pending_or_refused_incident_is_unconfirmed_and_never_reconciled[REQUESTED]`
failed: the response claimed `OBSERVED_QUEUED_CANCELLATION` for the still-queued
task instead of `UNCONFIRMED` (exit 1). That exact node then passed in a fresh
unmodified process (one passed, exit 0):

```text
py -3.12 -m pytest "omega_engine_governance/tests/integration/test_council_action_attempts.py::test_pending_or_refused_incident_is_unconfirmed_and_never_reconciled[REQUESTED]" -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-action-attempt-mutation-recovery-20261011 --tb=short
```

The domain source SHA-256 stayed
`94d0fffbbda3b88a8b5e43b4fd9cb4a4f6af7cf519b5aa051dc71f85861b0d10`.
Scoped Ruff F/I/C901 checks passed; the existing UOW migration file used F/I only
because its inherited complexity is outside this slice. One Codex reviewer
inspected the complete production/test change; the domain/storage author reviewed
the workflow/API/browser and tests they did not author. The revision finding was
fixed and no actionable findings remain. No full canonical CI, hosted dispatch
or live provider run was performed.
