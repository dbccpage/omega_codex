# Resuming an unfinished motion in a linked meeting

AuthorityEffect: None.

A meeting closed for insufficient ballot quorum can now be the source of a new
configured meeting. The child retains a reference to that historical closure;
the original row, storage revision, ballots and closure remain unchanged. This
is a bounded resumption procedure, not an appeal, active-motion amendment or
claim that either meeting has action authority.

## Public command and policy

`POST /api/councils/meetings/{source_session_id}/resume`, also available through
`/resume?session_id=...`, requires the operator credential and exactly:

```json
{
  "session_id": "<new child session ID>",
  "request_id": "<resumption retry ID>",
  "profile_id": "<host profile ID>",
  "profile_digest": "<selected host profile SHA256>",
  "source_context_digest": "<closed source context SHA256>",
  "source_receipt_digest": "<closed source decision receipt SHA256>"
}
```

The source must be a valid `CLOSED_NO_QUORUM` record whose context and receipt
match the supplied pins. Its exact motion text must be known. The child inherits
the source topic, exact motion bytes, evidence digest and motion ID, with motion
revision derived as the source revision plus one. Clients cannot substitute
motion text, evidence, revision, seats or policy in this command.

The selected current host profile may update the roster, but must retain the
source council, contract and decision policy. Its digest must match the supplied
selection. The child freezes that profile in a fresh context and starts with no
ballots, observation history, attendance reports, decree or finalization record.
Prior source grant expiry or revocation does not invalidate the historical
closure link; fresh votes in the child require new session/context-scoped grants.

Multiple distinct child IDs may branch from one source. Each has a separate
meeting identity and the source's next local motion revision. No global revision
sequence, unique successor or canonical continuation is claimed. A source cannot
be its own child. Resuming an active, approved, vetoed or rejected session
requires a different procedure and refuses here.

## Retry scope and durable provenance

Request identity is scoped to the new child session ID. Under the existing
serialized unit of work, an existing linked child is checked first. The same
source, pins, profile selection and request ID return that child's current
stored state, HTTP 201, without a write. This remains a historical retry if the
child has since advanced or closed, or the current profile catalog has changed.
It does not recreate a missing source or renew any grant.

Changed reuse of the child's resumption command conflicts. An existing ordinary
session cannot be claimed by a resumption request. A first creation validates
the actual source and current profile before inserting a new child through the
storage revision boundary. Rollback creates no child or durable retry key and
does not alter the source.

The nullable `resumption_json` addition to the existing session row stores a
strict `oegov-resumption-v1` envelope. Its link contains the source session,
context and receipt, selected profile ID/digest, child context digest, request
ID and command digest. The command binds schema `oegov-resumption-command-v1`,
kind `RESUME_NO_QUORUM`, those input pins and the enclosing child ID/context.
Rows with NULL have no retained resumption link. Without a separate origin
marker, NULL does not distinguish an ordinary historical row from a wholly
removed link; this slice does not claim detection of that complete removal.

Decode and save check exact fields/types, IDs and digests, self-reference,
the actual child context, reconstructed profile digest and command binding.
Inconsistent or transplanted metadata refuses. The API exposes the retained
fields as `resumption_link`; this provenance is outside the existing decision
receipt. It is neither a signature nor a seal covering the full institutional
record, and coherent rewrites of trusted local storage remain outside scope.
Retrieval validates the local child link; it does not recursively load ancestors
or freshly attest that every referenced source is available. Opening the source
separately validates that historical record.

## Browser flow

Open the closed source, load and select a compatible host profile above, then
enter a new session ID, request ID and fresh operator credential in **Resume the
unfinished motion**. The page submits the loaded source pins and selected profile
without a manual digest field. It clears the credential and retains the exact
submitted command for an explicit retry after an uncertain response. Reopening
the source starts a new selection. Successful creation displays the child and
its source reference; voting still requires host-provisioned grants.

The controls are hidden for ineligible records, and response ordering shares the
existing display generation guard so an older close/create/read/resume response
cannot replace a newer selected record. Stored motion text and source references
are displayed literally.

## Targeted evidence

Executed on 2026-10-11 against base
`5fdfeaf0f8d45bdfd038f69a7ac1413c1bbf013b`, using Python 3.12.10 and
`py -3.12 -m pytest -o addopts= -q` with external scratch `--basetemp`
directories. The initial 30 cases in `tests/integration/test_council_resumption.py`
passed, exit 0. One subsequently added legacy-column migration control passed
separately: removing the new nullable column then reopening added it without
changing the source record or inventing lineage. Thus all 31 final cases have
passing executions; the full batch was not repeated after that addition.

Before implementation, a real known-motion source was closed without quorum,
then the public resumption route returned HTTP 404 and the control failed,
exit 1. The initial assertion expected HTTP 200; the final creation/replay
contract uses HTTP 201. The baseline witness was the absent route, not a
distinction between successful response codes.

The final controls use independent literal command/link and child vote-receipt
hashes; preserve the source row/revision; test fresh roster and grant scope;
exercise exact retry after child closure, catalog removal and source deletion;
and check conflicting keys, explicit branches, source/profile refusals,
rollback, malformed links and sibling transplantation.

Six selected adjacent cases passed, exit 0: the zero-ballot closure and
historical terminal retry controls in `test_council_no_quorum_close.py`, the
detached stale-write control in `test_council_session_store_concurrency.py`, and
the public start/reopen/vote/finalize control in `test_configured_council_start.py`.
These were named cases, not full-file reruns.

`node --test omega_engine_governance/tests/frontend/council_decisions.test.cjs`
passed 44 cases under Node 25.3.0, exit 0. The seven new controls first failed
against the old client while its 37 existing cases passed. Coverage includes
literal source references, compatible-profile selection, exact transport,
uncertain retry after profile change/removal, advanced-child replay and delayed
responses. These are browser logic unit tests, not a deployed service rehearsal.

An in-memory mutation removed only the source context/receipt comparison in
`CouncilDeliberationWorkflow._resumption_source`. The context-mismatch control
then created a child (HTTP 201) instead of refusing (HTTP 409), exit 1. Workflow
source bytes remained unchanged (SHA-256
`f5d9b112361c52082164a282dbb16e18c4150d16a95677c5c50b03fd24018097`).
A fresh normal process passed that same control, exit 0.

Scoped Ruff 0.14.13 `F,I,C901` at complexity limit 10 and `git diff --check`
passed. The unit-of-work file passed `F,I`; its pre-existing schema-method
complexity of 11 is unchanged. Independent Codex backend/API and full-slice
reviews have no actionable findings. No full canonical CI, hosted check
dispatch, native build or provider run was used.
