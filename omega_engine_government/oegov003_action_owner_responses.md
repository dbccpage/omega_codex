# OEGOV003: scoped owner responses to proposed follow-up work

AuthorityEffect: None.

Base: `d21d85a2d703b9c5c4de0ef917f5ba31487e51ac`.

A host-configured principal can accept or decline one retained action proposal.
The response survives database reopen and appears beside the original proposal.
The original proposal, decision receipt, decree, ballots and event/outbox history
retain their bytes. Acceptance does not dispatch a task or grant execution rights.

`POST /api/councils/meetings/{session_id}/action-owner-responses` and the query
alias `/api/councils/meetings/action-owner-responses?session_id=...` accept the
strict signed schema `oegov-action-owner-response-v1`. Required fields are
`schema`, `session_id`, `context_digest`, `action_id`, `proposal_command_digest`,
`principal_id`, `grant_id`, `expected_storage_revision`, `request_id`, `response`
and `signature`. Response is exactly `ACCEPT` or `DECLINE`; signature and digests
are 64 lowercase hexadecimal characters. Revisions are exact positive integers
within the existing SQLite bound. Unknown fields and coercions refuse.

The existing operator bearer protects the HTTP boundary. Fresh responses also
require the optional host `owner_response_authenticator`; absent configuration
returns a typed 503. `OwnerResponseGrant` assigns one principal to the exact
session, context, action and proposal-command digest with an expiry and a key of
at least 32 bytes. Its sole capability is `RESPOND_ACTION_PROPOSAL`. The host
chooses this mapping; the original proposed-owner label cannot authenticate it.
No public grant mint or reuse of voting grants is introduced.

HMAC-SHA256 covers every signed field except the signature using the existing
sorted, compact, ASCII-escaped canonical JSON. Admission checks scope, expiry,
revocation and signature. The configured authenticator holds its lock through
the workflow's commit or rollback; an overlapping revoke waits until admission
finishes. This orders operations within one authenticator process only. The host
must provision durable configuration and revocations across restarts/processes.
Configured-key possession is not proof of human identity or nonrepudiation.

One immutable response is allowed per action, with at most 64 per meeting. The
response digest covers the complete signed payload, including its signature.
Retained history requires contiguous sequences, unique request/action IDs,
increasing expected revisions, a revision after the proposal was created, and
exact source bindings. The existing storage-revision CAS protects concurrent
writes. Exact signed-command replay validates retained history and returns the
current view without writing or requiring a still-valid grant. Changed request
reuse, another response to the same action, stale fresh revisions and corrupt
retained sources refuse.

The additive nullable `action_owner_responses_json` column stores canonical
schema `oegov-action-owner-responses-v1`, session/context and entries. Legacy NULL
means no response was retained. Structural load validation does not recheck old
HMACs after keys disappear. NULL/empty replacement cannot prove wholesale history
deletion, and a local database editor can replace a whole consistent history:
the database remains trusted storage, without an external witness.

The joined proposal view derives acceptance `NOT_RECORDED`, `ACCEPTED` or
`DECLINED`. A retained response identifies its principal/grant and carries
`verification: CONFIGURED_CREDENTIAL_AT_ADMISSION`,
`legal_identity_verification: UNVERIFIED`, `current_grant_validity: NOT_RECHECKED`
and `authority_effect: None`. Proposal status remains `PROPOSED` and execution
`NOT_REQUESTED`. The browser renders this evidence as text and accepts an exact
proposal retry whose current view now contains a valid owner response. Browser
acknowledgement checks shape and source scope, not the HMAC. Signing and submitting
an owner response currently use the HTTP boundary; this slice adds no browser
signing form or live credential configuration. Attempts, results and handover
remain separate work.

## Targeted verification

The independent real HTTP/SQLite positive case first failed with route 404.
The targeted integration file then ran 53 cases: 52 passed and one failed because
the test expected the wrong code for a session-ID mismatch. Correcting that
expectation to the existing `DECISION_SCOPE_MISMATCH` made that exact node pass.
No production change was needed for this correction.

```text
py -3.12 -m pytest omega_engine_governance/tests/integration/test_council_action_owner_responses.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-owner-response-green-20261011 --tb=short
py -3.12 -m pytest "omega_engine_governance/tests/integration/test_council_action_owner_responses.py::test_signed_wrong_source_or_stale_revision_cannot_mutate_history[session_id-foreign-session-DECISION_SCOPE_MISMATCH]" -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-owner-response-scope-20261011 --tb=short
```

Coverage includes independent HMAC/hash construction, both public route forms,
ACCEPT/DECLINE, SQLite reopen, unchanged proposal/decision fields and outbox, wrong credentials
and scope, exact historical replay after configuration removal/expiry/revocation,
changed retries, rollback, stale writers, canonical semantic corruption,
different-source history transplantation, nullable migration and a commit-pause
test proving process-local revoke ordering through the real unit of work.

Three new browser cases first failed, then passed with the two adjacent proposal
test files: 22 passed total (Node 25.3.0).

```text
node --test omega_engine_governance/tests/frontend/council_action_owner_responses.test.cjs omega_engine_governance/tests/frontend/council_action_proposal_form.test.cjs omega_engine_governance/tests/frontend/council_action_proposals.test.cjs
```

The mutation driver `action-owner-response-mutation.py` in the task scratch
directory bypassed the actual configured authenticator's HMAC predicate in memory.
The named forged-signature HTTP case failed with 200 instead of required 403.
The same node passed in a fresh unmodified process (1 passed, exit 0):

```text
py -3.12 -m pytest "omega_engine_governance/tests/integration/test_council_action_owner_responses.py::test_fresh_response_requires_current_scoped_owner_credential[signature-ACTION_OWNER_RESPONSE_AUTHENTICATION_FAILED]" -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-owner-response-mutation-recovery-20261011 --tb=short
```

The authenticator's source SHA-256 remained
`3a3adea390a10b1559bf7bfeadde023a2b733a2baef3b596b755308bb881508a`.
Scoped Ruff checks passed; the existing unit-of-work file used F/I only because
its inherited schema-migration complexity is outside this slice. No full
canonical CI, hosted dispatch or live provider run was performed.
