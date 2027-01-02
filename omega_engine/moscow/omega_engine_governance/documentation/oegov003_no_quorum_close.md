# Closing without ballot quorum

AuthorityEffect: None.

A configured meeting can now close without a decision when its recorded ballots
do not reach the frozen `standard-proposal-v1` quorum. The exact motion remains
unfinished. This supplies the quorum-failure closure case required by OEGOV003;
it does not claim formal council adjournment or completed canonical minutes.

## Operator command and frozen evidence

The existing authenticated operator may issue
`POST /api/councils/meetings/{session_id}/no-quorum`, also exposed as
`/no-quorum?session_id=...`, with exactly:

```json
{
  "context_digest": "<frozen context SHA256>",
  "motion_text": "<exact motion text>",
  "request_id": "<caller retry identifier>"
}
```

The first close reconstructs the recorded decision, checks the supplied context
and exact motion, and verifies every retained ballot against current host
grants. Only `NO_QUORUM` closes. Zero ballots are allowed; a revoked or expired
retained ballot refuses instead of being silently dropped. A supported or
rejected vote with quorum refuses with `NO_QUORUM_REQUIRED`. Reported attendance
does not change this ballot-based predicate.

This is a new explicit operator capability over the configured proposal, using
the existing bearer boundary. It neither authenticates a chair nor establishes
proper parliamentary procedure. No Blackrod ratification audit, decree,
rejection ruling, action authorization, continuation or provider call is made.
The operator's choice to stop an unfinished meeting is distinct from its ballot
outcome, which remains `NO_QUORUM`.

The durable status is `CLOSED_NO_QUORUM`. The existing decision view includes
`no_quorum_close.receipt_digest`, with null decree and rejection. The retained
context and motion identify the unfinished item. Existing ballots, dissent,
observations and attendance remain available after restart. Historical records
whose exact motion text is missing may close through the API with matching
supplied text; their stored text remains unknown.

The browser offers **Close without a decision** after opening or creating an
active `NO_QUORUM` meeting with known exact motion text. It sends that loaded
motion and context, requires an operator credential and retry ID, and clears the
credential after use. The retrieved terminal view identifies the unfinished
motion and ballot quorum failure separately from an active meeting currently
lacking quorum.

## Persistence, retries and limits

The existing `finalization_request_json` column stores
`oegov-finalization-request-v3` with kind `CLOSE_NO_QUORUM`, request ID, command
digest and decision receipt digest. The corresponding v3 command binds its
kind, session, context, motion digest, retry ID and receipt. Approval/veto v1 and
rejection v2 identities remain unchanged.

Loading or saving this terminal state requires matching typed metadata,
reconstructed `NO_QUORUM` evidence and receipt, matching council/session scope,
and absent decree/veto reason. Missing, inconsistent, duplicate-key or
transplanted records refuse. These structural checks assume trusted local
storage; they do not authenticate a coherent rewrite of all stored evidence.

The unit of work serializes first closure and saves through the storage revision
comparison. The response publishes the new revision only after commit. A failed
transaction preserves the previous state and consumes no durable retry ID.
An exact terminal retry returns the historical result without grant
reauthentication, audit, save or revision increment. Changed text or context
under the same key conflicts; another key or terminal operation refuses.
Operator authentication still precedes every HTTP request.

Fresh votes, observations, attendance reports, vetoes or finalizations cannot
reopen the closed meeting. Existing exact observation and attendance retries
remain read-only. The approval verification endpoint refuses this state; its
receipt cannot authorize an effect. An appeal or resumed motion still requires
a separate linked proceeding, which this slice does not implement.

## Targeted evidence

Executed on 2026-10-11 against base
`f7b1af7d4b046d019f947f3b9218481856f5881e`, using Python 3.12.10 and
`py -3.12 -m pytest -o addopts= -q` with external scratch `--basetemp`
directories. `tests/integration/test_council_no_quorum_close.py` passed all 32
cases, exit 0. Before the API was implemented, its zero-ballot public-route
control failed with HTTP 404 at that base, exit 1.

The new controls independently hash literal v3 command and decision payloads,
exercise zero and insufficient votes, reject supported/rejected outcomes,
recheck retained ballot grants/proofs, preserve historical keyed results,
refuse conflicting keys and terminal mutation, and check rollback, corruption,
transplanted metadata, operator authentication and restart.

Six selected adjacent cases passed, exit 0: the parameterized keyed terminal
reopen control in `test_council_finalization_retries.py`, and the historical
terminal retry and approval/audit-veto separation controls in
`test_council_rejected_finalization.py`. Their full files were not rerun.

`node --test omega_engine_governance/tests/frontend/council_decisions.test.cjs`
passed 37 cases under Node 25.3.0, exit 0, after the nine new controls failed
against the old client while its 28 existing cases passed. These are browser
logic unit tests, not a live browser or deployed-service rehearsal. Independent
review additionally caught the existing flex layout overriding HTML `hidden`;
the scoped `#no-quorum-form[hidden]` rule now hides ineligible controls. The
reviewer verified the CSS fix by source inspection.

An in-memory mutation substituted a no-op grant authenticator at the workflow's
canonical verifier call. The revoked-ballot first-close control then received
HTTP 200 instead of the required HTTP 403 and failed, exit 1. Workflow source
bytes remained unchanged (SHA-256
`516d7cc8e625b156341425b9a379dfac350882adda6f2b52aaff6516ad71915b`).
A fresh normal process passed the same control, exit 0.

Scoped Ruff 0.14.13 `F,I,C901` at complexity limit 10 and `git diff --check`
passed. Independent Codex backend/API and full-slice reviews have no remaining
actionable findings. No full canonical CI, hosted check dispatch, native build
or provider run was used.
