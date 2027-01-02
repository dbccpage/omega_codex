# OEGOV003: configured meeting creation

AuthorityEffect: None.

An authenticated operator can now create a durable meeting through the governance
API or `/decisions.html`, selecting a host-owned council profile. The existing
decision workflow and SQLite store persist the frozen electorate, policy, motion
digest and exact motion text before any ballot arrives. This is part of the
public meeting runtime; it does not complete OEGOV003.

## Host configuration

Add an immutable tuple of `CouncilProfile` objects to `DecisionApiConfig.profiles`.
The default empty tuple preserves existing hosts and refuses configured creation.
Each profile names `profile_id`, `council_id`, `roster_revision`, a tuple of existing
`CouncilSeat` objects, `contract_digest`, and the existing `standard-proposal-v1`
policy. Duplicate profile IDs and invalid electorates refuse at configuration.
Profiles contain no credentials. The authenticated catalog exposes their exact
seat weights, roles, recusals, policy and contract digest.

The operator credential controls all sessions in this app, as documented in the
[decision HTTP boundary](oegov003_decision_http.md). Creating a meeting does not
issue seat grants. The host can derive its intended context before creation with
`profile.context_for(motion_id, motion_revision, motion_text, evidence_digest)`
and provision grants scoped to that context and session ID. Hosts must preserve
their expiry and revocation state when loading configuration. A created session
without appropriate grants remains readable but cannot admit votes.

## HTTP contract

Both routes require `Authorization: Bearer <operator token>` and authenticate
before parsing or opening storage. Successful and handled error responses use
`Cache-Control: no-store`.

- `GET /api/councils/meetings/profiles` returns `profiles` and
  `authority_effect: "None"`. Each profile includes `profile_digest`, a versioned
  canonical digest of its full configuration.
- `POST /api/councils/meetings/configured` requires exactly `profile_id`,
  `profile_digest`, `session_id`, `topic`, `motion_id`, `motion_revision`,
  `motion_text`, and `evidence_digest`. On success it returns 201 with the usual
  decision view, now including `motion_text`.

The expected profile digest prevents silently starting under a changed roster
or contract. Unknown and stale profiles refuse with 409 `COUNCIL_PROFILE_NOT_FOUND`
or `COUNCIL_PROFILE_CHANGED` before opening storage. Requests cannot supply seats,
policy, contract overrides, grants, signatures or outcomes. The evidence digest
is a bound operator-supplied reference; creation does not retrieve or verify its
source. A profile's declared contract digest is also host-supplied metadata, not
evidence that a contract compiler ran.

Motion revision must be an integer at least one. The nonblank title is at most
1,024 characters; motion text is nonblank valid UTF-8 text at most 65,536 characters.
The motion is hashed and stored exactly as received: whitespace, Unicode form and
line endings are not normalized by the server. Browser textarea controls can
normalize line endings during input; use the API when preserving imported CRLF
bytes matters. The browser sends the textarea value without trimming it.

Creation uses the workflow's existing write transaction and duplicate guard.
A repeated session ID returns 409 `SESSION_ALREADY_EXISTS` without replacing an
active or terminal session. After an uncertain response, GET that ID and compare
the stored context and motion before taking further action. Creation retries do
not automatically become success. Existing sessions keep their frozen snapshot
when the host catalog changes or removes a profile.

## Persistence and scope

`motion_text` is an additive nullable column in `council_sessions`. Present text
must match the frozen motion digest on save and reload; inconsistent stored text
returns sanitized 500 `INVALID_STORED_MOTION`. Historical nulls remain explicitly
unknown, without reconstructing content from a title or decree. Null deletion by
a database writer cannot be distinguished from historical absence; trusted storage
remains an assumption. Old writers do not know this field. Mixed-version writes
are unsupported; stop old writers before upgrading. Reads and new transactions
continue to use the existing SQLite unit of work, including its existing startup
contention limitations.

The public create/reopen/vote/finalize test uses real SQLite and independently
signed deterministic test ballots. It forbids advisory provider dispatch. It is
bounded local evidence, not a live multi-agent meeting or external authority
admission. Agenda changes, attendance records, assignments, appeals, native
consumer verification, and measured enforcement remain separate work.

## Targeted local evidence

The missing-route baseline failed with 404 instead of the intended typed refusal.
The final configured-start file and existing SQLite repository file passed 35
tests together. Existing decision-input and HTTP regressions also passed in the
targeted development batch. The browser script passed 19 DOM/transport tests;
four response-order controls failed before repairing the shared display race.
These are script tests, not browser-layout verification.

An in-memory mutation disabled only the profile-digest comparison: the stale
profile control failed by accepting creation with 201. A new unmodified process
passed the same control; source bytes were unchanged throughout. Independent
Codex review also tested exact-base schema migration and concurrent creation:
one winner persisted, a competing request encountered the inherited SQLite
startup contention, and its retry refused the duplicate without changing state.
After syncing to `d482abc71ef4697f9dd857be8e16d925fc41e1a6`, the real-app
create/reopen/vote/finalize smoke passed again. Changed-file lint and diff checks
passed. No full canonical CI, hosted checks, or live provider run was performed.
