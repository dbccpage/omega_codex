# OEGOV003: proposed follow-up work on resolved decisions

AuthorityEffect: None.

Base: `aecf300cb25c6329b8e357b3767731fad2fb7099`.

An operator can retain a proposed follow-up action against a resolved, keyed
council proposal and retrieve it after reopening the governance database. The
existing meeting view displays these records with their source receipt and exact
declared text. This is the first action-memory slice: it does not record owner
consent, create a task, schedule a due condition or request execution.

`POST /api/councils/meetings/{session_id}/action-proposals` and its existing-style
query alias `/api/councils/meetings/action-proposals?session_id=...` accept:

```json
{
  "request_id": "follow-up-request-1",
  "expected_storage_revision": 3,
  "context_digest": "<64 lowercase hex characters>",
  "source_receipt_digest": "<resolved decision receipt digest>",
  "action_id": "follow-up-1",
  "proposed_owner_label": "Human reviewer",
  "description": "Review the retained minority record.",
  "due_condition": "After the cited evidence is available.",
  "execution_scope": "Read and report on the linked evidence only."
}
```

The configured operator bearer credential protects the same meeting boundary.
Unknown fields and wire coercions refuse. All text is nonblank, UTF-8 encodable
and retained without trimming. Byte bounds are 256 for the proposed owner label,
8192 each for description and execution scope, and 4096 for the due condition.
Action and request IDs use the existing strict identifiers. Up to 64 proposals
are retained per session.

The source must have a structurally valid `RESOLVED` state, a keyed
`FinalizationRequest`, a supported frozen decision and its matching decree. Active,
rejected, vetoed, no-quorum and unkeyed legacy resolutions cannot acquire new
proposals through this route. The submitted context and source receipt must match.
This annotation does not reauthenticate old voting credentials: grant expiry or
revocation does not erase historical decision bytes. Source validation is the
existing structural custody check, not fresh authentication or an execution grant.

Each immutable entry records its sequence, request ID, expected storage revision,
source receipt, five declared command fields and a command digest. The digest
covers schema `oegov-action-proposal-command-v1`, session/context/source receipt,
request ID, expected revision and every command field using the existing sorted,
compact, ASCII-escaped canonical JSON representation. The enclosing context pins
the source motion ID, revision and digest. This ledger is outside the original
decision receipt; adding a proposal leaves that receipt, decree, ballots, status,
finalization and other retained histories unchanged.

The existing `council_sessions` row gains nullable `action_proposals_json` with
schema `oegov-action-proposals-v1`. Historical NULL means no proposals were retained;
it does not invent an assignment. Decode/save validates the whole history and its
source bindings. NULL or an empty history cannot distinguish wholesale removal
from an unannotated legacy record; no independent retained marker is added. The
existing local database remains trusted storage, not an externally witnessed
tamper-proof ledger. Store writes use the existing storage-revision compare-and-swap
and unit of work. Exact request replay returns the current view without a write,
even after later proposals or at the limit. Changed request reuse, reused action
IDs and fresh stale revisions refuse. A corrupt source remains invalid on replay.

The public view labels provenance `OPERATOR_RECORDED` and owner identity
`UNVERIFIED`. Every entry derives fixed `status: PROPOSED`,
`acceptance: NOT_RECORDED`, `execution: NOT_REQUESTED` and `authority_effect: None`.
The proposed owner is a supplied label, not an authenticated accepting principal.
Due conditions and execution scopes are text, not timers or capabilities. Future
acceptance, attempts, results, handover and review require their own bounded
commands; existing vote grants are not repurposed as owner consent. No outgoing
action intent is emitted. Browser creation controls remain a subsequent slice;
the existing browser retrieval view renders the retained follow-up fields as text.

## Targeted verification

The real HTTP/SQLite positive case first failed because POST returned 404 before
the route existed (exit 1, Python 3.12.10 / pytest 8.3.5). The final targeted file
passed all 50 cases (exit 0):

```text
py -3.12 -m pytest omega_engine_governance/tests/integration/test_council_action_proposals.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-actions-green-20261011 --tb=short
```

Controls use the real authenticated HTTP adapter and SQLite reopen path, with
independently constructed canonical hashes and exact text. They cover historical
retry, unchanged source fields, wrong source pins, strict scalars and byte limits,
nonresolved sources, post-write rollback, detached stale writers, canonical
corruption, a valid ledger transplanted from another session, nullable migration
and the 64-entry capacity boundary with historical replay. Independent review
caught noncanonical corruption fixtures that masked the intended semantic guards;
those fixtures now use canonical bytes so the deeper predicates are reached.

Three browser rendering cases first failed without the renderer, then passed:

```text
node --test omega_engine_governance/tests/frontend/council_action_proposals.test.cjs
node --test --test-name-pattern="reopens once with a header credential" omega_engine_governance/tests/frontend/council_decisions.test.cjs
```

The second command passed the single adjacent credential-clearing/textContent
case. These Node 25.3.0 checks cover the existing read-side render path; no browser
action-submission form is claimed by this slice.

The decisive mutation replaced the actual SQLite encoder's entries with an empty
list, without changing source files:

```text
py -3.12 C:/Users/a343o/.codex/visualizations/2026/10/11/01a12870-b97e-7013-bcc7-bfc551d77299/action-proposals-mutation.py
```

`test_public_action_proposal_retains_exact_annotation[path]` failed when the
reopened view had no retained entry (exit 1). That exact node passed in a fresh
process with `-q -o addopts= --tb=short` and basetemp
`C:/Users/a343o/AppData/Local/Temp/oegov-action-proposals-mutation-recovery-20261011`
(1 passed, exit 0). The codec source SHA-256 stayed
`f870de88f706f50078b2ad4b6b0fba93cbaa9cd474d7f0f50c60d70ccc21c042`.
One Codex reviewer independently inspected the complete production/test change;
the domain/storage author separately reviewed the workflow, HTTP adapter,
renderer and tests they did not author. No actionable findings remain. Scoped
Ruff and `git diff --check` passed. No full canonical CI, hosted dispatch or paid
provider run was performed.
