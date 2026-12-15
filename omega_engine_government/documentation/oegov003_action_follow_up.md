# OEGOV003: voted follow-up proceedings

AuthorityEffect: None.

Base: `26bcbd8cffa7b8537d7fd015573076f5cf892af0`.

A council can now review an accepted action's retained result evidence and raise
a new follow-up motion. FOLLOW_UP extends the existing action-review ledger.
The separately configured, signed and finalized reviewing decision must vote on
the exact child specification; a prior DEFER or an operator's link alone does
not supply that decision.

## Voted specification and versioned custody

The existing action-review endpoint accepts FOLLOW_UP with a `follow_up` object
containing exactly eight fields: `child_session_id`, `profile_id`,
`profile_digest`, `topic`, `motion_id`, `motion_revision` (exactly 1),
`motion_text`, and `evidence_digest`. The child, source and reviewing session IDs
are distinct. The child uses an admitted host profile of the same council,
contract and standard decision policy. Its roster can differ from the source.
The new motion and evidence are explicit; they are not copied from either the
source motion or the reviewing motion.

The canonical reviewing motion binds all prior source/action/acceptance/attempt
and predecessor fields, disposition, reason and the complete child specification.
Its schema is `oegov-action-review-motion-v2`; the complete ASCII-escaped canonical
text must fit the existing 65,536-character reviewing-motion limit. Preparing
these bytes grants no authority. The reviewing context evidence pin still names
the selected action-attempt record, while the child's new evidence digest is
part of the voted specification.

FOLLOW_UP command and record hash domains are
`oegov-action-review-command-v2` and `oegov-action-review-record-v2`. Its retained
record additionally captures the child's full frozen `child_context`. Rebuilding
the profile from that context must reproduce the voted profile digest. Old CLOSE
and DEFER payloads omit the new optional fields and retain their v1 canonical
bytes and hashes. A mixed ledger uses `oegov-action-reviews-v2`; a ledger containing
only the old dispositions keeps its v1 envelope.

The child has a retained `action_follow_up_link` naming source session/context/
decision, action, review request/record and reviewing decision pins, child context
and the voted specification. Its digest uses `oegov-action-follow-up-link-v1`.
The source record does not contain this link digest, so there is no circular
hash dependency. The nullable `action_follow_up_json` column stores canonical
`oegov-action-follow-up-v1` provenance. Ordinary and legacy sessions have no link.

## Atomic creation and replay

The workflow validates source history and the review command before selecting
the host profile or creating anything. One existing SQLite unit of work appends
the source review and inserts a fresh child through the session-store paired
write. A stale source, child-ID collision or failed write/commit leaves both rows
at their previous committed state. Returned revisions are adopted only after
commit. The child starts at storage revision 1, CONVENED, with empty votes and
histories, no decree and no finalization identity. It needs newly scoped voting
grants. No effect, outbox intent or live-provider call is requested.

The in-memory adapter validates and copies both candidates before checking both
revisions and publishing them under one lock. This is paired in-memory store
atomicity; its null unit of work supplies no separate durable commit/rollback.

The endpoint returns the current source record, including the historical child
creation pins. FOLLOW_UP projects as FOLLOW_UP_RAISED and leaves the action open
for later captures and reviews. It does not close the action or determine the
child's later outcome.

An exact request replay first validates the complete retained source history.
It then verifies the existing child's immutable context and provenance while
allowing later child votes, annotations or closure. It does not reload the old
reviewing session or current profile catalog, reauthenticate historical grants,
or write either row. A missing or mismatched child refuses; replay never repairs
the pair by recreating it. The source must remain available. A changed request
still conflicts before fresh eligibility checks.

The browser displays the child ID and retained provenance without inventing its
current status. Its existing CLOSE/DEFER controls continue to work with mixed
history, including old DEFER retries and later CLOSE decisions. Creating a
FOLLOW_UP through browser controls remains subsequent work; this slice adds the
public operation and compatible retained display.

These are records from trusted configured storage. Local validation does not
prove a privileged administrator never replaced a consistent history or deleted
a nullable link, and child retrieval does not recursively reread its ancestors.
The resulting proceeding has independent votes and no inherited execution
authority. Cross-council routes, appeals and the remaining OEGOV process work are
still open.

## Targeted verification

The independent public scenario created an accepted action, actual queued
cancellation and retained readback, then created, voted and finalized a separate
v2 review motion. FOLLOW_UP submission initially returned 422
INVALID_DECISION_REQUEST (one failed, 3.32s), establishing the missing path.

Browser controls initially failed the mixed-history retry and child-display
assertions (two failed, one malformed-history refusal passed; 90.5346ms). After
compatibility changes, the three focused cases passed (89.7843ms), followed by
the complete affected review-form file: 33 passed (273.2665ms). These browser
fixtures establish DOM/transport behavior only.

The first implemented path/query smoke caught a route binding bug: the handler
treated `_runtime`'s returned store as configuration (two failed, 38 deselected,
4.82s). The handler now reads the authorized host profile catalog from request
state. Three existing CLOSE/DEFER route controls passed after that fix (45
deselected, 3.59s), including both public route spellings.

Independent review also identified that browser history validation did not
reject duplicate follow-up child IDs. The new actual binder control failed
before the repair (86.772ms); the final affected browser file passed all 34
cases (301.8386ms). Both Codex reviewers found no remaining actionable source
issues after the route and duplicate-child fixes.

A targeted in-memory mutation changed the actual SQLite paired-save method to
return a child revision without inserting the child. The public positive
scenario failed at child retrieval with 404 SESSION_NOT_FOUND (2.88s). The same
case passed in a fresh unmodified process (2.28s). Production source bytes stayed
unchanged; the SQLite store SHA-256 was
`7c882b29da1e823f022ed7e50ee7736973e34c25348e8bc8b9a2c1d23c46e304`.

The focused integration file exercised real temporary SQLite, public routes,
signed finalized reviewing decisions, independent hashes, fresh child grants,
advanced source/child replay, profile and voted-field refusals, collisions,
stale writes, failures after each actual write and at commit, unchanged legacy
DEFER bytes, later captures, unconfirmed evidence, canonical and rehashed
corruption, nullable migration and full ASCII motion overflow.

```text
py -3.12 -m pytest omega_engine_governance/tests/integration/test_council_action_follow_ups.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-action-follow-up-green-20261011 --tb=short
```

That run had 41 passes and three memory-fixture failures (26.52s): reconstructing
a pending child from a reopened SQL row introduced legacy zero-count metadata,
so the fresh-child guard correctly refused it. The fixture now captures the
actual pending pair at `save_follow_up` before persistence. Only the three
affected cases reran with `-k memory_pair_publishes_both_or_neither` and a new
`oegov-action-follow-up-memory-green-20261011` basetemp: three passed, 41
deselected (4.35s). All 44 cases have passing evidence across those runs; this
does not claim a single all-green whole-file rerun. Memory success/collision/
stale cases compare both stored rows and unchanged caller revisions.

Scoped Ruff and `git diff --check` passed. No full canonical CI, hosted workflow
dispatch or paid provider was run. OEGOV003 and the overall OEGOV program remain
incomplete.
