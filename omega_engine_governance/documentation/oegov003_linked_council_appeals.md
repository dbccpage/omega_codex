# OEGOV003: linked council appeals

AuthorityEffect: None.

Base: `e1271386494b927a3e87174faac3d015f0dee850` (merged PR #774).

An explicitly finalized supported or rejected proposal can now start a separate
appeal in its declared parent or peer council. The source session is unchanged.
The new session retains the source decision, dissent and available evidence,
starts without ballots, and excludes every source and ancestor ballot principal
from its own voting. A supported appeal remains proposal evidence; it does not
overrule the source or grant execution authority.

## Public transition

`POST /api/councils/meetings/appeal?session_id=...` and the equivalent
`/{session_id}/appeal` path accept a strict command with these fields:

- `child_session_id`, `request_id`, `expected_source_revision`
- `source_context_digest`, `source_receipt_digest`
- `profile_id`, `profile_digest`, `route_kind`
- `motion_id`, `topic`, `reason`, `new_evidence_text`

The source must be `RESOLVED` or `REJECTED` with a typed, keyed finalization and
frozen jurisdiction. The source revision and both supplied digests must match.
The host-owned target profile must match its supplied digest. Its council must
be different, its complete jurisdiction, contract and policy identical, and the
source-to-target `ESCALATION` or `PEER_REVIEW` edge explicitly declared. The
target must admit the declared scope. A new target roster is allowed; source
ballot principal IDs, including NAY and ABSTAIN voters, remain excluded.
This is configured-principal separation, not proof of distinct human identities.

The workflow reads the source and inserts only the child in the existing SQLite
transaction. It never reopens, re-finalizes or saves the source. A failed insert
rolls back. An exact command retry first reads and validates the child and
returns its current state, including later voting or closure, without consulting
the source, current profile catalog or current grants. A conflicting command
for an existing child refuses. Initial and replay responses use status 201,
consistent with the existing configured-creation interface.

## Retained source and signed binding

`oegov-appeal-source-v1` retains the full decision context, signed ballots,
typed finalization, receipt, attributed statements, operator observations,
attendance reports and complete retained fixture records. Original evidence is
labelled `REFERENCE_ONLY` unless retained fixture input contains the bytes;
then it is `RETAINED_FIXTURE_INPUT_BYTES`. Source statements keep their original
credential/provenance labels and signatures. Their current grants are not
rechecked for historical custody. These records are retained evidence, not new
child statements, votes or attendance entries.

An appeal of an appeal also retains the prior link. At most eight source
snapshots and four MiB of canonical appeal payload are accepted. Repeated
source session IDs and reuse of an ancestor ID for the child refuse. These
are implementation bounds; the targeted evidence exercises two-level ancestry,
not an exhaustive maximum-depth or maximum-size boundary campaign.

The canonical appeal motion binds the source snapshot and receipt, target
profile, route, reason and supplied evidence hash. The child evidence digest
hashes the exact composite packet returned as `appeal_link.evidence_text`:
`oegov-appeal-evidence-v1` with the source snapshot digest and new evidence
digest. The separately retained `new_evidence_text` preserves exact UTF-8 bytes.
The API rejects identical source evidence digests; it does not establish the
semantic novelty or truth of the supplied evidence.

The immutable child context includes `appeal_binding`: SHA256 of the canonical
`oegov-appeal-binding-v1` object containing the full command digest and source
snapshot digest. This avoids a hash cycle while binding provenance into ballots,
statements, context witnesses and `oegov-standard-decision-v3` receipts/storage.
Removing the link cannot downgrade the child into an ordinary session.
Both stores, recursive source parsing, aggregate ratification and the shared
current-grant decision verifier require and validate the bound link.
Absent bindings preserve existing v1/v2 context and receipt bytes and the
host profile digest. Explicit null or malformed stored bindings refuse.

`appeal_json` is a nullable additive SQLite column, also present in the canonical
new-database schema. Legacy absence means no appeal provenance. Strict decoding
rejects duplicate keys, nonfinite values, altered nested content, noncanonical
payloads, binding mismatches and link transplants. The observation payload
validator and fixture record serializer were moved to their domain modules so
the retained source can reuse them without importing infrastructure.

## Browser and current limits

Meeting readback displays the source identity, route, reason, exact new evidence,
composite fixture packet and full retained source custody using literal text.
Valid v3 contexts remain usable by existing statement forms. Missing provenance
is reported as incomplete and disables the loaded forms. The browser does not independently authenticate the
server's historical signatures; admission remains server enforced.
If any retained integer is outside the browser's exact range, the structured
display is labelled a projection and substitutes an unavailable marker for that
number. Exact strings remain visible; the service holds the exact signed JSON.

This slice has API appeal creation and browser readback. A browser creation form,
active out-of-scope referral, veto review, and root human escalation queue remain
separate work. A no-quorum appeal explicitly refuses ordinary resumption with
`APPEAL_RESUMPTION_UNAVAILABLE`, because that transition does not retain appeal
ancestry. Existing action-review snapshots and follow-up child specifications
also refuse appeal-bound contexts instead of dropping provenance. Fresh
appeals can still be filed from the original eligible decision.

Existing fixture input retains the child context but does not yet carry the
complete appeal link and raw ancestral source. The native test below proves
retention of an actual source fixture's input/output bytes in the new snapshot;
it does not prove native consumption of the appeal or native decision admission.
Procedure, additional voting policies, appeal continuation and other remaining
OEGOV003 requirements are still open. Frozen epic plans are unchanged.

## Targeted local evidence

- Initial absent-route regression: one failure, 2.90 s, HTTP 404 rather than 201.
  It demonstrates the missing route only; the first fixture still used a target
  profile placeholder. An intermediate collection error exposed an import
  consumer missed when moving observation helpers; that import was repaired.
- Missing-link downgrade regression: one failure, 2.55 s. Setting only
  `appeal_json` to NULL returned 200 on read and admitted a fresh child-seat ballot
  by the original source principal. After context binding, both requests refuse.
- Final appeal integration file: 42 passed, 13.20 s. Includes positive parent and
  peer transitions, source immutability, fresh independent votes, negative
  route/scope/profile controls, exact retry after source/catalog removal,
  rollback, corruption/transplant refusal, recursive ancestry, independent
  literal v3 hash oracles and standalone verifier custody.
- Observation continuity/order and proposal-verification compatibility:
  66 passed, 11.85 s. Jurisdiction, action-review and follow-up compatibility:
  148 passed, 57.81 s.
- Browser jurisdiction/readback, action-review form, statement form and existing
  decision-view checks: 218 passed, 574.39 ms. After reviewers identified the
  unsafe-integer display issue, the affected jurisdiction/readback file passed
  all 45 cases in 104.97 ms, including the new boundary control with the actual
  nested signed-statement field. The separate
  retained action-review display file passed in the earlier 77-test browser run.
- In-memory mutation removed only the declared-edge guard from
  `require_appeal_route`: the public undeclared-route control failed because it
  created a child (201 instead of 409), one failure, 1.91 s. A fresh process with
  original code passed the same control in 1.85 s. No production file was mutated.
- Scoped Ruff F/I/C901 (complexity ceiling 10), existing UOW F/I, and whitespace
  checks passed.

The actual native source-custody case is included in the final 42-test run.
It reused the existing executable with SHA256
`fa456585069e3866824257b2fb5e332c4985371c576ed7f65793846879467505`, built from
`af813b4f4388a1073d3a0064e0fce714512ff310`. Its hash was rechecked and there were
no Rust/Cargo changes from that build through this candidate. There was no
native rebuild, full canonical CI, hosted workflow dispatch or live provider.

Two Codex agents independently reviewed the Python implementation; the source
snapshot author did not count review of their own files as independent evidence.
Both reviewers also identified the browser integer-fidelity issue above; it was
repaired before publication.
