# OEGOV003: durable decision HTTP boundary

AuthorityEffect: None.

This slice exposes the existing configured standard-proposal workflow through the
governance API. It adds authenticated retrieval, ballot admission and finalization
of host-provisioned sessions, plus a read-only browser view at `/decisions.html`.
It is a bounded part of OEGOV003 milestone 2, not completion of that milestone.

## Trusted host composition

Provision a session in an existing SQLite database using the workflow described
in [standard decisions](oegov003_standard_decisions.md). Keep the exact motion
text available to clients of historical sessions; the frozen context stores its
digest, and the session topic is only a title. The follow-up
[configured creation route](oegov003_configured_start.md) persists the exact text
for new public meetings. Construct the vote authenticator with the host's scoped
grants, expiry and revocation configuration. Then configure the app in a host
entry point, before serving any requests:

```python
from pathlib import Path

from omega_engine_governance.frontend.api.main import app
from omega_engine_governance.frontend.api.council_decisions import DecisionApiConfig

# Values supplied by the trusted host, not by HTTP request bodies:
app.state.council_decision_config = DecisionApiConfig(
    database_path=Path(database_path).resolve(),
    access_token=operator_token,
    authenticator=vote_authenticator,
)
```

There is no default token, verifier or database. The database must already exist.
Use a securely generated random operator token (32–256 ASCII characters, no
whitespace), protect it in transit, and restrict access to the database and host
configuration. The operator token grants access to **all** configured decision
sessions on this app, including finalization. It is separate from per-seat ballot
keys. This is a single trusted-operator interface, not per-user authorization.
The host owns durable grant/revocation configuration and a thread-safe verifier;
the HTTP adapter does not persist secrets or revocation state. After restart,
the host must reload that configuration before accepting writes.

All decision routes require `Authorization: Bearer <operator token>`. Authentication
runs before request validation and storage access. Each sync endpoint constructs,
uses and closes its own SQLite unit of work on the same worker thread. Writes use
the existing workflow's transactions and exact weighted decision rules.

## Routes and wire format

| Route | Result |
| --- | --- |
| `GET /api/councils/meetings/decision?session_id={id}` | Stored context, accepted ballot summaries, current outcome and optional finalized proposal/receipt |
| `POST /api/councils/meetings/votes?session_id={id}` | Admit an atomic batch of signed ballots and return the updated view |
| `POST /api/councils/meetings/decision?session_id={id}` | Recheck stored ballots, derive support, run the existing Blackrod check and finalize the exact motion |

URL-encode the query value. The same handlers also accept the path forms
`/meetings/{id}/decision` and `/meetings/{id}/votes`, including slash-containing
IDs. Prefer the query form (also used by the browser) because valid domain IDs
can contain `.` or `..` path segments that HTTP clients otherwise normalize.

The vote body is `{"ballots": [...]}` with 1–256 entries. Each entry contains
exactly `session_id`, `context_digest`, `principal_id`, `seat_id`, `grant_id`,
`choice` (`AYE`, `NAY`, `ABSTAIN`) and `signature`. Digests and signatures are 64
lowercase hexadecimal characters. Identifiers are strings of at most 256
characters and must satisfy the existing domain identifier rules. Sign the
canonical payload specified in the standard-decision notes, including its fixed
`scheme` field. The scheme is fixed by the server and **omitted** from the HTTP
body. A signature authenticates a ballot's seat and context; it cannot grant
operator access or change the electorate or policy.

The finalization body is `{"motion_text": "the exact frozen motion"}` (at most
65,536 characters). Unknown fields, including `passed`, keys and grant
configuration, are refused. The submitted text must hash to the frozen motion
digest. No caller-supplied outcome is accepted. Every stored signature, scope,
expiry and revocation is checked again at finalization.

Responses include `authority_effect: "None"`. `SUPPORTED_PROPOSAL` is the current
vote outcome; only a non-null `decree` records finalization. The view omits ballot
signatures and secret grants. GET checks stored-envelope consistency but does
not reauthenticate historical ballots: a later expired or revoked grant does not
erase an already recorded decision. Trusted storage remains an assumption.

Handled refusals return `{"detail": {"code": "..."}}`: 401 for missing operator credentials,
403 for refused operator/ballot authentication, 404 for an unknown session, 409
for domain conflicts, 422 for invalid wire requests, 503 for missing configuration
or unavailable storage, and 500 for corrupt stored decision/decree envelopes.
Successful and handled refusal responses use `Cache-Control: no-store`; handled
error bodies omit submitted data and raw exception details. Unexpected decoding
failures in legacy fields (such as malformed `votes_json` or `decree_json`) still
use the framework's generic 500 response, without this structured envelope or
cache header. They fail closed; this slice does not repair the legacy decoder.
A Blackrod veto commits the existing terminal veto before
returning its conflict response. Other vote/finalization refusals do not save a
partial decision. Duplicate ballots and writes after terminal closure refuse;
clients can GET after an uncertain response. [Keyed finalization retries](oegov003_finalization_retries.md)
now support optional durable IDs for terminal results, alongside
[observation retries](oegov003_observation_retries.md). Voting idempotence remains
deferred; unkeyed finalization keeps the original terminal refusal.

## Browser and remaining scope

The follow-up [observation continuity slice](oegov003_observation_continuity.md)
adds authenticated POST observations and displays the persisted attributions in
the decision view. These records remain outside the decision receipt.

`/decisions.html` opens one known session by ID. It clears the password input at
submission, sends the token only in the authorization header, stores no token,
and renders record text using `textContent`. It makes no advisory-runner,
crate-audit or provider requests. It does not sign votes or finalize decisions.

The existing `/start`, `/step` and `/conclude` routes still use the advisory
in-memory meeting runner. Those sessions are not automatically provisioned in
the decision database. The subsequent configured-creation route uses the durable
workflow directly. Durable dialogue, attendance evidence, ordered minutes/actions/appeals,
outbox and broader command idempotence,
Woland dispatch, native authority, and deployment integration remain future work.
This slice makes no full institutional-memory or live-readiness claim.

## Targeted validation

Base: `d47c98402a42fd189acd7cf6ccd23d7a0d09c120` (merged PR #718).

The baseline HTTP control expected an explicit unconfigured-service refusal and
failed with 404 instead of 503. The implementation is checked through the real
FastAPI app and SQLite files, independently encoded HMAC ballots, an app/verifier
restart, negative vote/authentication controls, strict request refusals and
terminal/duplicate behavior. Browser tests exercise the actual script with DOM
and transport doubles, including HTML-shaped stored content and failed requests.
They do not constitute a real-browser layout or deployment test.

Results: 37 HTTP tests, 64 existing decision-workflow tests and 7 browser-script
tests passed in targeted batches. Changed-file Python lint, JavaScript syntax and
Git diff checks passed. A temporary bypass of the production operator-token
comparison made all three wrong-token controls fail; exact-byte restoration
returned all six credential controls to green. Independent Codex review found
slash and dot-segment routing defects; the path/query fixes and regressions were
reviewed, with no remaining actionable findings. A reviewer also independently
checked simultaneous distinct-seat votes and finalization against SQLite: both
votes persisted, while concurrent finalization returned one success and one
terminal conflict. These are bounded concurrency observations, not a general
concurrency guarantee.

Only scoped local tests, changed-file lint and diff checks are used. Full canonical
CI, hosted CI, live providers and deployment checks are intentionally not run.
