# OEGOV004: authenticated queued-halt API

AuthorityEffect: None.

Base: `7d1824d94330023c677a3836ad33e67f9e7cb64b`.

The governance application exposes the queued-halt workflow through two routes:

- `POST /api/blackrod/queued-halts` submits a complete signed request.
- `GET /api/blackrod/queued-halts/{request_id}` returns retained incident history.

Trusted host composition must attach `QueuedHaltApiConfig(access_token, workflow)`
to `app.state.queued_halt_config`. The workflow retains its host-admitted HMAC
delegations and fixed OEOS/governance database bindings. The default application
has no such configuration and refuses these routes with 503. No HTTP endpoint
mints grants, provisions credentials, changes database paths or releases a halt.

A single bearer credential authorizes transport access before body parsing or
storage. This credential does not replace the request signature and mandate
checks. The POST body contains the entire `QueuedHaltRequest.to_payload()` record
from PR #758, including schema, action and signature. Its HMAC continues to cover
the canonical signing payload. JSON transport whitespace and key order do not
alter the canonical request retained by the workflow.

Bodies use UTF-8 `application/json` with at most one optional UTF-8 charset
parameter, contain no duplicate fields or nonfinite
numbers, and fit within 16,384 bytes. Unknown fields, coercions and malformed
records refuse; query parameters are not accepted by either route. Content
encoding must be absent or exactly one identity value; compressed content is
not decoded. Domain refusal responses expose a closed set of machine
codes. Storage failures are sanitized. Route responses carry no-store/no-cache
and nosniff headers; the operator token is excluded from configuration repr and
responses.

POST returns the workflow's retained incident with its explicit disposition.
HTTP 200 is not by itself an observed effect: clients must inspect `status`.
`UNKNOWN` remains unknown until an exact POST retry obtains matching independent
readback. That retry never dispatches a retained intent again. GET only reads
the retained record; it never verifies a fresh grant, dispatches, reconciles or
changes the incident revision. Historical results remain readable under the
operator transport credential after their original delegation expires or is
removed. Hosting and protecting that operator credential remain host duties.

This API enables no live deployment by default. Its observed-effect ceiling is
the same queued scheduler transition as PR #758, with no running-process,
current-Git-head or human-identity claim. Recovery requires a fresh human-authorized
task; there is no same-task resurrection route.

## Targeted verification

Before registration, an actual POST to `main.app` reached the static mount and
returned 405, failing the expected unconfigured-route response (Python 3.12.10 /
pytest 8.3.5, exit 1). The final targeted file passed all 56 cases, exit 0:

```text
py -3.12 -m pytest omega_engine_governance/tests/integration/test_blackrod_queued_halt_api.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-halt-api-green-20261011 --tb=short
```

Tests use the actual registered FastAPI application with TestClient and direct
ASGI requests. Positive signed POST/GET/retry paths use real governance and OEOS
SQLite databases. Controls check zero body reads and zero store/authority/control
calls before valid transport authentication; duplicate credential and media
headers; malformed JSON, duplicate fields, booleans and nonfinite numbers;
streaming overflow without Content-Length; an exactly bounded valid body; query
refusal; stored REQUESTED/UNKNOWN reads without reconciliation; expired/revoked
delegation; changed replay; and typed, sanitized storage failures.

Review identified ambiguous duplicate Content-Encoding headers and an uncaught
schema-totality error. Encoding now accepts only one identity value, and
`SchemaContractError` follows the sanitized storage response path with the same
cache headers. Both have explicit HTTP controls. The test module and new API/
workflow code passed scoped Ruff `F,I,C901` checks with complexity maximum 10;
one initial import-format issue was corrected. `git diff --check` passed.

An in-memory mutation bypassed `_authorize`'s actual bearer-token comparison:

```text
py -3.12 C:/Users/a343o/.codex/visualizations/2026/10/11/01a12870-b97e-7013-bcc7-bfc551d77299/queued-halt-api-mutation.py "test_operator_authentication_precedes_body_authority_and_storage[authorization1-403-OPERATOR_CREDENTIAL_REFUSED]"
```

The wrong-token request attempted a forbidden body read and failed its sentinel,
exit 1. Fresh recovery of that exact pytest node passed with `-q -o addopts=` and
basetemp `C:/Users/a343o/AppData/Local/Temp/oegov-halt-api-mutation-recovery-20261011`,
exit 0. API source SHA-256 stayed
`6ef85b27d47fb31eddc464f4d835684b8c77ffb99a8b9313ce8aa09cfcc00ac4`.
No full canonical CI, hosted dispatch or paid provider run.
