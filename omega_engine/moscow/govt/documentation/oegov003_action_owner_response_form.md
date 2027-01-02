# OEGOV003: submit a signed owner response from the meeting page

AuthorityEffect: None.

Base: `d69b0ee1b9adb0765f889f213a397b5676aa7a9b`.

The existing decision page accepts a host-prepared signed ACCEPT or DECLINE
command for a retained follow-up proposal. It displays the loaded meeting,
revision, context and action/proposal digests, then submits the complete command
to the existing owner-response API with a fresh operator bearer credential.
The page never asks for an owner signing key. The service remains responsible for
HMAC, scope, expiry and revocation validation.

The form requires a resolved supported source with known proposal history, exact
source pins and safe browser integers. A full 64-proposal history still permits
responding to an existing action. Intake checks the exact eleven command fields,
strict scalar values, a 16,384-byte UTF-8 bound and source/proposal/revision
bindings. Duplicate keys, including escaped names and overwritten container
values, refuse. The raw revision token must be a decimal integer matching the
parsed value; float, exponent and rounded spellings cannot be normalized into a
different typed command. Insignificant JSON whitespace and property order do not
change signed field values.

Fresh responses use the loaded revision. An exact retained signed command can
be replayed at its historical revision. Once first submitted, the command is
pinned across uncertain failures and the text becomes read-only. Programmatic
field edits cannot replace the pinned request. A retry uses a fresh credential.
Reopening the meeting clears that binding; an older transport or JSON response
cannot replace the newly selected view.

Success requires the returned exact signed payload, original proposal fields,
source context and decision receipt, valid historical admission labels and a
later stored revision. Rendering uses textContent. No client-side HMAC verification
is claimed. The operator credential is cleared on submit; the page uses no
browser credential storage, disallows redirects and sends only to the same-origin
API with cache disabled. Acceptance continues to show execution NOT_REQUESTED
and AuthorityEffect None. This slice adds no grant provisioning, task dispatch,
attempt/result ledger or live-provider operation.

## Targeted verification

The new form's independent binding case first failed because no submit handler
existed (Node 25.3.0, exit 1). Two Codex reviewers inspected production separately
from the test author. Their numeric-token and duplicate-container findings were
fixed before final validation.

The focused file ran 19 cases: 18 passed and one HTML-copy assertion failed.
The assertion was revised to check the actual host-signed-command, no-key and
server-verification statements; the HTML also now explicitly says host-prepared.
That named HTML case then passed (exit 0), without rerunning unchanged cases.

```text
node --test omega_engine_governance/tests/frontend/council_action_owner_response_form.test.cjs
node --test --test-name-pattern="HTML exposes only a host-prepared command and fresh operator credential with literal sinks" omega_engine_governance/tests/frontend/council_action_owner_response_form.test.cjs
```

Controls cover ACCEPT/DECLINE, 64 proposals, exact historical retry, wrong source
and fields, duplicate/overridden keys, strict numeric tokens, byte bounds,
network/HTTP/malformed-response retries, exact acknowledgement, stale transport
and JSON completion, failed reload, credential storage traps and safe text sinks.
The three adjacent proposal/response frontend files passed all 22 cases after
the common source-eligibility extraction:

```text
node --test omega_engine_governance/tests/frontend/council_action_owner_responses.test.cjs omega_engine_governance/tests/frontend/council_action_proposal_form.test.cjs omega_engine_governance/tests/frontend/council_action_proposals.test.cjs
```

The scratch driver `action-owner-response-form-mutation.cjs` removed actual
pinned-body reuse while loading the browser module, without editing its file.
The uncertain-network test failed because a programmatic textarea edit prevented
the required second identical request (one send rather than two, exit 1).
The same named case then passed in a fresh process (1 passed, exit 0):

```text
node --test --test-name-pattern="uncertain network response retries the identical serialized signed body with a fresh credential" omega_engine_governance/tests/frontend/council_action_owner_response_form.test.cjs
```

Browser source SHA-256 stayed
`fe1a751e30db9dfc12616f215e82ab109149801e5a5e5ed9641a0d22c7d1dfbf`.
No full canonical CI, hosted dispatch or live provider run was performed.
