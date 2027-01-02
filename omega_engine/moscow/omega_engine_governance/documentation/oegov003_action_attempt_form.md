# OEGOV003: capture action evidence from the meeting page

AuthorityEffect: None.

Base: `4f9ab011e5aab4e218e21abd777f3e1f74eb4b8f`.

The existing decision page lets an operator select an accepted follow-up action
and request a capture through the existing action-attempt API. The operator
supplies the local request ID, attempt ID, downstream request ID and digest, and
incident revision. The page derives the session context, proposal digest, accepted
owner-response digest and meeting revision from the loaded record. These pins
are displayed before submission. No downstream signing key is requested.

The service remains responsible for validating the signed downstream association,
reading the owning task store and retaining the result under revision CAS. The
browser checks source bindings and response shapes; it does not verify hashes,
HMACs or task state independently. Capture records evidence without dispatching
or reconciling an effect. A cancellation observation does not establish arbitrary
work fulfillment, council review or that acceptance preceded the effect.

Fresh requests use the loaded revision. A retained local request can be replayed
only with the same command, using its historical revision. The 128-record limit
blocks new captures while permitting exact historical replay. Reusing an attempt
ID preserves its source and downstream request identity; the incident revision
may change for a later observation. Wrong source, changed request reuse and
malformed or unavailable history refuse locally before sending.

Incident revisions require positive decimal safe integers, without exponent,
fraction or rounded spellings. IDs and digests retain their strict wire formats.
At the largest safe browser storage revision, the returned result and exact
historical retries remain available, but a new capture refuses before sending.
Once submitted, the serialized command remains fixed across uncertain failures,
even if fields are changed programmatically. Each retry needs a fresh operator
credential. Reopening a meeting clears the pending command; stale transport and
JSON completions cannot overwrite the newly selected record.

Success requires one retained record matching the exact submitted command,
request ID and expected revision, the original source and accepted owner, known
observation metadata, and a nonregressing meeting revision. Evidence is rendered
as literal text. The credential is cleared on submit and never written to browser
storage; transport is same-origin, uncached, without cookies or redirects.

## Targeted verification

The public binder first failed its missing-form case: no submit handler existed
(Node 25.3.0, one failed, exit 1). The initial 20-case run produced eight passes
and twelve failures because the test DTO omitted the mandate action and used a
null incident residual code. Those fixture fields were corrected to the existing
backend contract; they were not production defects.

Review then identified observed-result inconsistencies. A fresh same-version
cancellation was tightened before the negative-control run. The subsequent
`cannot claim cancellation` cases reproduced two remaining failures: a fresh
readback with `{}` in place of its selected event, and a historical
OBSERVED_APPLIED incident whose after snapshot claimed CANCELLED at the original
version without a selected event (two failed, exit 1). These are structural
response checks; no browser cryptographic verification is implied.

Both observed branches now require advancement and a parsed event with matching
task, sequence, transition, prefix, schema and authority ceiling, digest/time
shapes, and matching chain tip when that event is the latest one.

After the event repair, the form file ran 22 cases: 21 passed and one negative fixture failed
because it replaced an owner signature with the same value already present.
After correcting that no-op mutation to a different signature, the named
acknowledgment case passed. This gives all 22 cases passing evidence across
scoped runs, not a single 22-pass run.

```text
node --test omega_engine_governance/tests/frontend/council_action_attempt_form.test.cjs
node --test --test-name-pattern="acknowledgment requires" omega_engine_governance/tests/frontend/council_action_attempt_form.test.cjs
```

The independent test author also reviewed production and found that a request
at MAX_SAFE_INTEGER minus one was admitted but its valid successor was rejected
by acknowledgment eligibility. The named boundary test reproduced that failure
(one failed, exit 1). The optional final-safe-revision allowance now applies to
attempt retrieval/acknowledgment and historical replay; fresh captures at that
revision refuse. Defaults for the existing proposal and owner forms are unchanged.
The two new boundary cases and the updated source-eligibility matrix passed
(three passed, exit 0). All 24 final form cases therefore have passing evidence
across these scoped runs; no single full 24-case pass is claimed.

```text
node --test --test-name-pattern="last safely representable successor|maximum safe revision|only a known accepted source" omega_engine_governance/tests/frontend/council_action_attempt_form.test.cjs
```

The scratch driver `action-attempt-form-mutation.cjs` replaced the actual bound
request reuse with unconditional form-field parsing while loading the browser
module. Source files were unchanged. The uncertain-network case then failed
because programmatic edits prevented the required second identical request
(one send instead of two, exit 1). A fresh unmodified process recovered the same
case (one passed, exit 0):

```text
node --require C:/Users/a343o/.codex/visualizations/2026/10/11/01a12870-b97e-7013-bcc7-bfc551d77299/action-attempt-form-mutation.cjs --test --test-name-pattern="uncertain network result pins" omega_engine_governance/tests/frontend/council_action_attempt_form.test.cjs
node --test --test-name-pattern="uncertain network result pins" omega_engine_governance/tests/frontend/council_action_attempt_form.test.cjs
```

The mutation and recovery were repeated after the safe-revision repair, with
the same one-failure/one-pass results. The final browser source SHA-256 stayed
`748da11160332500c937852525ab491496504c52e7759eeee2e311261ba9201f`.

After the shared-helper change, the three adjacent frontend files passed all
39 cases; syntax and diff checks passed:

```text
node --test omega_engine_governance/tests/frontend/council_action_attempts.test.cjs omega_engine_governance/tests/frontend/council_action_owner_response_form.test.cjs omega_engine_governance/tests/frontend/council_action_proposal_form.test.cjs
```

One Codex reviewer inspected the complete production/test change. The independent
test author separately reviewed production and found the numeric boundary issue.
Both findings were repaired and both reviewers reported no remaining actionable
findings. These Node tests drive the public binder with a minimal DOM and
independently constructed DTOs; they are not a real-browser or backend run.
No backend behavior or frozen epic acceptance status is changed by this browser
slice. Council review, predispatch council intent and broader action adapters
remain required work. No full canonical CI, hosted dispatch or live provider
run was performed.
