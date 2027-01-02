# OEGOV003: browser submission of proposed follow-up work

AuthorityEffect: None.

Base: `4d2ce8ee8707f3a5807de608b16202c008215df3`.

The existing decision page offers a follow-up proposal form after loading a
supported, resolved decision with the required source digests, a safely usable
storage revision and fewer than 64 existing proposals. It shows the exact motion,
source decision receipt and loaded storage revision. The operator supplies a new
request ID, action ID, proposed owner label, description, due condition and scope.
The server remains responsible for validating the retained keyed resolution;
browser eligibility is a preflight check, not admission.

Submission sends only those fields plus the loaded context, source receipt and
storage revision to the existing action-proposals query route. Session IDs are
URL encoded as query values, including IDs with slash/dot segments. Identifiers
and exact UTF-8 byte bounds are checked locally; lone surrogates refuse instead
of being silently replaced. Textarea input uses the browser's LF line endings.
Owner identity remains unverified, acceptance is unrecorded and execution is not
requested. The form adds no owner authentication, scheduler or action capability.

Each request captures and clears a fresh operator credential. The fetch uses
same-origin mode, no-store, omitted ambient credentials and redirect refusal.
Credentials are not written to browser storage. A failed fetch, unexpected status,
malformed JSON or mismatched acknowledgment leaves the original body and source
revision pinned for exact retry. The displayed fields become read-only, and
programmatic input edits do not replace that original request. Reopening a meeting
clears the pinned request so the operator can inspect history and choose a fresh one.

The page's existing display generation guards both fetch completion and later
JSON completion. A newer meeting read invalidates older submission responses.
Duplicate submissions while a request is in flight do not send again. Successful
acknowledgment requires the same session/context/motion/source receipt, a later
safe storage revision, one exact matching request and the server's fixed
PROPOSED / NOT_RECORDED / NOT_REQUESTED / None labels. The retained view then
uses the existing textContent renderer. Reaching 64 proposals hides new submission.

The explicit hidden selector includes the new form because its layout class sets
display directly. This was corrected during independent review; an unloaded or
ineligible form must remain hidden under the actual stylesheet.

## Targeted verification

The baseline test invoked the real `bindDecisionView` and failed because the new
form had no submit handler (`--test-name-pattern="action proposal form binds a loaded resolved decision"`,
exit 1). The final targeted file passed 16 tests, including boundary matrices
within those cases (Node 25.3.0, exit 0):

```text
node --test omega_engine_governance/tests/frontend/council_action_proposal_form.test.cjs
node --test omega_engine_governance/tests/frontend/council_action_proposals.test.cjs
node --test --test-name-pattern="reopens once with a header credential|fixture form binds the loaded active session" omega_engine_governance/tests/frontend/council_decisions.test.cjs
```

The second and third commands passed three retained-field renderer tests and two
adjacent decision/fixture controls. The new tests exercise the actual form binder,
strict eligibility, all nine body fields, exact UTF-8 limits, literal rendering,
uncertain retries, duplicate submission, source and acknowledgment corruption,
both stale-completion boundaries, credential non-persistence and the actual HTML/CSS.
The first complete run had 14 passes and two test-oracle failures: the markup check
read the wrong page, and a rejected empty-history response rendered identically
to the original source. Both oracles were corrected, and a later-history fixture
now uses increasing expected revisions. No production repair was hidden by these
fixture changes.

An in-memory module loader removed the production `boundBody` selection so retry
would rebuild its command from edited controls:

```text
node --require C:/Users/a343o/.codex/visualizations/2026/10/11/01a12870-b97e-7013-bcc7-bfc551d77299/action-proposal-form-mutation.cjs --test --test-name-pattern="uncertain network response pins the original command" omega_engine_governance/tests/frontend/council_action_proposal_form.test.cjs
```

The exact-retry assertion failed with changed request/action IDs and description
(exit 1). The same named test passed in a fresh process without the loader
(1 passed, exit 0). JS source SHA-256 stayed
`5de14dd9d5e6930757f428c297d39b7b94a7993d733f74abf80c6980e16c9055`.
Two Codex agents independently reviewed the source, markup, styles, tests and
scope note. Review repaired the hidden selector and changed the initial wording
about external owner acceptance to the accurate `unrecorded` statement. No
actionable findings remain. `git diff --check` passed. No full canonical CI,
hosted dispatch or paid provider run was performed.
