# OEGOV003: browser appeal creation

AuthorityEffect: None.

Base: `f765ee0cc0788f9c0b9aad8987a08c29d5128e19` (merged PR #776).
Delivery state: implemented in this PR; not merged at this checkpoint.

The decision page can request a separate appeal of a resolved or rejected
meeting through the existing `POST /api/councils/meetings/appeal` endpoint.
It uses the loaded source revision, context and receipt, a configured reviewing
profile, a declared parent or peer route, and supplied new evidence. The source
decision is preserved; the child needs fresh voting grants and ballots.

The form requires an explicit frozen jurisdiction, a different reviewing
council, matching jurisdiction/contract/policy, and target scope permission.
It sends exactly the existing twelve command fields. The browser cannot infer
whether an older approval used keyed finalization from its GET response; the
service remains responsible for that prerequisite and returns its typed refusal.

The first dispatch pins the serialized request and selected profile. An
uncertain response leaves those bindings fixed even after field edits or a
catalog reload. Each submission consumes and clears a fresh operator credential.
Both fetch and JSON completion are guarded against a newer displayed meeting.
After a page reload, the operator can recover by opening the chosen child ID.
The source has no outgoing-child directory from which to reconstruct the request.

A successful acknowledgement must match the command, source pins and public
source evidence, target context, canonical appeal motion, and declared evidence
packet. Source statements, ballots, observation records/order/legacy prefixes,
attendance and fixture records are compared with the loaded record. A bounded
ancestor walk checks that current child ballots do not reuse source principals.
An advanced child returned by an exact retry is supported.

These browser checks establish correspondence with the request and known public
record. They do not recompute service hashes, authenticate retained signatures,
establish human identity or replace the service's canonical admission checks.
Structured source/appeal numbers outside the browser's exact integer range
disable creation or leave acknowledgement unconfirmed. `MAX_SAFE_INTEGER` is
accepted for the source revision because creation does not increment that source.
Raw retained fixture JSON strings are not parsed and rewritten for comparison.

Topic, reason and new evidence have respective UTF-8 byte limits of 1,024,
8,192 and 65,536. Entered text is not trimmed or truncated. Pasted textarea
content uses browser LF line endings, which the form states explicitly. This
slice adds no file-import control, backend route, native build or provider call.

## Targeted local evidence

Runtimes: Node `v25.3.0`, Python `3.12.10` (pytest `8.3.5`). All commands
ran from the isolated repository worktree. Each observed failure below exited
1; each passing test, syntax or whitespace command exited 0. The failed
non-escalated `py -3.12 --version` launch was a Windows access issue, not a test;
the normal permitted invocation returned the Python version above.

The new test drives the public browser binders. Before implementation, its
appeal submit handler was absent: one failure in 101.1575 ms. Independent review
then identified source-evidence, motion and ancestor-principal acknowledgement
gaps. Six negative controls actually opened the substituted child and failed
in 124.9596 ms. After repair, those six passed in 102.379 ms.

```text
node --test omega_engine_governance/tests/frontend/council_appeal_form.test.cjs
```

The first complete 23-case run passed 19 cases and failed four fixture/oracle
assertions (330.703 ms): two expected raw line endings inside rendered JSON,
one reused a child ID for its grandchild, and one expected a different literal
wording in the markup. Those test-only corrections passed the four named cases
in 316.478 ms. There are no pending failures. These are DOM/transport harness
tests; synthetic fixture DTOs are explicitly not native admission evidence.

The existing decision and jurisdiction files passed 132 cases, including a
fresh run after the acknowledgement repairs. The two existing public API test
functions for independent appeal creation and advanced exact replay passed
their three cases in 4.64 s using temporary SQLite storage:

```text
node --test --test-reporter=dot omega_engine_governance/tests/frontend/council_decisions.test.cjs omega_engine_governance/tests/frontend/council_jurisdiction.test.cjs
py -3.12 -m pytest omega_engine_governance/tests/integration/test_council_appeals.py::test_public_appeal_creates_independent_child omega_engine_governance/tests/integration/test_council_appeals.py::test_exact_retry_returns_advanced_child_without_source_profiles_authentication_or_save -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-browser-appeal-api-20261011 --tb=short
```

A memory-only module-loader mutation removed the owning
`appealEvidenceAcknowledged(link, source)` conjunct from `appealAcknowledged`.
The unchanged dropped-fixture, changed-attendance and changed-observation
controls then opened the wrong child: three failures in 135.7846 ms. A fresh
process with original production passed those three in 124.6703 ms. The loader
never edited production files. Final JavaScript SHA-256:
`187f0505f7bbcb7e27092b9e4645f329bfc9bc53509910ae41972b554819cc2c`.

JavaScript syntax and whitespace checks passed. Two Codex agents independently
reviewed the production changes and confirmed the fixes. No full canonical CI,
hosted workflow dispatch, paid provider run or live-service readiness is claimed.
The broader campaign is stopped at the user's request; incomplete epic work is
assigned in the separate follow-up sprint plan.

## Exact focused commands and mutation

The missing-binder command exited 1. The six-acknowledgement command exited 1
before repair and 0 after repair. The complete new-file command above exited 1
with four fixture/oracle failures; the corrected four-case command below exited
0. The adjacent two-file and Python commands above exited 0. No combined full
new-file rerun is implied.

```text
node --test --test-name-pattern='appeal form binds a closed source' omega_engine_governance/tests/frontend/council_appeal_form.test.cjs
node --test --test-name-pattern='appeal acknowledgement refuses' omega_engine_governance/tests/frontend/council_appeal_form.test.cjs
node --test --test-name-pattern='source submits exact|nested appeal custody|actual appeal markup' omega_engine_governance/tests/frontend/council_appeal_form.test.cjs
node --require C:/Users/a343o/.codex/visualizations/2026/10/11/01a12870-b97e-7013-bcc7-bfc551d77299/browser-appeal-mutation.cjs --test --test-name-pattern='appeal acknowledgement refuses (dropped source fixture|changed source attendance|changed source observations)' omega_engine_governance/tests/frontend/council_appeal_form.test.cjs
node --test --test-name-pattern='appeal acknowledgement refuses (dropped source fixture|changed source attendance|changed source observations)' omega_engine_governance/tests/frontend/council_appeal_form.test.cjs
node --check omega_engine_governance/frontend/web_ui/council_decisions.js
git diff --check
```

The `--require` mutation exited 1 (three expected behavioral failures), and the
next command without the loader exited 0 (three recovered passes). The temporary
loader contained the following code, included here to make the receipt
reproducible without access to the original local scratch path:

```javascript
"use strict";
const fs = require("node:fs");
const Module = require("node:module");
const original = Module._extensions[".js"];
Module._extensions[".js"] = function (module, filename) {
  if (!filename.replaceAll("\\", "/").endsWith("/frontend/web_ui/council_decisions.js")) return original(module, filename);
  const source = fs.readFileSync(filename, "utf8");
  const guard = "    && appealEvidenceAcknowledged(link, source) && appealMotionAcknowledged(child, body)";
  if (source.split(guard).length !== 2) throw new Error("Owning evidence guard not uniquely located");
  module._compile(source.replace(guard, "    && appealMotionAcknowledged(child, body)"), filename);
};
```
