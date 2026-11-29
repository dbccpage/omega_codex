# Normal forms application governance

AuthorityEffect: None.

## Keep these records

Keep the source contracts, combined contract/score envelopes, raw history and retired
snapshots. They preserve contract identity, provenance and the limits of earlier
assessments. A score or a historical parity fixture alone does not establish that a
checker satisfies the mathematical contract.

This directory retains the historical `src/checks/normal_forms/src/` layout.
The live crate is [normal_forms](../../../../../../code/rust/checks/normal_forms).
Do not resolve an old bound path by guessing or silently replace its recorded hash.
The [application review](application_review.json) explicitly maps six selected
forms to current sources, contracts, tests and their historical records.

## Application terms

An application that relies on a normal form result must record the selected form
and contract version, input identity, dependency theory and its completeness,
checker revision, resources/budget, result terminal and evidence. Preserve an
unknown or budget exhaustion result through callers. A counterexample must carry
a checked witness. A refusal cannot be relabelled as a successful normalization.
Any normalization that changes data must declare and check the invariant it
preserves and the information it discards.

All six reviewed forms are currently blocked for certification by this policy.
The JSON binds the six checker repairs and records their remaining gaps. R1/R2/R3
and W1/W2/W3 cover finite executable behavior. Typed incomplete/budget decisions,
supplied-split evidence, declared graph cycles and exact LP witnesses do not close
the proof obligations or grant application certification.

This is a review policy and a source/evidence consistency check. It does not
intercept runtime calls. Consumers must enforce the blocked state before relying
on a result for certification; wiring that enforcement into each consumer remains
open. Exploratory replay must retain the policy state with its output.

## Reassessment and verification

Run from the repository root:

```powershell
python governance/rust/check_normal_forms_application.py
```

The check validates policy shape, the fixed six-form review coverage, current source,
contract and test hashes, named symbols and test functions, and retained historical
record paths. Hashes use UTF-8 file bytes with CRLF normalized to LF. A PASS means
the blocked review still describes the bound inputs. It does not run Rust or prove
the contracts.

When an input changes, inspect the diff, update the review at that exact revision,
and run the affected Rust regression plus the applicable contract checks. Record
command, flags, toolchain, source revision and actual outcome. Keep the proof
obligations open until their separately required proof is supplied. This review's
checker accepts only blocked entries; changing eligibility requires a separate
policy change with consumer enforcement and evidence review. Never update a score
or rewrite historical raw bytes as a side effect.

## Ownership and retention

The 31 filename matches copied from Anomalon were discovery candidates. Their
names include Smith normal form, SQL adapters and pipeline/application contracts.
They do not establish Omega Codex ownership. Engine-owned contracts and dependents
stay in Anomalon. No copied Python twin or engine path is made active by this
review. The temporary discovery copy is not a canonical governance source.

Other normal form families remain outside this six-form review. They acquire no
certification eligibility from being absent here.

## Validation at the reviewed revision

The application check passed, and six negative controls rejected a stale source
hash, missing symbol, eligibility promotion, closed obligation, missing form and
a path outside the repository. The association regression tests also substitute an existing checker,
reference test or historical envelope belonging to another form and check the
historical envelope subject. Run the following from the repository root.

```shell
python -m unittest discover -s governance/rust -p test_normal_forms_application.py
```
 Markdown relative links resolved. The existing
make-contract verify-scores command passed in non-strict mode for each of the
three historical source records, with one absent-subject warning each because
their original source paths moved. No clean binding or score improvement is
claimed. A directory prefix is not accepted by that command's --path filter;
use each exact historical source path for an individual record check.

The legacy Git skill's republication checklist module is absent from this
repository. This policy review uses the checks above and a clean diff check;
it does not claim to have run that unavailable gate, Rust tests or Lean builds.
