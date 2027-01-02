# OEGOV004: bounded Blackrod predicate evidence

AuthorityEffect: None.

Base: `11ccd59999ac18d09899128282dd1c1a08cea7a2`.

The pre-ratification interceptor now returns immutable evidence for the three
predicates it actually evaluates. Its former default claimed all ten Prime Rules
had been checked, including on early refusal. The inherited labels also disagreed
with the canonical rules in `_types/rules/prime_rules.yaml` and the retained council
copy: PRIME_06 is structural ordering, PRIME_08 sovereign precedence and PRIME_09
cardinality closure. This slice admits no new mapping between these rules and the
interceptor's predicates.

Every result therefore lists canonical PRIME_00 through PRIME_09 as `NOT_CHECKED`
with reason `NO_ADMITTED_PREDICATE_MAPPING`; `prime_rules_checked` is empty. The
separate `predicate_checks` list always contains these three rows, in veto priority:

1. `FROZEN_DECISION_QUORUM` records the existing context and decision receipt
   digests, policy, exact participating/electorate fractions and outcome. Without
   a frozen decision, `LEGACY_VOTE_COUNT` records the count and configured minimum
   and labels that evidence `UNAUTHENTICATED_LEGACY_VOTE_COUNT`.
2. `FORBIDDEN_TERM_SCREEN` records the exact UTF-8 decree digest and every matched
   literal term, original text and half-open Unicode code-point span. Version
   `blackrod-forbidden-terms-v1` uses case-insensitive Unicode word boundaries.
   An unrelated hedge cannot suppress a match; `disproves` does not match `proves`.
3. `PRIOR_VETO_ABSENCE` records the session's prior veto value. Any non-null value,
   including an empty string, is a violation.

All three rows are evaluated even when quorum fails. `approved` and `veto_reason`
are derived from their statuses, retaining quorum, lexical, prior-veto priority.
The first lexical occurrence in text supplies the lexical reason. Frozen quorum
arithmetic takes precedence over legacy counts and the legacy minimum. A rejected
proposal may have quorum CLEAR: the existing workflow separately requires a
supported proposal and authenticated ballots before invoking this interceptor.

Rows hold canonical JSON strings and expose detached payload dictionaries.
Constructors require exact evidence keys, scalar types, internally consistent
statuses, the three-row order and result-level session/decree bindings. Canonical
Prime coverage is derived and cannot be supplied as an approval argument. This
is local evidence validation, not source authentication: a constructed row does
not prove that a session, ballot or decree was read from trusted storage. The
existing workflow remains responsible for authenticated state and exact motion
binding. Lexical CLEAR makes no claim about semantic truth or unsupported claims
outside this finite term list; quoted, negated and locally hedged occurrences
still match the literal screen.

The result schema is `oegov-blackrod-predicate-audit-v1`, with explicit
`THREE_BOUNDED_PREDICATES_ONLY`, `canonical_prime_mapping: NOT_ESTABLISHED` and
`authority_effect: None`. Existing workflow consumers use the same `approved`
and `veto_reason` properties. This slice adds no persisted audit table, route,
warrant linkage or enforcement permission; the existing workflow still persists
the veto and refusal reason. A returned audit payload is not a durable receipt.

The legacy minimum is an exact integer from 1 through 100000; decree input must
be an exact UTF-8-encodable string. Existing public decree limits continue to be
enforced at their input boundary.

## Targeted verification

Before implementation, the two targeted behavior checks failed: clean input
reported the inherited ten-rule coverage and an unrelated hedge bypassed the
forbidden `proves` term. The coverage oracle was refined after inspecting the
canonical rule names: no canonical mapping is established, so the expected
canonical coverage is empty, while the three local predicates remain explicit.

The new file passed 44 cases (Python 3.12.10 / pytest 8.3.5, exit 0):

```text
py -3.12 -m pytest omega_engine_governance/tests/integration/test_blackrod_audit_evidence.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-audit-evidence-green-20261011 --tb=short
```

The named adjacent case
`test_council_deliberation_blackrod_workflow.py::test_blackrod_hype_veto_persists_and_count_cannot_override_policy`
passed separately with the same pytest flags and basetemp
`C:/Users/a343o/AppData/Local/Temp/oegov-audit-evidence-adjacent-20261011` (1 passed).
Controls cover all three predicate rows under multiple failures; canonical and
legacy quorum; literal hashes/spans; unrelated hedges; exact scalar types;
malformed and transplanted evidence; and a real authenticated HTTP/SQLite veto
that retains the supported vote arithmetic and ballots.

An in-memory mutation disabled the actual compiled term matcher and ran
`test_unrelated_hedge_hype_veto_persists_without_changing_supported_vote`:

```text
py -3.12 C:/Users/a343o/.codex/visualizations/2026/10/11/01a12870-b97e-7013-bcc7-bfc551d77299/blackrod-audit-mutation.py
```

Ratification incorrectly returned HTTP 200 instead of the required 409, so the
test failed (exit 1). The unchanged source in a fresh process passed that exact
node (1 passed, exit 0, basetemp
`C:/Users/a343o/AppData/Local/Temp/oegov-audit-evidence-recovery-20261011`). Production
SHA-256 remained `79eb0a17fa8fc79802829f59416f255ffbf199187786f44b558eaa0be83edc46`.
Two Codex agents independently reviewed source, tests and scope documentation
without actionable findings. Scoped Ruff `F,I,C901` with complexity maximum 10
and `git diff --check` passed. No full canonical CI, hosted dispatch or paid
provider run was performed.
