# Outcome map: every terminal label to one ContextOutcome variant

AuthorityEffect: None.

Decision D3 is accepted: three residual causes inside a total sum. This table is the one place the mapping is written down. BS-05 copies it into a `const` table in `omega_types`, and its test walks every row, so the document and the code are checked against each other. Each label maps to exactly one variant. The three rows marked **review** are mappings I chose; check them in this PR.

## The sum (BS-05)

```text
ContextOutcome<R> =
    Resolved { result: R }
  | Residual { cause: Compute | NoKnownAnswer | Time,
               scope_refused, scope_not_refused, price, replay_ref, would_change }
  | Refused  { code, scope }
  | Stopped  { by, at }

Price = Exact { unit: Microusd | WorkUnits | InstrumentCost, value: canonical integer or p/q text }
      | Unknown            // serialized as "unknown"; never 0
```

There are four rules:

- **Resolved** covers any definite answer, including a proved negative. "Infeasible" and "certificate rejected" are definite answers.
- **Residual** means no definite answer was reached. The cause says why.
- **Refused** means the request was not run.
- **Stopped** means someone stopped a run that had started.

## P4 observation cost (the pilot)

| label | variant |
|---|---|
| feasible solve | Resolved{Feasible} |
| infeasible (a pair no instrument separates), with its witness | Resolved{Infeasible} |
| CapExceeded | Refused{CapExceeded} |
| malformed input (IC-1 to IC-3) or an admission code (EC-09a) | Refused{code} |
| a limit the operation cannot enforce | Refused{LIMIT_UNSUPPORTED} |
| verify: VERIFIED | Resolved{Verified} |
| verify: INPUT_MISMATCH | Resolved{Rejected} |
| verify: INVALID_CERTIFICATE | Resolved{Rejected} |

## Woland research_loop Disposition (`routing.rs:18`, 11 values) plus two to add

| label | variant |
|---|---|
| Verified | Resolved |
| VerifiedWithResiduals | Residual{NoKnownAnswer}, with the verified part in scope_not_refused |
| StabilizedSurvivor | Residual{NoKnownAnswer} |
| NeedsExternalOracle | Residual{NoKnownAnswer}, with would_change naming the oracle |
| RepairNextRound (terminal only when rounds run out) | Residual{Compute} |
| InvalidateAndRecheck (terminal only when rounds run out) | Residual{Compute} |
| InfrastructureFailure | Residual{Compute} (**review**: the alternative is a fourth cause, which D3 did not choose) |
| BlockedByEvidence | Residual{NoKnownAnswer} |
| Refused | Refused |
| OpenObstruction | Residual{NoKnownAnswer} |
| BudgetExhausted | Residual{Compute} |
| HumanStopped (new, WH-14) | Stopped{by: operator} |
| TimeExhausted (new, WH-15) | Residual{Time} |

## WDP P1 termination labels (`p1_abstention_governor/contracts.py:23`)

| label | variant |
|---|---|
| ResolvedWithinBudget | Resolved |
| Impossible | Resolved{Impossible}: a proved negative, like P4's infeasible |
| LosingInDeclaredArena | Resolved{LosingInDeclaredArena}: proved within the declared arena |
| RefusedCertificate | Resolved{Rejected} |
| Refused | Refused |
| Exhausted | Residual{Compute} |
| Stalled | Residual{NoKnownAnswer} (**review**: no rule applies, so this is not a budget cause) |
| UndeterminedBudget | Residual{Compute} with price Unknown (**review**) |

## multipath_iterator TerminalKind (`multipath_iterator.rs:416`)

| label | variant |
|---|---|
| ExactRepair | Resolved |
| StabilizedSurvivor | Residual{NoKnownAnswer} |
| OpenObstruction | Residual{NoKnownAnswer} |
| DetectorInadequate | Residual{NoKnownAnswer} |
| NoRule | Residual{NoKnownAnswer} |
| RequiresLift | Residual{NoKnownAnswer} |
| Refused | Refused |
| BudgetExhausted | Residual{Compute} |
| Cancelled | Stopped |

## Not mapped, on purpose

`omega_wdp::coda::types::TerminalKind` (`Authorized`, `ClosedResidual`, `Refused`) is authority vocabulary. A context operation never authorizes anything (AuthorityEffect None), so no ContextOutcome variant corresponds to `Authorized`, and BS-05's test refuses any attempt to add one.
