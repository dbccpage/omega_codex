---
name: techne-sprint-execution
description: "Orchestrates agile sprint execution, task breakdown, burn-down tracking, and blocker escalation."

operad_source_colours: ["State"]
operad_target_colour: "State"
operad_arity: 1
operad_residual: "unknown"
---

# `techne-sprint-execution`

**AuthorityEffect:** `None`.
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`
**Shared Laws:** [sprint_gates.md](../_shared/sprint_gates.md#hard-gates).

## Pre-Execution Hard Block

Never write code before planning and review are green:

```bash
python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
  --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage review --check-git
```

## Fast Anti-Slop Story Loop

Execute each story on branch `sprint-{NNN}` (never `main` or `master`):

1. **Test-First Implementation:** Write failing negative-control and happy-path tests (`techne-code-soviet-builder`), then implement minimal Clean Architecture code (`techne-software-dev-manager` / language specialists).
2. **Targeted Execution:** Run scoped tests only (`pytest <file> --basetemp=scratch/pytest_tmp`, `cargo test --locked -j 1 -p <crate>`, or `npm test`).
3. **Automated Quality & Anti-Slop Gate:** Run `techne-software-qa-manager` and:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --diff-base origin/main
   ```
   Zero tautologies, zero silent skips, zero naked `.unwrap()`, zero `as any`, zero missing RLS.
4. **Mutation Witness:** Inject one fault into a critical predicate (`techne-mutation-evidence-custody`), confirm the named tests fail, restore cleanly (0 residue), and re-run green.
5. **Evidence Receipt (`No path = No credit`):** Save concrete logs/outputs to `omega_engine_ppo/plans/sprints/{NNN}/evidence/STORY-{NNN}-XXX_receipt.txt`.

## Sprint Completion & Exit Gate

1. Verify every claimed deliverable exists in code (`completion.md` never copies unverified plan text).
2. Write `completion.md` with `## Story Completion`, `## Quality Gates`, and non-empty `evidence/` paths.
3. Run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
     --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage execution --check-git \
     --receipt-out omega_engine_ppo/plans/sprints/{NNN}/evidence/execution_gate_receipt.json
   ```
4. Hand off to `/techne-sprint-devops-review {NNN}`.

## References

- [`instructions.md`](references/instructions.md) — detailed execution, Rust/DB/Web rules, and evidence standard
- [`agent-progress-monitoring.md`](references/agent-progress-monitoring.md) — parallel subagent tracking
- [`example-session.md`](references/example-session.md) — compact execution transcript
