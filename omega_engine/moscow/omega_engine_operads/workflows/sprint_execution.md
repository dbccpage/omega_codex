# Workflow: Sprint Execution

**Stage:** 3 of 6 (`techne-sprint-execution`)
**Roles:** `techne-sprint-manager`, `techne-software-qa-manager`, `techne-software-dev-manager`, domain specialists, `blackrod`
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`

## Protocol

1. **Pre-Execution Gate:** Verify branch `sprint-{NNN}` and `review.md` `Status: APPROVED` via `sprint_gate_verifier --stage review --check-git`.
2. **Per-Story Fast Quality Loop:**
   - Implement scoped changes with explicit negative/failure paths (TDD via `techne-code-soviet-builder`).
   - Run targeted tests (`pytest --basetemp=scratch/pytest_tmp` / `cargo test --locked -j 1` / `npm test`).
   - Run `techne-software-qa-manager` and `sprint_gate_verifier --diff-base origin/main` (0 anti-slop errors).
   - Record at least one mutation witness (`techne-mutation-evidence-custody`) on critical predicates.
   - Save concrete verification output under `evidence/STORY-{NNN}-XXX.*` (**No path = No credit**).
3. **Emit `completion.md` & Verify:** Record every story disposition and run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage execution --check-git --receipt-out omega_engine_ppo/plans/sprints/{NNN}/evidence/execution_gate_receipt.json
   ```
4. **Handoff:** Proceed to `/techne-sprint-devops-review {NNN}`.
