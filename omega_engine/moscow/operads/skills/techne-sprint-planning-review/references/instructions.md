# Planning Review Instructions

`AuthorityEffect: None.` Reference for [`techne-sprint-planning-review`](../SKILL.md).

## Procedure

1. **Run Planning Verifier:**
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
     --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage planning
   ```
   If `REFUSED`, return to `/techne-sprint-planning {NNN}` with exact findings.

2. **Check Orphaned Sprints (Advisory):**
   Scan `omega_engine_ppo/plans/sprints/` for folders with `review.md` (`APPROVED`) and no `retrospective.md`. Mention briefly in `review.md` without blocking.

3. **Product Owner & Capacity Review:**
   Confirm every story has clear ACs, ordered dependencies, and `<= 20` pts target (`<= 30` max).

4. **Soviet Inspector Audit (BLOCKING):**
   Run `/techne-code-soviet-inspector` across each story's `Test Requirements` and any pre-existing test files touched. Veto missing failure paths, tautologies, or vague paths.

5. **Blackrod Quality & Deploy Gate Review:**
   Confirm `quality_gates.md` specifies applicable Rust/Python/Web checks, mutation targets, and explicit Vercel/Render/Supabase/CircleCI dispositions. For authority/contract-touching sprints, require contract corpus checks and `GovernanceRecord` readiness.

6. **Emit `review.md` and Verify:**
   Write `omega_engine_ppo/plans/sprints/{NNN}/review.md`, then run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
     --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage review
   ```
   If blocked by systemic defect, record an issue under `1_issues/`.
