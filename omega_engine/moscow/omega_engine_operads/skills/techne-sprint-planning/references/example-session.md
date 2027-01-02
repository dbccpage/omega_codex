# Example Planning Session

`AuthorityEffect: None.` Reference for [`techne-sprint-planning`](../SKILL.md).

```text
User: /techne-sprint-planning 138

1. Pre-gate: git log --oneline --grep="sprint-138" -> 0 hits. Created branch sprint-138.
2. Copied 000_sprint_template -> omega_engine_ppo/plans/sprints/138/.
3. Captured baseline in 0_planning_documents/discovery.md (git status clean, pr_fast_gate --plan selects web + engine).
4. Authored sprint_138_plan.md (8 pts, fullstack-prod), kickoff.md, quality_gates.md (Vercel + Render PASS targets; Supabase + CircleCI dispositioned).
5. Verified with:
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
     --sprint-dir omega_engine_ppo/plans/sprints/138 --stage planning
   -> SPRINT_GATE_VERIFIER: PASS (stage=planning errors=0 warnings=0)

NEXT: Run /techne-sprint-planning-review 138
```
