# Sprint Pivot Process

`AuthorityEffect: None.` Reference for [`techne-sprint-planning`](../SKILL.md).

## When to Pivot vs Adjust

- **Pivot Required:** Production incident, invalidating discovery, or user redirect that breaks the original sprint goal.
- **No Pivot Needed:** Story reordering, clarified ACs, or small additive tasks within the original goal.

## Protocol

1. Preserve the original `sprint_{NNN}_plan.md` history in git.
2. Document the pivot in `omega_engine_ppo/plans/sprints/{NNN}/0_planning_documents/pivot.md` (original goal, new goal, reason, deferred/added stories, user approval).
3. Update `sprint_{NNN}_plan.md` and `quality_gates.md` to reflect the revised stories, ensuring every added story meets the Test Requirements contract.
4. Re-run `sprint_gate_verifier --stage planning` and re-approve via `/techne-sprint-planning-review {NNN}`.
