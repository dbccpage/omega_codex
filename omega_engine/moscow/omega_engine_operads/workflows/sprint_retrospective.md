# Workflow: Sprint Retrospective

**Stage:** 5 of 6 (`techne-sprint-retrospective`)
**Roles:** `techne-sprint-retrospective`, `techne-sprint-manager`, `blackrod`
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`

## Protocol

1. **Pre-Retrospective Gate:** Run `sprint_gate_verifier --stage devops`. Block if `completion.md` or `devops_review.md` is missing or failed.
2. **Metrics & Test Quality Audit:** Record planned vs delivered points, `techne-code-soviet-inspector` VETO/anti-slop/mutation counts, and concrete lessons.
3. **Cleanup Stopping Rule:** If 0 code/content defects remain, record termination and do NOT create `{NNN}-0`. Only create `{NNN}-0` for specific unresolved defect rows.
4. **Learning & Parity Check:** Run scoped `auto-learn` / `check_host_parity.py` if skills or rules changed; record commit hash or `none` under `## Meta-Learning`.
5. **Emit `retrospective.md` & Commit Explicitly:** Stage named sprint paths only (never `git add -A`) and run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage retrospective
   ```
6. **Handoff:** Proceed to `/techne-sprint-vp-briefing {NNN}`.
