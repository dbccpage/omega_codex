# Workflow: Sprint Planning Review

**Stage:** 2 of 6 (`techne-sprint-planning-review`)
**Roles:** `oikonomia-product-manager`, `techne-code-soviet-inspector`, `blackrod`, `techne-sprint-manager`
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`

## Protocol

1. **Structural Gate:** Run `sprint_gate_verifier --stage planning`. Refuse immediately on missing `discovery.md`, unfilled placeholders, `> 30` points, or missing test specs.
2. **Product Owner Scope Check:** Confirm sprint goal is achievable by the committed stories and priorities/dependencies are sound.
3. **Soviet Inspector Gate (BLOCKING):** Run `/techne-code-soviet-inspector` on proposed test requirements. Veto weak assertions, missing failure paths, or missing negative controls.
4. **Blackrod Quality & Deploy Gate:** Verify `quality_gates.md` covers Rust/Python/Web checks and Vercel/Render/Supabase/CircleCI dispositions.
5. **Emit `review.md` & Verify:** Record `Status: APPROVED` (or `CHANGES_REQUESTED` / `BLOCKED`) and run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage review
   ```
6. **Handoff:** When `APPROVED`, proceed to `/techne-sprint-execution {NNN}`.
