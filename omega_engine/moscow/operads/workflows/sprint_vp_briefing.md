# Workflow: Sprint VP Briefing

**Stage:** 6 of 6 (`techne-sprint-vp-briefing` -> conditional `techne-sprint-svp-briefing`)
**Roles:** `techne-sprint-vp-briefing`, `techne-vp`, `blackrod`, `techne-svp`
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`

## Protocol

1. **Pre-Gate:** Verify `completion.md`, `devops_review.md`, and `retrospective.md` via `sprint_gate_verifier --stage retrospective`.
2. **Blunt Audit & Risk Score:** Verify every claimed `DONE_WITH_RECEIPT` story against its `evidence/` artifact, inspect architecture/firewall drift, and score risk in `[0.00, 1.00]` in `vp_briefing.md`.
3. **Enforcement & Escalation:**
   - `Risk Score <= 0.7`: route any fixes to `1_issues/blackrod_action_report.md` and mark `Status: COMPLETED_SADC_VP` (never `COMPLETED`; human/Blackrod promotes).
   - `Risk Score > 0.7`: invoke `/techne-sprint-svp-briefing {NNN}`, emit `1_issues/vp_escalation_to_svp.yaml` + `1_issues/svp_briefing.md`, and append to `omega_engine_ppo/svp_council_escalation_ledger.yaml` for `L3_logos_techne`.
4. **Final Closure Gate:** Run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage archive --receipt-out omega_engine_ppo/plans/sprints/{NNN}/evidence/archive_gate_receipt.json
   ```
