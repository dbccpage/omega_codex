# Workflow: Sprint DevOps Review

**Stage:** 4 of 6 (`techne-sprint-devops-review`)
**Roles:** `techne-sprint-devops-review`, `techne-run-tests`, `human-promotion-firewall`
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`

## Protocol

0. **Blackrod Enforcement Pre-Gate (`1_issues/blackrod_action_report.md`):**
   - If `blackrod_action_report.md` holds `BLOCK_APPROVAL`, `FORCE_FIXES`, `STRIP_DONE_CREDIT`, `QUARANTINE`, `ROLLBACK`, or `ESCALATE_TO_SVP`, `sprint_gate_verifier --stage devops` refuses progression with `BLACKROD_ENFORCEMENT_BLOCK`.
   - **Mitigation Path A (Fix + Proof):** Remediate the defect, write the non-empty witness under `evidence/`, preserve the hold under `## Prior Enforcement History`, update `## Enforcement Decision` to `NO_ACTION`, and link the proof under `## Resolution Evidence`. Clearing to `NO_ACTION` without a real `evidence/` file fails closed (`BLACKROD_MITIGATION_MISSING_EVIDENCE`).
   - **Mitigation Path B (Human Override):** Set `## Enforcement Decision` to `ARCHITECT_OVERRIDE` and state why under `## Architect Override Rationale`.
1. **Repo & Local CI Gates:**
   - Run `python -m omega_engine_operations.use_cases.cicd.pr_fast_gate --base origin/main` (and `--web-only --release-candidate` for P3 web release candidates).
   - Run `python -m omega_engine_operations.entrypoints.local_ci` + `local_ci_receipt_verifier` when core crates or release boundaries are touched.
   - Run `cargo fmt --check` and `cargo clippy -j 1 -p <crate> --all-targets -- -D warnings` on touched Rust crates.
   - Run `check_host_parity.py`, `validate_operad.py`, and `rule_gate.py` when skills/rules/operads are touched.
2. **Platform Deploy & Receipt Checks:** Verify and record explicit receipts (or `N/A -- <reason>`) in `devops_review.md` for:
   - **Vercel** (`anomalon_web` build, `web_dependencies.json` freshness, preview URL, rollback ID)
   - **Render** (`render.yaml` `--locked` release build, `/healthz` 200 on SHA, spend-cap check, rollback SHA)
   - **Supabase** (local reset/down-migration, `ENABLE ROW LEVEL SECURITY` + negative-control test, no client service-role key, PITR checkpoint)
   - **CircleCI** (if `.circleci/config.yml` active: canonical command parity, pinned images, receipt archived)
3. **Human Promotion Fence:** Agents emit `SPRINT_DEVOPS_REVIEW: PASS` and receipts only; human author promotes to prod.
4. **Exit Gate:** Run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage devops --receipt-out omega_engine_ppo/plans/sprints/{NNN}/evidence/devops_gate_receipt.json
   ```
5. **Handoff:** Proceed to `/techne-sprint-retrospective {NNN}`.
