# Execution Instructions

`AuthorityEffect: None.` Reference for [`techne-sprint-execution`](../SKILL.md).

## 1. Branch, Worktree & Authority Rules

- Verify `git rev-parse --abbrev-ref HEAD` matches `sprint-{NNN}` (never `main` or `master`).
- Stage named sprint paths only (`git add <explicit paths>`); never run `git add -A` or `git add .`.
- Developer agents cannot cancel approved sprints; cancellations require explicit human/Blackrod approval recorded in `1_issues/`.

## 2. Per-Story Lifecycle

`TODO -> IN_PROGRESS -> QA_AND_MUTATION -> EVIDENCE_RECORDED -> DONE_WITH_RECEIPT`

1. **Scaffold First (Rust):** Pre-create declared child module files before running `cargo test --locked -j 1 -p <crate>`.
2. **Test Quality (`techne-code-soviet-inspector` + `sprint_gate_verifier`):**
   - Scan touched code with `python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --diff-base origin/main`.
   - Confirm `techne-test-silent-skip-detector`, `techne-ast-anti-mock-and-facade-auditor`, and `techne-silent-failure-hunter` report zero findings.
3. **Database / Supabase Migrations (when touched):**
   - Verify up + down migrations cleanly on a local DB, confirm `ENABLE ROW LEVEL SECURITY` on new tables, and run both authorized and unauthorized negative-control queries.
4. **Web / Vercel (`anomalon_web`, when touched):**
   - Update `web_dependencies.json` (`python -m omega_engine_operations.use_cases.cicd.pr_fast_gate --write-web-deps` if external imports changed) and pass `pr_fast_gate --web-only`.
5. **Verification Before Completion:** Reproduce failure -> apply fix -> verify expected behavior + negative control -> kill 1 mutation -> record concrete artifact under `evidence/`.

## 3. Evidence Artifact Standard

Each `evidence/STORY-{NNN}-XXX_receipt.txt` must record:
- Story ID and git commit/working-tree scope
- Exact files modified
- Commands executed, exit codes, and pasted pass/failure counts
- Mutation witness (fault injected, failing tests observed, clean restore confirmed)

## 4. `completion.md` Verification

Never mark an AC `N/A` or `DONE` without checking its literal target on disk. Run:

```bash
python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
  --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage execution --check-git \
  --receipt-out omega_engine_ppo/plans/sprints/{NNN}/evidence/execution_gate_receipt.json
```
