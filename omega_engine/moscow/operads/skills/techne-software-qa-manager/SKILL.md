---
name: techne-software-qa-manager
description: "Run the QA gate chain. Test inspector veto, silent-skip detection, docstring audit, red team, repair loop."
status: active
invocation: entry
authority_effect: none
operad_source_colours: ["Code", "Audit", "Receipt"]
operad_target_colour: "Audit"
operad_arity: 3
operad_residual: "unknown"
---

# `techne-software-qa-manager`

**AuthorityEffect:** `None`. Master QA orchestrator enforcing deterministic anti-slop scans, falsifying test vetoes, mutation checks, and bounded auto-repair.

## 1. Five-Stage QA Verification Chain

1. **Stage 1 — Static Anti-Slop & Boundary Scan:**
   - Run `python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --diff-base origin/main` (catches Python AST tautologies/empty tests/bare excepts/`sys.path.insert`/mock-only assertions, Rust naked `.unwrap()`/unreasoned `#[ignore]`, TS `@ts-ignore`/`as any`/client secrets, SQL missing RLS).
   - Run `techne-contract-docstring-import-boundary-auditor` and `techne-silent-failure-hunter` on touched modules.
2. **Stage 2 — Soviet Inspector & Anti-Mock Veto (Repair Budget `N <= 3`):**
   - Run `techne-code-soviet-inspector`, `techne-test-silent-skip-detector`, and `techne-ast-anti-mock-and-facade-auditor`.
   - On `VETO`: dispatch failing code/tests to `techne-code-soviet-builder` (max 3 repair rounds). If defects remain after 3 rounds, emit `REFUSED`.
3. **Stage 3 — Small-Batch Execution & Mutation Witness:**
   - Run targeted tests only (`python -m pytest <file> --basetemp=scratch/pytest_tmp -v`, `cargo test --locked -j 1 -p <crate>`, or `npm test` — never whole-monorepo sweeps).
   - Run `techne-mutation-evidence-custody`: inject 1 fault per critical predicate, verify the intended test turns red, restore cleanly (0 residue).
4. **Stage 4 — CI & Architecture Parity:**
   - Confirm `python -m omega_engine_operations.use_cases.cicd.pr_fast_gate --base origin/main` passes selected lanes and `techne-ast-cochain-exactness-enforcer` reports 0 Clean Architecture inward-dependency leaks.
5. **Stage 5 — Adversarial Red Team Audit:**
   - Run `omega-old-man-red-team` / `techne-qa-pr-reviewer` on the final candidate diff before emitting `SoftwareQaReceiptV1`.

## 2. Hard Invariants

- **Small-Batch Only:** Run scoped test files/crates during iteration; leave full batteries to CI/release lanes.
- **Direct Gate First:** Reproduce the named failing gate before running aggregate CI.
- **No Unchecked Skips or Fake Green:** Any skipped test without `# skip-reason:` or missing negative control triggers immediate `REFUSED`.
