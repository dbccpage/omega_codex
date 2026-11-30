# DAG version 2 planning package

The [current evidence and pilot repair](evidence_repair_2026_11_29.md) records
the refreshed graph bindings, taxonomy and three-page reader edition.

**Status:** Planning only. **AuthorityEffect:** None.
**Packaged:** 26 November 2026.

This package places Gemini's master and five companion plans, synchronized
with version 2 and the three-page Algebrica-style pilot, under Git review.
The original planning folder and its frozen inputs remain unchanged.
This PR may merge after required checks pass. The user will then task
Gemini to review the merged plans and handoff and go into implementation;
the planning-only label applies to this PR's contents.

Start with the [Gemini handoff](GEMINI_HANDOFF.md), then the
[master plan](implementation_plan.md). The pilot covers exactly DER-52,
DER-49 and OWE-3665. Its comprehension and correction checks are proposed
evaluations; no pilot pages or successful evaluation results are delivered
by this PR.

## Reading order and document roles

| Document | Role |
| --- | --- |
| [Gemini handoff](GEMINI_HANDOFF.md) | Next steps, skill orchestration and scope boundaries. |
| [Master](implementation_plan.md) | Current delivery proposal and all 25 atlas preservation inputs. |
| [Version 2](implementation_plan_v2.md) | Recorded investigation, evidence and decision rationale. |
| [Plan 01](plan_01_sagas_and_schema_blueprint.md) | G0-G5 slices, records and migration boundaries. |
| [Plan 02](plan_02_tdd_and_verification_attack.md) | T1-T10, including T7-CMP and T7-COR. |
| [Plan 03](plan_03_parallel_swarm_models_and_skills.md) | Bounded coordination using existing runtime mechanisms. |
| [Plan 04](plan_04_codex_adversarial_review_workflow.md) | Review packets, findings and integration review. |
| [Plan 05](plan_05_review_round1_critique_and_llm_ergonomics.md) | Contradiction dispositions and pilot decision. |
| [Earlier source plans](implementation_plan_v2_inputs/implementation_plan.md) | Six frozen editions, retained as historical inputs. |
| [Investigation prompt](source_prompt.txt) | Verbatim user-supplied scope and review requirements. |
| [Heat-map exhibit](dag_heatmap_review.html) | Existing static review snapshot, preserved unchanged. |
| [Cognitive work network blueprint](../../cognitive_work_network_blueprint.md) | Earlier separate product proposal from this chat; not additional DAG pilot scope. |

Version 2 records the original investigation. The synchronized master and
Plans 01-05 carry its reconciled delivery proposal and the later pilot
addendum. Where an earlier source plan conflicts, use that recorded
disposition rather than reviving the earlier schedule or architecture.
A new unresolved disagreement belongs in the decision ledger.

## Source custody and editions

Gemini authored the original planning suite. The user directed its review
and revision; Codex performed the version 2 investigation, synchronization,
pilot planning and Git packaging. This is process attribution, not a claim
to authorship of the external research cited by the plans.

The initial capture at commit 1ffe1f9c7ca2701e7f8e30fb5d23d0ddae8d7f77
copied the six live plans, version 2, six frozen source plans and HTML
exhibit byte for byte from Gemini planning session
f26809f8-ab89-47c4-b8d6-cc9d82b15ee1. The six live plans now include the
PR #592 review corrections described below. Their initial captured
editions remain in Git history.

Version 2, the six frozen source plans and HTML exhibit remain unchanged.
The prompt remains a verbatim user attachment. The blueprint remains
identical to commit 25f6b6b2db89bb77b968e6746528e0d95a805cb0.
Those ten artifacts retain their original bytes and source limits.
No Gemini metadata or unrelated local files are included.

The investigation's review pin is
c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e.
The packaging branch starts from refreshed main at
35edeff58136b1f9ec29797c020443b10e668858.
These are different editions. Counts, edge states, theorem scope and
historical checkout descriptions inside the captured documents refer to
their stated editions. Packaging does not refresh those findings.
Reconcile the implementation baseline before any subsequently authorized
implementation.

The [horizontal heat-map requirement and atlas inventory](implementation_plan.md#atlas-preservation-and-the-first-reader-release)
remain part of G0 and T7. This PR does not modify or duplicate the 25 loose
atlas files, their historical manifests, DAG records, derivations, Lean,
Rust or application code.

## Historical links and exhibit limits

The preserved report's source register contains a workstation-specific
attachment link. Use the portable [prompt copy](source_prompt.txt) here.
Frozen inputs also retain original workstation and conversation links as
historical citations; they are not portable navigation targets. Current
suite links and pinned Git source links are the review entry points.

Download or open the HTML exhibit locally to inspect the existing snapshot;
GitHub's file view does not execute it. It retains a hardcoded worktree atlas
link and an edition-wide edge-status statement. Its parameterization and
source-derived status display are future work already identified by the
master plan. It is not the implemented three-page pilot or a deployed site.

No Algebrica prose or figure collection is imported. The plans record its
design influence and source references. External authors, result identity,
source edition, local contribution and rights remain separate fields in
the proposed model.

## Review corrections

- Restore all ten version 2 transition fields in Plan 01, including
  necessity/choice/debt, competitors and a distinguishing test.
- Require T10 when publication, stale-patch, migration or recovery
  mechanisms first change. G5 retains only optional storage/scale trials.
- Predeclare the T7-CMP human cohort, completion/comparison minimums,
  missing-data rules and median aggregation; insufficient data is
  inconclusive. Automated checks do not substitute for human responses.
- Distinguish this planning PR from Gemini's subsequent review-and-go
  implementation task. Use the merged repository plans for that task.

## Verification scope

Review this as a documentation and source-preservation change. Applicable
checks are the exact path diff, byte equality of copied artifacts, current
suite links and anchors, the 25-file inventory, pilot scope and proposed
acceptance criteria. Historical inputs stay frozen during formatting checks.

Initial packaging checks at 1ffe1f9c7 passed: 16 artifacts matched sources byte
for byte; 97 local links, 14 anchors and 58 pinned repository references
resolved; all 25 loose atlas files were unchanged. The two new guide and
handoff documents passed Markdown lint. None of the 19 candidate paths
matched a REQUIRED build gate in the current catalog.

No local Lean/Rust replay, human comprehension study, correction experiment
or implementation is claimed by these documentation checks. Hosted PR
statuses are recorded separately at the exact candidate head; they do not
establish the future T1-T10 acceptance cases. The GitHub skill's legacy
omega_engine_operations.use_cases.cicd.republication_checklist_gate
module is unavailable in this checkout; it is not a passing check.
Current repository guidance in [CONTRIBUTING.md](../../CONTRIBUTING.md)
and [AGENTS.md](../../AGENTS.md) governs documentation-only verification.
