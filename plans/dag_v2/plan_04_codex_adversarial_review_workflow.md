# Plan 04 — Exact-Edition Review and Findings Workflow

**Status:** Planning only — synchronized with version 2 on 26 November 2026.  
**AuthorityEffect:** None. This PR changes planning documents only; it does not implement or run the proposed system. The user authorized this PR's merge after required checks pass.  
**Execution handoff:** After merge, Gemini reviews this version 2 suite and the [handoff](GEMINI_HANDOFF.md), then implements under the user's review-and-go task. Planning status describes this PR, not a permanent stop on that subsequent authorized work.  
**Pilot addendum:** Three original Algebrica-style pages for DER-52, DER-49 and OWE-3665; T7-CMP/T7-COR are proposed checks, not performed results.  
**Controlling design:** [Version 2](implementation_plan_v2.md), including its late companion-plan reconciliation.  
**Review baseline:** `c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e`; this is a pinned review edition, not a claim about today's `origin/main`. Re-pin the implementation base before executing any future slice.  

**Master:** [Master plan](implementation_plan.md). **Acceptance cases:** [Plan 02](plan_02_tdd_and_verification_attack.md).  
The [frozen earlier workflow](implementation_plan_v2_inputs/plan_04_codex_adversarial_review_workflow.md) remains historical. This workflow applies to bounded slices selected under G0–G5; it does not assume 31 PRs or a specific cloud/model provider.

## 1. Review sequence

1. Select the exact candidate snapshot, task, changed public behavior and applicable T1–T10 cases.
2. Run or reuse the smallest relevant checks under the repository's build rules. Record the distinction between reused evidence, fresh execution and unrun tests.
3. Prepare a bounded packet with exact source versions, scope, preserved behavior, unresolved questions and fetchable evidence.
4. Obtain adversarial criticism of correctness and failure modes, followed by constructive review of repairs, interfaces and missing tests where the slice warrants both roles.
5. Give every finding an evidence-bound disposition. Batch compatible repairs and review the changed candidate, including their interactions.
6. Before any separately authorized publication or merge, validate the exact candidate and all relevant required gates. Explicit merge authorization remains necessary.

No source edit, model response, review vote or absence of reported findings automatically establishes mathematical support. Routine repairs within an authorized slice proceed; material changes of scope or claim remain decisions. This PR delivers planning documents without running the proposed system. The user authorized review, repair and merge after required checks pass; Gemini receives a separate post-merge review-and-go implementation task.

## 2. Review packet contract

A packet identifies base, candidate revision or immutable snapshot manifest, changed paths, task/criterion, relevant interfaces, dependency context, terms, source/evidence links and explicit review limits. Unrelated dirty work is not silently included. A commit-bound review uses committed bytes; an allowed uncommitted candidate requires an exact scoped content manifest that can be rechecked. Refuse an ambiguous or changing target.

The 24,000 estimated-token review ceiling is a proposed envelope limit, not a promise that all possible changes fit. Include the counting method and count the final serialized packet. Required source or warnings that do not fit cause a split into separately identified review slices or an explicit refusal. Each code slice declares exactly which changes are inline and which need a further packet; none are silently excluded from the claimed review.

For bulk generated data, provide counts, byte totals, source/derivation identities, content-root digest, relevant validation receipts and selected examples. An exact revision-bound manifest lists every omitted path and digest and is fetched/paginated outside the envelope when necessary. Two sample diffs and a Merkle root do not prove semantic validity of an entire generated set. Review coverage records what was actually inspected.

On passed checks, summarize command, exit code, counts, input identity and limits; link raw logs by identity. On failure, include a bounded diagnostic tail, with the complete log retrievable. A 60-line diagnostic target does not permit hiding the causal failure.

Packet code is a proposed tool until implemented and checked. Reuse existing packet and review infrastructure where possible. `PBNF` is a planning alias for a versioned contract; `TBNF` keeps its existing wire meaning.

## 3. Review roles and evidence independence

The adversarial role seeks concrete counterexamples, stale evidence, missing dependencies, bypasses and unsafe composition. The constructive role checks whether the proposed repair addresses the cause, preserves required behavior and improves a real task at reasonable cost.

Give each reviewer the exact target and necessary evidence, and report shared inputs/checkers/infrastructure. Separate actors, providers or model families can diversify criticism without establishing statistical independence. An independent reconstruction should obtain/check the relevant evidence by a separately specified path.

A finding names the claim or invariant, exact source/edition, trigger, observed or source-derived behavior, consequence and minimal discriminator. Mathematical disagreements may use a valid proof/countermodel and exact scope; requiring runnable stdout for every architectural or mathematical finding would exclude legitimate evidence.

## 4. Invariant checklist by touched seam

| Area | Required review question | Tests |
| --- | --- | --- |
| Correspondence and Terms | Does the evidence establish this exact claim? Are terms actually supplied, transported or discharged by the stated inference? Is catalog membership wrongly treated as supply? | T1. |
| AND-OR support | Are premises within a route conjunctive and routes alternatives? Are unsupported cycles excluded and deletion effects distinguished from refutation? | T2/T4. |
| Boundary-aware support | Are internal-only coverage and conditional support with reviewed external premises reported separately? Are inference and correspondence reviewed rather than inferred from hashes? | T1/T2. |
| Obligation outcome | Does the result meet the exact positive/negative/partial/conditional criterion? Does remaining bridge debt stay visible? Is a countermodel demanded only when appropriate? | T2/T8. |
| Presentations and transition | Are transport, equivalence, history and reading order separated from derivation? Are preservation/loss, composition and necessity/choice/debt explicit? | T3/T8. |
| Incremental and concurrent changes | Does validation include remote cycles, supplier consumers, read/write dependencies and interactions of individually valid proposals? | T4/T10. |
| External credit and rights | Are work/edition/result identities distinct, sources and local roles preserved, and unknown permissions limited to metadata? | T5. |
| Packets and compression | Does the final envelope fit, are required terms visible, are omissions fully fetchable at the same revision, and do allowed updates preserve any claimed summary sufficiency? | T6. |
| Atlas/UI | Are all 25 loose atlas files preserved with their native formats and foundational behavior? Does the horizontal heat-map entry view reach all four media, Connections and Receipts honestly? | T7 including T7-CMP/T7-COR. |
| Source custody and rollback | Are old snapshots, failed attempts, aliases and receipts preserved; is publication atomic; can views rebuild and consumers survive migration? | T10. |
| Runtime and evidence | Is model output untrusted until checked; is evidence lineage explicit; are useful outcomes measured with failed branches and costs included? | T9. |

Conditional SQL/framework reviews apply only after that option is selected. Zero-NULL/array style rules are not substitutes for data-dependency analysis, graph soundness or recovery behavior.

### Editorial pilot review gates

Review the [three-page pilot](implementation_plan.md#three-page-algebrica-style-pilot) for DER-52, DER-49 and OWE-3665 as a bounded G0/G1 and G4 slice. Retain the horizontal heat map and all 25 atlas originals. No separate CMS, platform fork or bulk article conversion is part of this proposal.

The packet identifies each substantive paragraph, example, figure/caption and its exact claim sections, source editions, evidence scope, credits and generated consumers. An accurate manifest is necessary but cannot establish that prose or an illustration is mathematically faithful. Review the interpretation itself and keep material limitations beside the affected explanation.

Adversarial checks must attempt these failures: attribute DER-52's Rust pairwise checks to the Lean theorem; present DER-49's broad manuscript assertion as verified because its cited file exists; turn OWE-3665's counterexample into positive bridge closure; treat a conceptual link as a proof premise; or retain a positive label after a source-scope correction. Each must be rejected or visibly corrected. A known mismatch page may be released as an audit/discrepancy presentation, never as a positive proof without matching reviewed evidence.

Require the T7-CMP answer rubric, predeclared cohort/completion/comparison thresholds and aggregation unit, paired-condition human responses with all attempts, correctness and timing separated, and author/reviewer effort. An undersized or selectively completed sample is inconclusive, not a pass. Require the T7-COR independently specified affected-output set, observed invalidation/review/rebuild evidence and preserved historical outputs. A missed caption/export or fabricated credit blocks expansion. A small pilot's zero observed errors is not a general guarantee.

A reviewer may accept a manually scoped pilot without waiting for all backend migrations, provided its correspondence and dependencies are explicit. Any automated source-change handling remains a proposed capability until checked. The 25% time target is conditional on correct answers and does not override semantic failures.

## 5. Finding disposition and bounded rounds

| Disposition | Required record |
| --- | --- |
| ACCEPT_AND_FIX | Reproduced or otherwise evidenced defect, minimal repair, relevant regression/negative control and exact post-fix evidence. A prose-only correction uses an appropriate diff/source check. |
| DISPUTE_WITH_EVIDENCE | Exact target version, relevant guard or terms, and a proof, countermodel, source witness or reproducer that addresses the finding. A stale-target disagreement names both editions. |
| DEFER_WITH_SCOPE | Valid improvement outside the current slice, reason, owner/next milestone and tracked record. A correctness/security/data-loss blocker is not made acceptable by relabelling it deferred. |
| UNRESOLVED_DECISION | Competing claims and evidence, consequences and the smallest discriminating check. Escalate a material claim/scope choice rather than inventing agreement. |

Batch compatible fixes, then inspect their union. Do not claim all future occurrences of a defect class are prevented by one regression. A proposed lesson/checklist addition does not authorize memory writes or messages to other people.

Use a bounded review budget agreed for the slice. The default planning pattern is an initial review, a repair/review round and a third decision checkpoint if blocking disagreement remains. At the checkpoint, preserve unresolved findings and choose a smaller discriminating task or seek the required material decision. Budget exhaustion is not a pass.

## 6. Integration, builds and final review

Recheck source identity immediately before using a review result. Relevant sources, dependencies, toolchain and flags determine reuse, not merely a matching branch name. Validate a composed graph candidate against whole-store invariants until an equivalent incremental method is demonstrated.

Before Cargo/Lake, check active jobs and matching completed receipts. Reuse valid evidence and run at most one heavy build. Full workspace/Lake runs are reserved for explicit requests or changed required gates with no matching result. New reviews, waves and merge commits do not automatically justify a rebuild.

A merge-ready report identifies the exact candidate, addressed and unresolved findings, actual checks and limitations. Permission to plan, implement or open a PR is not permission to merge. Hosted/remote checks are reported only when actually observed for that candidate.

## 7. Reader and planning completion

The [master inventory](implementation_plan.md#inventory-of-files-directly-under-atlas) and [reader acceptance](implementation_plan.md#acceptance-checks-for-the-reader) are mandatory review references. Preserve all 25 originals and the horizontal heat-map UI through every slice; optional treemap/3D/dashboard work follows the thin reader.

For this synchronization, review consists of six-document diff, link/anchor and consistency checks, exact atlas inventory coverage and preservation of version 2, its frozen inputs and the existing HTML exhibit. Future runtime tests and theorem replays remain unrun.
