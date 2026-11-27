# Plan 03 — Bounded Coordination and Existing Runtime Integration

**Status:** Planning only — synchronized with version 2 on 26 November 2026.  
**AuthorityEffect:** None. This PR changes planning documents only; it does not implement or run the proposed system. The user authorized this PR's merge after required checks pass.  
**Execution handoff:** After merge, Gemini reviews this version 2 suite and the [handoff](GEMINI_HANDOFF.md), then implements under the user's review-and-go task. Planning status describes this PR, not a permanent stop on that subsequent authorized work.  
**Pilot addendum:** Three original Algebrica-style pages for DER-52, DER-49 and OWE-3665; T7-CMP/T7-COR are proposed checks, not performed results.  
**Controlling design:** [Version 2](implementation_plan_v2.md), including its late companion-plan reconciliation.  
**Review baseline:** `c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e`; this is a pinned review edition, not a claim about today's `origin/main`. Re-pin the implementation base before executing any future slice.  

**Master:** [Master plan](implementation_plan.md). **Review:** [Plan 04](plan_04_codex_adversarial_review_workflow.md).  
The [earlier model/skill roster](implementation_plan_v2_inputs/plan_03_parallel_swarm_models_and_skills.md) is a historical option catalogue. Fixed provider/model names, worker counts, cloud topology, pricing and claimed throughput are not adopted capacity commitments.

## 1. Coordination model

Extend existing proposal, lease, ledger and runtime ports before considering a new orchestration framework. Separate proposal generation, verification, review and authorized publication. An LLM can propose a status; host checks must establish the recorded evidence and correspondence.

Limit work in flight by review and integration capacity. Begin with the smallest useful set of independent slices, measure queue age and rejection causes, and adjust concurrency from evidence. Do not make agent count a success metric. No agents, cloud jobs, skills or external messages are started by this planning edit.

## 2. Work ownership and milestones

| Lane | Scope | Dependencies and acceptance |
| --- | --- | --- |
| A — Support and gate interpretation | Compiler correspondence, real term supply, route rules and typed obligation outcomes. | G1, T1/T2; coordinate changes to schema, gate and consumers. |
| B — Source and query records | Immutable versions, locators, source/credit records, impact/reproduction indexes and snapshot publication. | G2/G3, T4/T5/T6/T10; physical database replacement remains deferred. |
| C — Reader | Horizontal heat map, filtered node list, four media plus Connections/Receipts and atlas originals. | G0 then G4, T7 including T7-CMP/T7-COR for the three-page pilot; all 25 loose atlas files required. |
| D — Presentations and failures | Typed transport, transition fields, obstruction witnesses and task-sensitive closure. | G2, T3/T8; preserve context and inference boundaries. |
| E — Integration and review | Complete candidate validation, bounded packets, findings and source-bound verification evidence. | Plan 04 and relevant T1–T10; independent criticism without claiming statistical independence. |
| Optional research lanes | Receipt-preserving fork-and-flush, task-relative compression, recruitment and storage trials. | G5 only after prerequisites and an explicit trial budget; T9/T10. |

Disjoint path ownership helps with edits, but the schema/gate/consumer boundary must have one coordinated contract. Shared manifests, generated indexes and publication roots have an assigned integration owner. One worktree per task is not assumed necessary; reuse suitable checkouts while preserving unrelated work.

The [atlas inventory](implementation_plan.md#inventory-of-files-directly-under-atlas) has **25 files**. Lane C preserves their formats, foundational explanations and UI behavior. The initial **horizontal heat-map UI** has no dependency on completing database, swarm or cloud work.

### Ownership and budget for the three-page pilot

The editorial work is a bounded subtask of Lane C with Lanes A/D reviewing scope: DER-52, DER-49 and OWE-3665 only. Follow the [master pilot](implementation_plan.md#three-page-algebrica-style-pilot). Begin source mapping and manually reviewed explanations alongside G0/G1; integrate checked views and exports at G4. Do not delay the initial horizontal heat map or the 25-file atlas access while waiting for editorial completion.

Assign one owner for each canonical explanation and figure, a reviewer of its claim/evidence correspondence and an evaluator for T7-CMP/T7-COR. These are responsibilities, not a mandate to start additional agents. The explanation owner updates the active derivation prose; the rendering owner consumes pinned source blocks. No separate website manuscript or CMS becomes authoritative.

Review DER-52's Lean/Rust distinction, DER-49's visible mismatch and OWE-3665's residual bridge before using favorable status language. Record dependencies for paragraphs, examples, figures/captions and exports so a correction has an accountable owner and a complete affected-output set.

Before executing the future pilot, record finite authoring, review, reader-evaluation and correction-cycle budgets. Measure actual work and all failed attempts. The proposed 25% correct-task time target cannot compensate for added scope or credit errors. Expansion beyond three pages needs the combined comprehension, correction and maintenance evidence; the pilot does not authorize a corpus-wide writing campaign.

Preserve all 25 atlas originals and the heat-map entrance throughout. No skill installation, external communication, cloud work or heavy build is triggered by this planning addendum.

## 3. Packet and proposal discipline

Use the existing atlas assembler and exact source spans first. For derivation slices use the repository's 3,000 estimated-token default, normally 2,500–4,000, and read the terms, warnings and counterexamples. The packet contract is versioned; `PBNF` is a planning alias and `TBNF` retains its wire-grammar meaning.

Avoid whole-monolith context loads. Fetch only exact revision-bound passages, symbols and neighbor pages needed for the task. Tier summaries and a 120-line slice are interface targets, not permission to omit necessary terms silently. Required content that cannot fit causes a split or refusal. Preserve a complete retrievable omission manifest outside the bounded envelope.

Workers submit typed deltas with base snapshot, affected-record digests and read/write dependencies. Use dry-run validation when implemented. Patch size reductions do not eliminate semantic conflicts: two independent edge proposals can jointly form a cycle, or a supplier can change outside a target's local cone. The integration owner validates the composed candidate and publishes atomically.

Current endpoint arrays remain consistent until a coordinated migration replaces them with derived adjacency for every reader and gate. A claim that edge-only writes already avoid all contention is withdrawn.

## 4. Five mechanisms and their trial boundaries

| Mechanism | Existing basis | Bounded experiment and evidence ceiling |
| --- | --- | --- |
| Receipt-preserving fork-and-flush | Ledger, source versions and chronological replay records. | Compare equal-budget fresh contexts with retained terms, receipts, failed branches and obligations. Report useful checked results or decisive countermodels per cost. A selected branch does not acquire automatic proof status. |
| Task-relative context compression | Packet assembler and finite summary-sufficiency work. | Declare tasks and allowed continuations. Find equal summaries that require different answers, including after retraction. A static compression result does not establish update closure. |
| Obstruction-driven recruitment | DDA results, Woland profiles and OEWAS instruction contracts. | Match an exact obstruction to an authorized method with known terms and input/output shape. A missing operation or observation remains a separate research obligation. |
| Composition-aware integration | TFQM route semantics and WDP presentation/compatibility work. | Check context and route compatibility, the parity triple and interacting proposals. Individually valid edits may fail in combination. |
| Independent evidence | Origin/evaluator lineage and separated acquisition/checker roles. | Independently reconstruct a selected small result using separately obtained inputs. Record common sources and code; different actor IDs or model families do not establish independence. |

These are adaptations of the attributed sources and existing mechanisms reviewed in version 2. Keep authors, source editions, local changes and unresolved limits in each trial record.

## 5. Build and resource discipline

Inspect active Cargo/Lake jobs and matching completed results across chats/worktrees before launching a build. Reuse passing evidence with matching target, sources/dependencies, toolchain and flags. Run at most one heavy local build at a time and reuse incremental caches.

Full workspace Cargo tests, full Lake builds and both-profile replays require an explicit request or a required gate with changed inputs and no matching result. Do not run them automatically at every wave or after every merge. Defer a new heavy job while another runs and continue source/prose review.

A trial budget includes model tokens, actual billed cost when available, tool calls, elapsed time, storage, builds and integration/review effort. Estimates are labelled. Model availability and deployment-specific toolchain details are checked when selecting the actual runtime; the historical roster is not an availability guarantee.

## 6. Roles, skills and authorization

Keep the builder separate from the final verifier/reviewer where feasible, and disclose shared sources, models and infrastructure. Independent criticism is useful without overstating evidential independence. Review findings must identify exact versions and reproducible evidence.

Reuse applicable installed skills under their actual instructions. The frozen skill roster is not a command to install or execute all skills. A new external skill requires a pinned source, rights and behavior review and a bounded trial. Repository-local regression checks may be proposed for reproduced defects; memory writes, messages to other people, cloud changes and merges retain their applicable authorization requirements.

Routine work inside a future authorized slice proceeds without repeated permission requests. Material claim/scope changes and actions the user reserved remain explicit decisions. This planning synchronization authorizes no implementation run.

## 7. Outcomes, stop conditions and handoff

Measure checked useful results, decisive negative results, unresolved obligations, integration rejection, queue age, reviewer effort and total cost. Include failed attempts and discarded branches. Preserve original source identity and history across context resets.

Stop or narrow an experiment when its budget is exhausted, its claimed advantage disappears, its prerequisites are missing or composition fails. Hand off the exact snapshot, changes, evidence, failures and next discriminating question. Do not claim that a new regression eliminates an entire future defect class.

The required reader outcome remains accessible and simple: the horizontal heat map leads to each node's Prose, Math, Lean, Rust, Connections and Receipts and to all 25 atlas originals. Optional worker dashboards, treemaps and 3D views remain behind that first milestone.
