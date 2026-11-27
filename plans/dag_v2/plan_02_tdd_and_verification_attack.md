# Plan 02 — Acceptance Tests and Verification Evidence

**Status:** Planning only — synchronized with version 2 on 26 November 2026.  
**AuthorityEffect:** None. This PR changes planning documents only; it does not implement or run the proposed system. The user authorized this PR's merge after required checks pass.  
**Execution handoff:** After merge, Gemini reviews this version 2 suite and the [handoff](GEMINI_HANDOFF.md), then implements under the user's review-and-go task. Planning status describes this PR, not a permanent stop on that subsequent authorized work.  
**Pilot addendum:** Three original Algebrica-style pages for DER-52, DER-49 and OWE-3665; T7-CMP/T7-COR are proposed checks, not performed results.  
**Controlling design:** [Version 2](implementation_plan_v2.md), including its late companion-plan reconciliation.  
**Review baseline:** `c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e`; this is a pinned review edition, not a claim about today's `origin/main`. Re-pin the implementation base before executing any future slice.  

**Master:** [Master plan](implementation_plan.md). **Slices:** [Plan 01](plan_01_sagas_and_schema_blueprint.md).  
The tests below are proposed acceptance requirements. Their names do not assert that implementations exist or tests have run. The [frozen earlier matrix](implementation_plan_v2_inputs/plan_02_tdd_and_verification_attack.md) preserves previous examples; this matrix supplies their corrected semantics.

## 1. Verification discipline

Test a real public behavior with an independently specified expected result. For changed runtime behavior, establish the precise failure first, make the smallest correction and rerun the relevant checks. Use mutation controls for important gate, correspondence, custody and accounting invariants where they demonstrate sensitivity. Preserve target bytes, fault, command, expected rejection and restoration evidence.

Do not infer mathematical truth from producer labels, file existence or matching hashes. Avoid tests that calculate the expected answer with the implementation under test, silent skips, bare success returns or swallowed failures. Prose-only planning changes need a diff, link and consistency check rather than invented runtime tests.

Before Cargo or Lake, inspect active builds and reusable results across worktrees. Reuse evidence only when target, relevant sources/dependencies, toolchain and flags match. At most one heavy local build runs at a time. Full workspace/Lake builds require an explicit request or a changed required gate without a matching result. A new review or integration wave alone is not a reason to rebuild.

Resolve actual gate commands and CI wiring at the selected implementation revision using its CONTRIBUTING and gate definitions. The former CircleCI/Vercel assumptions and future CLI flags are not established interfaces for every edition. Record any unavailable check as unrun.

## 2. Public seams and acceptance ownership

| Seam | Behavior to verify | Tests / milestone |
| --- | --- | --- |
| A — Compiler, support query and Rust gate | Exact claim/evidence correspondence, actual Terms supply, inference discharge, AND-OR routes and criterion-sensitive closure. | T1/T2, G1. |
| B — Snapshot and persistence boundary | Authoritative source, stable identities, atomic publication, migration, rollback and rebuildable views. Physical SQL contracts apply only if that option is selected. | T10 at the first affected slice (G0-G3); G5 adds optional scale/storage trials. |
| C — Artifact dependency and locator service | Exact statement/artifact bindings, line/symbol spans, reproduction closure and stale evidence. | T1/T4/T6, G1/G3. |
| D — Typed relations and presentation checks | Separate derivation from transport/history/reading order; preservation/loss and composition witnesses. | T3/T8, G2. |
| E — Packet, patch and query ports | Equivalent CLI/API interpretation, final-envelope accounting, complete fetchable omissions and stale/concurrent proposal handling. | T4/T6/T10, G3. |
| F — External intake and exports | Distinct results from one work, optional DAG attachment, credit, rights/disclosure and consumer-specific correction. | T5, G2. |
| G — Thin atlas reader | Horizontal heat map; four media plus Connections/Receipts; all 25 loose atlas files; honest status and navigation. | T7 including T7-CMP/T7-COR, G0/G4. |
| H — Byte custody and portability | Edition-bound source manifests, newline policy, exact checkout bytes and source-bound receipts. | Relevant T1/T5/T7/T10 checks, including isolated core.autocrlf=true coverage where required. |

These are semantic seams, not a mandate to introduce eight new modules or a new framework. T10 is a release prerequisite whenever snapshot publication, stale-patch handling, endpoint migration or recovery changes; it is not deferred to optional G5 trials.

## 3. Canonical T1–T10 acceptance inventory

| Test | Scenario and required observed outcome |
| --- | --- |
| T1 — Correspondence and Terms | Compile a claim with an unrelated existing Lean declaration and valid file hash. Reject or visibly downgrade the correspondence. List a catalog term without a supplier binding and reject the support. Exercise temporary-hypothesis discharge in an implication proof. |
| T2 — Routes and closure | Compare \(\{A,B\}\Rightarrow C\) and \(\{D\}\Rightarrow C\). A alone fails, A+B succeeds, withdrawal of A leaves D’s route. Preserve route-specific terms. Review `OWE-3665` under its original criterion and expose any remaining bridge obligation. |
| T3 — Typed transitions | Accept witnessed reciprocal transport without creating a derivation cycle. Preserve a loop’s observable holonomy. Show that old-readout recovery does not prove uniqueness of a successor. A second successful extension defeats an unjustified uniqueness claim. |
| T4 — Structural and impact equivalence | Insert a link closing a remote cycle. Change a term supplier with a distant consumer. Compare incremental and full results. Add an unrelated record and observe identical mathematical judgments with less artifact work. |
| T5 — Credit and permissions | Ingest two claims by two authors from one source digest. Preserve pinpoint citations and local contribution through UI, bibliography and export. Metadata-only material supplies no copied prose/code. Source correction identifies exactly the consumers of the corrected claim. |
| T6 — Packet fidelity | Compare CLI/API packet output for ordinary and hub nodes. Count the final serialized envelope including terms and omission metadata. A tiny budget refuses or yields an explicit partial packet. Fetch all omitted IDs by snapshot handle. Find a collision when a compressed scope is removed, including after retraction. |
| T7 — Atlas and UI | Resolve all 25 immediate atlas filenames and their source identities. Exercise both HTML pages, four SVGs, three PDFs, eight TSVs, six Markdown files, one JSON manifest and one YAML map. Check original print dimensions, an SVG node link, a broken reading adjacency, earlier file names, ledger round trip, all four media, unplaced search and keyboard/narrow-screen navigation. Include T7-CMP comprehension and T7-COR correction coverage for DER-52, DER-49 and OWE-3665. |
| T8 — Productive failure | Distinguish operational bad digest, missing route, exhausted finite search and a valid mathematical counterexample. Reject the parity triple as a common presentation. Test repairs with their removed constraints and a probe library lacking the needed separator. |
| T9 — Swarm evidence | Cap work in flight. Carry receipts, terms, rejected attempts and open questions into a fresh context. A label mutation must be detected by independent reconstruction. Compare useful results per cost and integration rejection with the prior workflow. |
| T10 — Storage and concurrency | Rebuild the query view from the selected Git edition, compare reads, submit a stale patch and refuse it, interrupt publication and recover, and migrate old endpoint-array consumers safely. Record cold/warm latency, memory and storage at each tested scale. |

### Additional controls needed to make the cases decisive

| Case | Positive control | Required failure or limitation control |
| --- | --- | --- |
| T1 | A matching declaration, valid current receipt and actual supplier binding support the exact claim on its terms. | An unrelated but valid Lean declaration does not. Catalog membership without supply fails. A discharged temporary hypothesis is not retained as an ambient conclusion term. |
| T2 | A+B and D are separately complete routes to C. | A alone fails. Withdrawing A preserves D's route. Removing D as well removes known support, not automatically truth. A read-order neighbor remains unaffected. An unseeded cycle cannot support itself. |
| T2 closure | A positive proof closes its positive criterion; a valid counterexample closes an explicitly negative/refutation criterion. | No fabricated countermodel is demanded for a positive proof. A counterexample to one bridge cannot satisfy an unrelated positive obligation. Keep OWE-3665's unresolved bridge visible. |
| T3 | A specified transport preserves a named readout on stated terms. | The same map need not preserve another readout or establish a unique successor. A vacuous necessity class is rejected. Necessity, choice and debt may coexist. |
| T4 | Incremental and full validators agree on the same complete candidate snapshot. | A remote cycle, a changed supplier's distant consumer and two individually valid edits whose union makes a cycle must be caught. A target-only cone is insufficient. |
| T5 | One work edition yields two stable claim identities and faithful author/anchor/role exports. | Source-digest-only IDs collide and must fail the control. Metadata-only intake exports no protected body/code. Source authors are not silently assigned coauthorship of our paper. |
| T6 | CLI and API packets answer the same declared task with the same snapshot and required terms. | Post-loop terms, silent truncation, stale handles and overflowing omission metadata are detected. Fetch the exact omitted set outside the envelope. Static compression also fails if an allowed retraction causes equal summaries to require different answers. |
| T7 | All atlas originals resolve; linked source editions and readable status labels accompany the heat map. | Broken SVG links, missing artifacts, inaccessible keyboard focus, missing unplaced nodes, a false green scope mismatch and a fabricated bridge fail acceptance. |
| T8 | A witness is reproduced against its precise failed inference and terms. | Distinguish malformed evidence, missing support, exhausted search and mathematical refutation. A finite probe library lacking the separator remains unresolved. |
| T9 | A fresh context retains sources, receipts, failures and obligations, and independent reconstruction catches a corrupted label. | Different actor/model IDs alone do not demonstrate independence. Include failed branches and integration rejection in cost/outcome reporting. |
| T10 | A prior snapshot remains readable across an atomic publication and rollback. | Reject stale bases; recover interruptions before/after publish; retry without duplicate outcomes; preserve endpoint arrays until every consumer has migrated. |

The former source-assert counts, estate counts and core-edge counts are pinned observations from Plan 05, not universal expected values in tests. Fixtures should state whether they reproduce a historical edition or test a general invariant.

## 4. Atlas and horizontal heat-map acceptance

The [25-file inventory](implementation_plan.md#inventory-of-files-directly-under-atlas) is the authoritative checklist: **2 HTML, 4 SVG, 3 PDF, 8 TSV, 6 Markdown, 1 JSON and 1 YAML**, loose files only. Preserve original bytes, historical counts and source identities alongside generated successors.

Exercise the horizontal stage strip, labelled legend, node selection and return, native/imported editions, unplaced-node search, stable deep links, keyboard traversal and narrow-screen layout. Open Prose, Math, Lean, Rust, Connections and Receipts; show missing/unindexed/stale/inapplicable media explicitly. Verify original PDF dimensions, an SVG node link, TSV semantics and ledger/map round trips.

Use DER-52, DER-49, OWE-3665 and TFQ-0548 as the review-baseline examples, checking their exact scope rather than hardcoding favorable colors. Page state and each edge's status must derive from the selected edition. Tests should still work if a formerly unresolved claim later receives matching evidence.

The initial reader is part of G0 and works without a new database. G4 adds complete reviewed evidence and historical integration. A treemap, worker feed or 3D viewer cannot substitute for T7.

### Three-page pilot comprehension and correction checks

T7-CMP and T7-COR extend T7; they do not replace the original 25-file and horizontal heat-map acceptance checks or add another top-level T-number. Scope is exactly DER-52, DER-49 and OWE-3665, as specified in the [master pilot](implementation_plan.md#three-page-algebrica-style-pilot). These are future evaluations, not completed results.

**T7-CMP — comprehension before speed.** Compare the existing reader/source materials with the three original pilot pages at the same pinned claim/evidence edition. Before evaluation, fix a small reader cohort, task set, answer rubric and time budget; record participants and task order, and counterbalance order to reduce learning effects. Predeclare cohort size, minimum completed paired sessions and matched-correct task pairs, exclusion/missing-data rules, and the aggregation unit for the median. Fix these thresholds before observing results. Missing the completion or comparison minimum makes the pilot inconclusive, even if the completed subset has no errors. Human reader responses are required; agent answers or automated link checks cannot stand in for them. Separate human comprehension results from automated link checks.

| Page / question | Required understanding in the answer rubric |
| --- | --- |
| DER-52: what is established, by which medium, and how far does it extend? | Distinguish individual local satisfiability and the triple obstruction in the stated Lean result from Rust's pairwise fixture checks. Identify terms and excluded general claims; a conceptual neighbor is not a proof premise. |
| DER-49: does the cited Lean source prove the manuscript's general matrix statement? | Identify the mismatch and the narrower arithmetic/dimension checks. A valid locator, hash or display label is insufficient. State that the broad correspondence remains unresolved. |
| OWE-3665: what does the score shift refute, and what remains owed? | Explain that the order-preserving shift changes the threshold result, so the cited bridge inference fails on that family. Do not turn the counterexample into a positive bridge proof; identify its remaining terms. |
| Every page: where can this answer be checked and who contributed it? | Locate the exact claim/source edition and relevant Lean/Rust/receipt or counterexample; distinguish proof, finite check, missing evidence and refutation; find original source and local contributor credit. |

Score correct, incorrect, unanswered and abandoned tasks by page and criterion, retaining all attempts and denominators. Record critical scope/credit errors separately. Acceptance requires no additional critical errors compared with the baseline and correct answers to all three page-specific scope discriminators in each completed pilot session; any pilot-induced false proof, erased remainder or lost credit blocks expansion pending repair. Report baseline errors too.

The proposed benefit target is at least 25% lower median completion time on tasks answered correctly in both conditions. Report accuracy and all-task time/abandonment alongside that matched comparison; faster wrong answers fail, and an empty or too-small comparison is inconclusive. A small cohort supplies pilot evidence, not a population reliability claim. Record authoring/review effort and a maintenance budget before execution rather than treating page count as progress.

**T7-COR — one controlled upstream correction.** In a disposable fixture, first render the three pages and their selected exports from one pinned manifest. Independently enumerate which paragraphs, examples, figures/captions, evidence/status panels and exports depend on the chosen input; do not obtain the expected answer from the invalidation code being tested.

Change one semantic claim/source-scope input, keeping a prior successful receipt to test stale-evidence handling. Require every affected current output to become stale/under review and prevent its obsolete positive-verification presentation. Unaffected pages stay valid. Rebuild and re-review affected outputs against the new manifest; check a deliberately missed caption/export invalidation fails the control. Trace any shared assets to all their consumers. The old edition remains readable with its historical label.

Measure detection, author/reviewer work and update completion, including figures/captions and downloads. Also check that a text/credit-only correction follows its actual dependencies without replaying unrelated theorem checks. These are fixture operations for a future authorized implementation, not edits to live research now. All 25 original atlas files remain byte-identical; derived views may be flagged, but originals are not rewritten to hide staleness.

T7-COR fails on untraceable substantive content, a missed affected output, a stale positive label, inconsistent source editions, lost history/credit or a second independently edited manuscript. T7-CMP/T7-COR results must be inspected together before any proposed expansion.

## 5. Scope-aware execution and receipts

For each future slice, record source revision, task/criterion, exact command, toolchain, relevant input/dependency digests, outcome, test counts, failures, limits and raw-log identity. Mark checks as passed, failed, unavailable or unrun; distinguish reused evidence from a fresh run.

Start with the smallest test covering changed behavior. Use runtime errors rather than removable Python assertions where the function is a production gate. If the affected historical minimal-chain scripts are in scope, verify the intended rejection under normal and optimized interpreters; their existing asserts were never evidence of zero checks.

No commands for unimplemented `strict-subgraph`, `--scope-file`, `atlas slice` or `ProposalPatchV2` ports are presented as runnable here. Select concrete targets after those interfaces exist. Do not run a legacy-project build or download dependencies merely to satisfy a planning checkbox.

## 6. Release criteria

A relevant T-case passes through the real consumer path, a meaningful negative control shows the failure is detectable, source/receipt scope is explicit and legacy readers remain compatible. Required structural checks cover the complete candidate snapshot. A full-suite claim requires actual matching evidence; it is not implied by passing selected tests.

The plan synchronization itself is complete after prose diff, source-link, anchor, cross-plan terminology and 25-artifact coverage checks. It executes none of T1–T10 and performs no theorem replay.
