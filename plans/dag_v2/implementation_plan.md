# Master Plan — Omega Codex DAG, Evidence and Atlas Reader

**Status:** Planning only — synchronized with version 2 on 26 November 2026.  
**AuthorityEffect:** None. This PR changes planning documents only; it does not implement or run the proposed system. The user authorized this PR's merge after required checks pass.  
**Execution handoff:** After merge, Gemini reviews this version 2 suite and the [handoff](GEMINI_HANDOFF.md), then implements under the user's review-and-go task. Planning status describes this PR, not a permanent stop on that subsequent authorized work.  
**Pilot addendum:** Three original Algebrica-style pages for DER-52, DER-49 and OWE-3665; T7-CMP/T7-COR are proposed checks, not performed results.  
**Controlling design:** [Version 2](implementation_plan_v2.md), including its late companion-plan reconciliation.  
**Review baseline:** `c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e`; this is a pinned review edition, not a claim about today's `origin/main`. Re-pin the implementation base before executing any future slice.  

This master and Plans 01–05 translate version 2 into one consistent delivery proposal. Version 2 remains the recorded investigation and decision rationale. The recommended alternatives below are planning defaults; implementation approval and any unresolved change of claim remain separate decisions. This synchronization does not alter DAG data, mathematical claims, receipts, source code or the existing HTML exhibit.

## Planning suite map

| Document | Responsibility |
| --- | --- |
| [Version 2](implementation_plan_v2.md) | D₀ evidence, independent reviews, D₁ change calculus, transition semantics and decision ledger. |
| [Plan 01](plan_01_sagas_and_schema_blueprint.md) | G0–G5 slices, logical records, migration boundaries and optional physical schema. |
| [Plan 02](plan_02_tdd_and_verification_attack.md) | T1–T10 acceptance cases, public seams, negative controls and verification evidence. |
| [Plan 03](plan_03_parallel_swarm_models_and_skills.md) | Existing runtime integration, bounded work in flight, ownership, context and resource discipline. |
| [Plan 04](plan_04_codex_adversarial_review_workflow.md) | Exact-edition review packets, adversarial/constructive roles, findings and integration review. |
| [Plan 05](plan_05_review_round1_critique_and_llm_ergonomics.md) | Historical observations, disposition of contradictions, packet fidelity and measurable claims. |

The [frozen earlier master](implementation_plan_v2_inputs/implementation_plan.md) and matching frozen companion files preserve the previous seven-saga, 21-sprint, 31-PR and 43.7-hour proposal. Those numbers are historical estimates, not the current execution schedule. The named workstreams are mapped to G0–G5 in Plan 01.

## Goal description

Make each claim's exact statement, terms, supporting routes, source credit, unresolved work and evidence scope inspectable. Start with the existing DAG, atlas packet assembler, query services and a simple horizontal heat-map reader. Correct interpretation before increasing automatic attestation or introducing a new application/database.

A file hash establishes byte identity. A Lean locator establishes a pointer. Neither establishes that a proof proves the displayed claim. Keep artifact validity, claim correspondence, scoped support, research outcome and operational permission separate.

Use route records for joint premises and alternative derivations. Within one snapshot, task and context, support is the least closure of reviewed terminal bases under applicable reviewed routes. A route requires every premise, valid term bindings and inference rules, corresponding evidence and any necessary composition witness. Unseeded cycles cannot support themselves. Retraction changes the input or rule set and requires recomputation or validated deletion propagation; losing the last known route does not by itself prove falsehood or non-derivability.

Terms identify what must hold between the parties for a result to count. Record actual suppliers, ambient terms, temporary hypotheses, inference-level transport/discharge and the conclusion's remaining terms. Keep Lean kernel axiom reports separate. Catalog membership and unions of all ancestors cannot substitute for these bindings.

## Atlas preservation and the first reader release

**All 25 regular files directly under `atlas/` are required preservation inputs.** This inventory excludes the `atlas/archive/` tree. Retain the original bytes and source editions; carry their foundational explanations and UI behavior into the reader. A generated successor gets its own edition, with a link to the historical original.

The initial page is a horizontal heat map with labelled stages, counts, readable status labels and a text legend. Native rungs, research bands and unplaced nodes remain reachable. Selecting a stage filters nodes; selecting a node opens **Prose, Math, Lean, Rust, Connections and Receipts**. Preserve selection on return, stable deep links, keyboard navigation and narrow-screen behavior. Distinguish Rust implementation from Rust checks within the Rust tab.

The [existing heat-map exhibit](dag_heatmap_review.html) is a local snapshot at the review baseline. Its hardcoded worktree links and edition-wide edge-status statement need parameterization before reuse on another edition. The first reader does not depend on PostgreSQL, a new web framework, a cloud service, worker dashboards, a treemap or 3D visualization. Those may be evaluated later.

### What a reader can ask of a node

1. What is the exact claim, who contributed it, and on whose terms does it count?
2. Which premises are jointly required, which routes are alternatives, and what evidence supports the selected route?
3. What is still owed, which countermodel obstructs which inference, and what changed when evidence or a premise was withdrawn?
4. Where are its prose, mathematics, Lean declaration and Rust implementation/check, at which edition and source span?
5. Is each medium present, missing, unindexed, stale or inapplicable, and does its actual scope match the claim?
6. Which connections are derivational, editorial, historical, citations, transport or incompatibility?
7. Who created the source, what did we add, and what may be displayed or exported?

### Inventory of files directly under `atlas/`

| Original file | What a user must still be able to do or see |
| --- | --- |
| [reconstruction_wall.svg](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_wall.svg)<br>[reconstruction_wall.pdf](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_wall.pdf) | Seven-rung overview, the six inputs to the open Lean host question, and a full status register with one square per native or TFQM node. The SVG squares lead to individual records. The PDF is a printable 36 × 24 inch overview. |
| [reconstruction_map.html](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_map.html) | Interactive reading map with rung terms and exit tests, native and TFQM indexes, zoom, fit, selection, node deep links, and SVG and TSV downloads. |
| [reconstruction_map.svg](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_map.svg) | Full seven-rung vector map. Cards show claim and DAG IDs, statements, and prices. Arrows identify recorded direct edges. The double slash marks neighbouring cards with no direct edge. |
| [reconstruction_succession_wall.svg](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_succession_wall.svg)<br>[reconstruction_succession_wall.pdf](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_succession_wall.pdf) | R3 companion. Show the origin and supplied step, the three clauses for counting, a counterexample for dropping each clause, and the separate cost of acquiring a fresh event. Keep the linked SVG and printable sheet. |
| [reconstruction_information_wall.svg](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_information_wall.svg)<br>[reconstruction_information_wall.pdf](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_information_wall.pdf) | R4 companion. Work the shared-report example with targets 2 and 6, the best worst-case error of 2, and the extra bit for exact recovery. Keep the partition-question examples, linked SVG and printable sheet. |
| [derivation_files.html](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/derivation_files.html)<br>[derivation_files.tsv](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/derivation_files.tsv) | Find a file by name, path, DAG owner, folder, or kind. Surface its Git blob, preferred path, earlier names, and identical copies. Keep the filtered lookup and downloadable file table. |
| [reconstruction_steps.tsv](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_steps.tsv) | Drive pictured steps from their recorded edition. Keep previous pictured step, direct edges, shortest proof-or-terms path, direct and inherited terms with suppliers, remaining obligation, source revisions, and evidence in distinct fields. |
| [reconstruction_floor.tsv](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_floor.tsv)<br>[reconstruction_distinction.tsv](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_distinction.tsv)<br>[reconstruction_succession.tsv](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_succession.tsv)<br>[reconstruction_information.tsv](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_information.tsv) | Expose the priced steps for R1 Floor, R2 Distinction, R3 Succession, and R4 Information. Each row carries its step, price, direct terms, DAG status, and primary or claim-specific IDs. Preserve row order within each section and record. |
| [reconstruction_open.tsv](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_open.tsv) | Historical open register. Provide edition, place, statement, term suppliers, incoming edges, source documents, and local follow-up. Link an older obligation to its present record. |
| [reconstruction_tfqm.tsv](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/reconstruction_tfqm.tsv) | Imported TFQM source graph. All inputs of one route are jointly required. Separate routes to the same output are alternatives. Preserve the source edition, IDs, stage, inputs, output, full record, and a route back to the source view. |
| [atlas.md](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/atlas.md)<br>[atlas_claim_ledger.md](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/atlas_claim_ledger.md)<br>[atlas_claim_map.yaml](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/atlas_claim_map.yaml) | Offer narrative prose, a claim-register entry, and a reverse lookup from DAG node to ledger claim. Preserve distinctions between primary, claim-specific, and context-only references. Expose a gap when a node lacks claim-specific prose. |
| [atlas_change_log.md](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/atlas_change_log.md)<br>[tfqm_migration.md](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/tfqm_migration.md) | Show what changed, which source edition or migration supplied a result, and where ownership and verification were recorded. Keep both histories accessible from the reader. |
| [external_lean_sources.md](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/external_lean_sources.md)<br>[PROVENANCE.json](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/PROVENANCE.json) | Carry the external-source policy for credit and reuse into intake. Preserve recorded source identities, digests, renames, edits after copying, and recorded exclusions. Keep the provenance register available for inspection. |
| [README.md](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/atlas/README.md) | Keep the atlas entry points, edition information, regeneration instructions, and offline-package instructions discoverable from the reader. |

Retain the original artifacts and their printed editions. A new current view is another edition. The historical wall’s 4,769 native nodes and 11,088 edges must not be silently relabelled as the review snapshot. Preserve native and TFQM source identities, primary/claim-specific/context-only ledger links, the SVG’s broken-reading-step convention and all eight TSV schemas. The three poster PDFs remain one-page 36 × 24 inch printable companions.

### Acceptance checks for the reader

T7 in Plan 02 covers all **2 HTML, 4 SVG, 3 PDF, 8 TSV, 6 Markdown, 1 JSON and 1 YAML** files. Verify original source identities and print dimensions, SVG node links, TSV row/column semantics, historical aliases, ledger/map round trips and the connection between examples and their claim records. Do not erase an older edition's counts to make them resemble the active graph.

Exercise `DER-52` across all four media, `DER-49` as a scope-mismatch case, `OWE-3665` as a criterion-sensitive closure case, `TFQ-0548` mathematics, unplaced-node search, keyboard traversal and a narrow viewport. Display per-edge status from the selected edition. A missing bridge must be shown as an unauthored gap, not filled with invented explanatory prose.

Color summarizes a labelled judgment with a visible denominator and edition. A successful negative result can complete a refutation task; it must not look like a positive proof of the refuted claim. Availability, freshness, scope and support remain independently inspectable. No misleading aggregate green from locator presence or prose-only historical discharge.

### Three-page Algebrica-style pilot

Plan exactly three original explanatory pages within G0/G1 and G4. This is an editorial pilot inside the existing reader, with the horizontal heat map as its entrance and all 25 atlas originals preserved. It does not add a separate CMS, platform fork, corpus-wide rewrite or extra graph/3D prerequisite. The pages are planned, not implemented or approved for publication by this document update.

| Page | Reader question and required treatment | Source case inspected |
| --- | --- | --- |
| DER-52 — When local agreement fails globally | Use a small Boolean parity example and an original figure. State the terms and distinguish the Lean local-window/triple-obstruction result from the Rust pairwise checks; do not imply a general gluing theorem. | [Claim and scope](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md#L54). |
| DER-49 — What these checks actually establish | Publish only as a clearly labelled discrepancy/audit page while the mismatch remains. Place the broad manuscript assertion beside the narrower available checks; no positive verification label inferred from the manuscript, locator or hash. | [Manuscript assertion](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/dag/derivations/06_wdp/der_49_wdp_trotter_char_poly_spectral_invariance.md#L73) and [Lean scope](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/WitnessedDifference/TrotterCharPoly.lean#L5). |
| OWE-3665 — A counterexample and the bridge still owed | Explain the scores (0,1) versus (100,101), the preserved ordering, the changed threshold result and the exact inference obstructed. Keep the remaining bridge and its required terms beside the example. | [Negative result and remainder](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/dag/derivations/integration/agent2_grade_two_native_follow_up/README.md#L5). |

These candidate sources were inspected in the 25f6b6b2d checkout and verified byte-identical to the four files at version 2’s c83fe2e6 D₀ baseline; the links use that established review revision. Re-pin the source and evidence manifest for the future implementation; this selection is not a fresh theorem replay or an assertion that every claim is verified.

Each page follows a short example → exact statement → terms → argument/counterexample → evidence and remaining work sequence. Retain Prose, Math, Lean, Rust, Connections and Receipts, conceptual navigation distinguished from proof routes, exact editions and visible source/contributor credit. Scope qualifications belong beside the affected paragraph or figure as well as in the evidence panel.

Canonical derivation prose owns the explanation; DAG records own claim identity, statement versions, terms and typed relationships. Bind substantive paragraphs, examples, figures and captions to exact claim sections, source editions, reviewed scope and output dependencies. These bindings may be many-to-many. Generated pages and exports are views, not independently edited manuscripts. Traceability does not replace expert correspondence review.

Use original Omega text and figures, crediting [Algebrica's editorial approach](https://github.com/antoniolupetti/algebrica/blob/99760425a5c06dcf8c47f8d30300d3811930c275/README.md) as inspiration. This pilot requires no copied Algebrica content. Any later copying is a separate source/rights decision.

[Plan 02's T7-CMP and T7-COR](plan_02_tdd_and_verification_attack.md#three-page-pilot-comprehension-and-correction-checks) test comprehension and correction propagation. Correctness is the first criterion; the proposed 25% median task-time improvement applies only to matched correctly answered tasks, with all errors and abandoned tasks still reported. Measure authoring, review and one upstream-correction cycle. No automatic expansion beyond these three pages follows from a small pilot result.

Prepare the source mappings and manually reviewed explanations alongside G0/G1; the thin reader must not wait for them or for full graph repair. G4 incorporates their checked rendering and exports. T7-CMP is a reader evaluation, and T7-COR is a future controlled fixture check; neither has run in this planning task.

## Delivery milestones and workstreams

| Milestone | Smallest useful slice | Exit requirement |
| --- | --- | --- |
| G0 — Baseline and reader pilot | Select the exact implementation edition; expose existing reader/packet services and the 25-file inventory; prepare the three-page editorial source mappings alongside G1 review. | IDs, terms and source links resolve; old reader and original formats remain available. |
| G1 — Correct interpretation | Fix compiler correspondence and term supply; pilot native routes and typed closure. | T1/T2 through actual entry points plus whole-store structural checks. |
| G2 — Presentations, failures and external credit | Add two presentation families, criterion-sensitive closure and two distinct results from one external work. | T3/T5/T8, including faithful original credit and disclosure-aware export. |
| G3 — Complete incremental queries | Consolidate packet behavior; implement fetchable omission manifests and compare incremental impact with full results. | T4/T6/T10, including atomic publication, stale-patch refusal, rollback and recovery of rebuildable views. |
| G4 — Reader completion | Bind the thin heat map to reviewed routes, media, transitions, credits, obligations and all atlas formats; integrate the three reviewed explanatory pages and exports. | T7 on current and historical editions, including T7-CMP comprehension and T7-COR correction checks. |
| G5 — Optional scale trials | Evaluate storage consolidation, bounded fork-and-flush, recruitment and task-relative compression. | T9/T10 and measured benefits justify each continuation. |

T10's snapshot, stale-patch, migration and recovery checks apply to the first slice changing those mechanisms, including G0/G1/G2 where relevant, and are required for G3 publication changes. Only the optional storage/scale trials wait for G5. A read-only G0 reader does not introduce a new publication mechanism.

G0's thin reader is the first visible milestone. G4 completes its evidence and historical-edition integration; G4 is not permission to postpone the initial heat map until the backend is replaced.

The former hardening, schema, attestation, API, UI, swarm and research-intake workstreams remain traceable in Plan 01. No fixed PR count, wall-clock commitment or worker count is adopted. Re-estimate each bounded slice after G0/G1 measurements and dependency review.

## Cross-plan requirements

- Preserve stable IDs, aliases, statement versions, source editions, terms, failed attempts, historical receipts and original atlas files.
- Separate acyclic derivation from typed citation, reading order, transport, equivalence, incompatibility and history relations. A transport loop may carry holonomy.
- Record internal-only coverage and conditional support with reviewed boundary premises as separate queries; the 942-node historical core is not automatically an unconditional theorem set.
- Record positive, negative, partial, conditional and historical obligation outcomes against exact success criteria. Countermodels are required for the relevant negative evidence, not for every positive proof.
- Keep necessity, actual selection and outstanding obligations as independent judgments. A necessity claim requires a declared comparison class and evidence of a successful member; uniqueness is stronger.
- Accept unplaced external research with work/edition/result identity, original authors, pinpoint citations, modality-specific rights, disclosure terms and distinct local contribution roles. Unknown permission allows metadata-only intake.
- Preserve global structural validation until an incremental validator demonstrates equivalent coverage, including remote cycles, supplier consumers and interacting proposals.
- Publish one atomic graph snapshot and rebuildable indexes. Typed patches reduce copying; they do not eliminate graph conflicts or publication races.
- Reuse the atlas assembler under a versioned packet contract. `PBNF` is a planning alias, not an established normal-form theorem; reserve `TBNF` for its existing wire grammar.
- Keep Git authoritative initially with rebuildable query views. PostgreSQL/6NF, FastAPI replacement, cloud sync and a new orchestration layer are deferred product decisions requiring measured need and a recovery contract.

## Verification and review

[Plan 02](plan_02_tdd_and_verification_attack.md) owns T1–T10; [Plan 04](plan_04_codex_adversarial_review_workflow.md) owns exact-edition review. Planned tests are acceptance requirements, not claims that tests exist or have passed. The D₀ observations and prior browser check retain their original scope.

Use small meaningful checks for changed behavior and source-bound negative controls where necessary. Before Cargo or Lake, inspect active builds and matching completed receipts. Reuse a passing result when sources, dependencies, toolchain and flags match. Run at most one heavy build across worktrees. A full build requires an explicit request or a required gate whose inputs changed and whose result is missing; a new wave alone is insufficient.

Packet budgets include the final serialized envelope, terms, warnings and omission metadata. Exact omitted items are retrievable through a revision-bound manifest. If required information cannot fit, split the task or refuse the packet. An arbitrary complete code diff and complete omitted-file list cannot both be promised inside a fixed 24,000-token review envelope.

## Decisions before implementation

| Decision | Recommended alternative | Competing alternative and consequence |
| --- | --- | --- |
| Meaning of approved support | Versioned evidence, correspondence and scoped inference judgments are separately visible. | A single approval flag is simpler but cannot distinguish a valid receipt from an unsupported displayed statement. |
| Native route model | Extend the existing TFQM joint-input/alternative semantics to native claims through small route records. | Keep binary edges and manually interpret every proof route. Lower schema cost, continuing ambiguity in propagation. |
| Outstanding terms | Use explicit rule-level transport/discharge and ambient term bindings. | Union all ancestors. Easier traversal but overstates discharged hypotheses and contaminates alternatives. |
| Perfected core | Offer internal-only coverage and explicitly conditional boundary-aware support as separate queries. | Require internally closed support for all displayed results. Many host-relative results remain outside that view. |
| Failure and resolution | Distinguish positive, negative, partial, conditional and historical closure. | Only positive proof counts as resolution. Decisive negative research remains artificially open. |
| Presentation relations | Typed side relations with local laws and an acyclic dependency projection. | Broaden the core graph into one universal categorical structure. More formal and migration obligations before demonstrated need. |
| Extension classification | Separate necessity theorem, selected construction and outstanding evidence. | Mutually exclusive FORCED/CHOSEN/OWED enum. Loses cases where these dimensions coexist. |
| Storage and application consolidation | Begin with authoritative Git and rebuildable query views, then measure. | Adopt the previously requested PostgreSQL/6NF consolidation as a separate product requirement now. Requires a detailed writer, synchronization, dependency and recovery specification. |
| Packet changes | Reuse atlas assembler, version its contract and expose fetchable omissions. | Build a fresh packet engine and named normal form. More implementation work and equivalence obligations. |
| Scope of incremental checks | Maintain global structural validation until incremental equivalence passes. | Trust a local cone by itself. Faster initial checks with unbounded missed-cycle/consumer risk. |
| Swarm evolution | Integrate existing ports in bounded trials and measure independent reconstruction. | Build a new orchestration layer first. Higher maintenance and unresolved runtime parity. |
| Chalmers programme | Preserve as an explicitly scoped programme over general infrastructure. | Make its proposed ontology the organizing rule of every claim. Narrows other programmes and risks silently supplying disputed structure. |

Alignment with version 2 selects these as the current proposal, not an implementation approval record. The principal unresolved product choices are storage/application consolidation, disclosure handling for private contributions and the scope of later research trials. Routine details inside a future authorized slice need no additional approval unless they materially change its scope or claim.

## Research intake and sustainability

Preserve the Chalmers/containerless programme as a scoped research programme over shared infrastructure. A supplied computational carrier, host rule or recorded time does not establish internal participation or physical time. Existing formal distinctions, operational specifications and performed witnessing remain separate.

Use the four external sources actually inspected in version 2 as attributed design inputs: the swarm field report, Fork-and-Flush, the RH reconstruction ledger and the presentation-transition paper. Older source/model/price assertions in the frozen suite remain intake candidates until verified at a pinned edition. A source's reputation, a model-generated status or agent count supplies no proof authority.

| Horizon | Research capability and evaluation |
| --- | --- |
| First authorized slices | Wrong-scope detection, explicit terms supply, native alternatives and typed closure. Time a researcher answering “what supports this exact claim?” and “what remains owed?” using real cases. |
| As migration batches arrive | Reconcile source IDs and equivalences, expand presentation adapters and contributor credit. Measure unresolved mapping count and correction latency per batch. |
| Months 3–6, subject to evidence | Test query-preserving family compression, bounded minimal supports and missing-term proposals. Require held-out task success and less verification/review cost. |
| Months 6–12, subject to evidence | Compare obstruction-guided method selection and receipt-preserving context resets using existing orchestration. Test common-source failures and integration composition explicitly. |
| Months 12–24, subject to evidence | Investigate generation of new operations and presentation transitions. Freeze the initial grammar, record a successor outside it, check its semantics and preservation, and compare competitors. Retain open limits on physical and philosophical interpretation. |

Measure these workloads at the pinned baseline and at synthetic 10× and 100× sizes before making scale promises. Synthetic records test engineering behaviour only. Vary node count, edge density, maximum dependency depth, number of alternative routes, hub degree, evidence bytes and source-change rate. Exercise point lookup, cone retrieval, open-work query, correction impact, packet building and full versus incremental structural validation.

Record p50/p95 cold and warm query times, peak memory, source/cache bytes, artifact replay time, number of invalidated receipts, visited records, cache hit rate, token estimates and available actual tokens, human review minutes and unresolved migration mappings. Measure long paths as well as wide hubs. Lossless source custody and bounded views can coexist through paginated manifests and content-addressed evidence.

Progress measures are successful claim-specific constructions under explicit terms, separately counted decisive negative results, reduced terms with a proof of the reduction, correctly recovered distinctions, reuse with less checking cost, and faster reproduction/correction. Growth measures such as nodes, edges, citations, agents and tokens are costs or inventory. Track partial closures and reopened obligations so counts cannot improve merely by relabelling work.

Operational thresholds are chosen from the pilot measurements. Record the machine, workload, cache state and budget with each target. Treat the previous <50 ms query target and 60–110-token card estimate as proposed targets. A two-year estimate must include source review, migrations, backup/recovery, index maintenance, user support and revalidation after tooling changes.

At each quarter’s review, compare useful outcomes per unit of human and computational effort with the earlier edition. Retire an optional optimization when its maintenance exceeds measured savings, preserving the evidence and old data format.

## Definition of done for this planning synchronization

All six live plans use G0–G5 and T1–T10 consistently, keep storage and orchestration alternatives conditional, and preserve the atlas inventory and horizontal heat-map entry view. Original plans remain in the frozen input folder. Version 2 and the HTML exhibit remain unchanged. Implementation checks, theorem replays and runtime benchmarks are future work with explicit scope.
