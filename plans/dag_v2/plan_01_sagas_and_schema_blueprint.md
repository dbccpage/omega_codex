# Plan 01 — Delivery Slices, Logical Records and Migration

**Status:** Planning only — synchronized with version 2 on 26 November 2026.  
**AuthorityEffect:** None. This PR changes planning documents only; it does not implement or run the proposed system. The user authorized this PR's merge after required checks pass.  
**Execution handoff:** After merge, Gemini reviews this version 2 suite and the [handoff](GEMINI_HANDOFF.md), then implements under the user's review-and-go task. Planning status describes this PR, not a permanent stop on that subsequent authorized work.  
**Pilot addendum:** Three original Algebrica-style pages for DER-52, DER-49 and OWE-3665; T7-CMP/T7-COR are proposed checks, not performed results.  
**Controlling design:** [Version 2](implementation_plan_v2.md), including its late companion-plan reconciliation.  
**Review baseline:** `c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e`; this is a pinned review edition, not a claim about today's `origin/main`. Re-pin the implementation base before executing any future slice.  

**Master:** [Master plan](implementation_plan.md). **Verification:** [Plan 02](plan_02_tdd_and_verification_attack.md).  
**Historical design:** [Frozen Plan 01](implementation_plan_v2_inputs/plan_01_sagas_and_schema_blueprint.md). Its SQL layout, framework choices, 21 sprints and 31 PR slots are retained as optional design material rather than current commitments.

## 1. Architecture and current defaults

Start with authoritative Git records, existing Rust/Python gates, the atlas assembler and rebuildable query views. Repair the existing compiler and packet adapter before consolidating applications. Use small versioned logical records; choose physical tables only after the semantics and query workload are demonstrated.

Keep derivational support, mathematical presentation relations, source history, research outcome and operational authorization separate. A storage engine indexes their records without supplying a universal mathematical composition law.

The first UI slice is the **horizontal heat-map reader**, with all **25 loose atlas files** and their native formats and foundational UI behavior preserved. The [authoritative inventory](implementation_plan.md#inventory-of-files-directly-under-atlas) and [reader checks](implementation_plan.md#acceptance-checks-for-the-reader) apply to every milestone. The initial reader works through existing ports.

## 2. G0–G5 delivery slices

| Milestone | Concrete changes proposed after implementation authorization | Preservation, checks and reversal |
| --- | --- | --- |
| G0 | Re-pin the chosen source edition and inventory; expose existing packets and a thin stage strip, node list and detail panel. Reconcile the newer DER-16573/DER-16574 bindings if using the later cached-main edition identified in version 2. | Keep editions distinct, original atlas bytes and aliases intact, and old reader entry point available. Record the selected source and actual checks; prepare the three-page editorial source mappings alongside G1. |
| G1 | Remove the compiler's catalog-term bypass; require claim/declaration correspondence; add a small native AND-OR route and obligation-outcome pilot. Use DER-49, DER-52, OWE-3665 and a TFQM multi-input route. | T1/T2 through real entry points, whole-store checks, additive metadata and compatibility with older snapshots. No bulk automatic approval of legacy edges. |
| G2 | Add two presentation families, exact obstruction/countermodel links, typed history and external work/edition/result identity. Export two results from one external source with original attribution and local contribution roles. | T3/T5/T8. Preserve theorem IDs, source versions and old judgments. Unknown disclosure/reuse permission yields metadata-only intake. |
| G3 | Reuse one packet contract across CLI/API, index symbol spans, expose omission manifests, separate support/impact/reproduction queries, trial incremental validation. | T4/T6/T10; compare with full recomputation and check atomic publication, stale patches, rollback and recovery. Retain full structural validation until equivalence and mutation controls pass. Caches rebuild from pinned source. |
| G4 | Complete the heat map's evidence, route, history, transition and credit bindings. Add original-format atlas access, accessible navigation and reader export paths. | T7 covers all 25 artifacts, all four media, historical/current editions and unplaced nodes; T7-CMP/T7-COR cover the three-page pilot and its exports. Retain a working prior reader snapshot. |
| G5 | Independently trial storage consolidation, task-relative compression, bounded fork-and-flush or obstruction-based recruitment. | T9/T10 plus workload, cost and useful-outcome measurements. Each trial can be disabled without losing source records or history. |

T10's snapshot, stale-patch, migration and recovery checks apply to the first slice changing those mechanisms, including G0/G1/G2 where relevant, and are required for G3 publication changes. Only the optional storage/scale trials wait for G5. A read-only G0 reader does not introduce a new publication mechanism.

The initial heat map belongs to G0; G4 completes it. Source-span indexing, metadata-only citation intake and accessibility can progress independently against stable ports. Route semantics and their consumers must release together. Index-layout changes also require coordinated consumer migration.

### Traceability from the earlier seven sagas

| Historical workstream | Current disposition |
| --- | --- |
| Saga 1: gate/CI hardening and known defects | G1 interpretation fixes; G3 structural-equivalence work. Select only source-relevant runtime-assert and parity repairs. |
| Saga 2: PostgreSQL/6NF and closure hashing | Logical evidence/route records in G1/G2; artifact reproduction closure in G3; physical database replacement deferred to G5 decision. |
| Saga 3: attestation, bridges, proof editions and estate inventory | G1/G2 scoped attestation and typed reading bridges; G4 source navigation. Broad estate classification is a separate bounded intake workload, not a dependency of the 25-file reader. |
| Saga 4: FastAPI, packets, gap engine and attribution | Existing-service fixes in G1/G3, attribution in G2, optional orchestration in G5. Framework replacement requires a separate compatibility/benefit decision. |
| Saga 5: wall/workbench, atlas hub and advanced views | G0 thin heat map; G4 complete atlas/detail views. Large-screen layout, Papers Studio, worker feed, proof treemap and 2D/3D views remain optional later additions. |
| Saga 6: swarm harness, skills and review automation | Reuse current ports under Plans 03/04. Automated tools and cloud synchronization require their own need, interface and resource evidence. |
| Saga 7: intake, receipt replay and release | G2 attributed intake; replay only evidence affected by an authorized slice. No fixed quota of 35/103 replays or automatic full-suite release sweep. |

## 3. Logical record contracts

Names below describe fields and relationships; they are not a requirement for a new PostgreSQL table per row.

| Record | Minimum meaning and bindings |
| --- | --- |
| ClaimVersion | Stable claim ID, immutable statement/version digest, context/presentation, holds_on terms, source links and independently inspectable judgments. Preserve legacy buckets and aliases. |
| ProofRoute / RoutePremise | Route ID, exact conclusion version, jointly required premise versions, inference rule, context, term inputs/outputs and locally discharged hypotheses. Multiple routes are alternatives. |
| RouteEvidence / Receipt | Artifact bytes and dependency closure, toolchain/options, actual command/outcome, claim version, scope, correspondence judgment and acquisition/run provenance. Distinguish compilation, recorded replay and fresh replay. |
| TermsBinding | Term identity, parties/supplier where relevant, ambient or local role, actual supply, rule-level transport/discharge and outstanding conclusion terms. Catalog membership alone supplies nothing. |
| ObligationOutcome | Exact obligation/version and success criterion, resolver version, positive/negative/partial/conditional/historical outcome, evidence, remaining gap and history link. Preserve legacy `discharges` labels through an explicit adapter without manufacturing proof cycles. |
| Obstruction / Counterexample | Failed task or inference, presentation/terms, witness source, scope, removed constraint if a repair uses one, and reproducible outcome. Timeout is not a non-derivability proof. |
| MediumBinding | Prose, Math, Lean, Rust implementation, Rust check and optional Agda separately; source edition/span, availability, actual scope, correspondence and alignment. |
| TypedRelation | Derivation, supply, editorial/reading order, citation/adaptation/reproduction, equivalence, transport, incompatibility, supersession and history have distinct semantics. Preserve existing enum names through versioned mappings. |
| PresentationTransition | Before/after presentations and all ten fields below, each with evidence or an explicit unresolved value. |
| ExternalWork / Edition / Result | Stable work ID; DOI/commit/source identity; original authors and preferred credit; distinct result IDs and pinpoint anchors even when source digest is shared. Attachment to an existing DAG node is optional. |
| ExternalRights / Contribution | Rights/disclosure for prose, code and data; display/export permission; local contributor roles and exact relationship to the source. Original creators are not automatically coauthors of a new paper. |
| ProposalPatch / Snapshot | Base snapshot and affected-record digests, closed operations, read/write dependencies, validation result and atomic publication record. Treat proposer-supplied approval labels as untrusted. |
| Locator / DerivedIndex | Revision, path, symbol and line span with identity checks. Adjacency, search, taxonomy and display rollups are derived views with explicit rebuild/freshness rules. |

### Support, terms and closure

For a fixed snapshot, task and context, seed support only from reviewed terminal bases or explicitly supplied relative inputs. Apply a reviewed route when every premise is supported and term bindings, inference discharge, evidence correspondence and required composition witnesses are valid. Take the least closure. A cycle with no base supplies no support.

For `{A,B} => C` and `{D} => C`, A alone is insufficient, A+B supports the first route, and withdrawing A leaves C supported by D. Terms of unused alternatives do not become debt of the surviving route. A temporary hypothesis used to prove A⇒B is retained in provenance but discharged according to the inference rule; it is not automatically an ambient term of the conclusion.

Only additions under a fixed policy have the monotonicity claimed here. Retraction, changed terms, corrected correspondence and changed policy require recomputation or validated deletion propagation. Distinguish stale evidence, withdrawn route, unknown support and a proposition refuted by a witness.

Show internal-only coverage and conditional boundary-aware support as separate queries. The historical 942-node core and its 1,212 entering edges are audit populations. Neither an internal edge nor an attached receipt by itself establishes valid inference.

A closure is relative to an exact question. A counterexample can complete a refutation task and leave a requested positive theorem unresolved. Positive proofs need their proof evidence; do not require fabricated countermodels. Historical prose-only discharge remains visible as historical status until reviewed against the criterion.

### Presentation transitions

| Field | Required meaning |
| --- | --- |
| Original obstruction | Claim/inference, presentation version, terms, witness and affected task. |
| Operations tried | Named operation class, actual traces, finite bounds, and failure outcome. |
| Successor construction | Carrier, observation/readout, maps, new operations and construction source. |
| Preserved content | A transport law or simulation for named observations and tasks. |
| Lost content | A quotient kernel, a pair no longer distinguishable, an explicit tolerance, or an unreviewed loss obligation. |
| Added expressibility | A specified task or distinction obtainable in the successor, with evidence. |
| New terms | Supplier and scope for each addition, including host rules where relevant. |
| Necessity, choice, debt | A necessity proposition, the actual selection, and outstanding proof/witness obligations, independently recorded. |
| Competitors | Alternative successor IDs and their shared comparison task and terms. |
| Distinguishing test | A readout, counterexample, cost, or preservation criterion that could separate the alternatives. |

Necessity, selection and debt are independent fields rather than a mutually exclusive FORCED/CHOSEN/OWED enum. A necessity theorem quantifies over a declared comparison class with an evidenced successful member. State task, class and cost for lower bounds. Retrodictive recovery of old observations does not imply discovery or uniqueness of the successor.

Keep the derivation projection acyclic. Reciprocal transport/equivalence may live outside that projection; retain observable holonomy and context-sensitive composition. The Boolean parity triangle supplies a control where each pair fits but the triple has no joint realization.

### Reader and external-intake contracts

The node detail panel exposes Prose, Math, Lean, Rust, Connections and Receipts, with revision, scope and availability in each medium. Distinguish arithmetic identity checks, bounded finite checks, exposition and genuine claim correspondence. DER-49 remains a scope-mismatch pilot unless the exact claim is repaired or matching evidence is supplied.

Carry original authors, editions, pinpoint references, rights and local roles from intake to the UI, bibliography, paper and deposit metadata. Two claims from one digest must not collide. Unknown rights/disclosure admits metadata only. Do not copy private material until the applicable disclosure terms are explicit.

### Three-page editorial pilot and ownership

The [master's three-page pilot](implementation_plan.md#three-page-algebrica-style-pilot) is limited to DER-52, DER-49 and OWE-3665. Prepare its canonical explanations and correspondence review alongside G0/G1, then integrate checked pages/exports in G4. Keep the initial horizontal heat map independent of pilot completion and preserve all 25 loose atlas files.

DER-52 explains the finite parity example with separate Lean/Rust scope. DER-49 remains a visible discrepancy/audit page while correspondence is mismatched or unreviewed. OWE-3665 explains the counterexample and the remaining bridge on explicit terms. Each retains the four media plus Connections and Receipts. The pilot adds no fourth page, CMS, new storage layer or relocation of derivations.

Add a small logical explanation binding only where needed: page/block ID; exact claim version(s); owning prose path and section/span; paragraph/example/figure/caption identity; source/dependency digests; evidence medium and scope; contributor/source credit; review result; and affected output IDs. Many paragraphs can serve one claim and one paragraph can discuss several claims. This is a proposed contract, not an instruction to create another database or claim authority.

Author explanatory changes in the active canonical derivation prose after implementation is authorized. Retain the five-field claim header and any countermodel with the inference it obstructs. Original figures have one owning source and referenced versions. The reader renders reviewed source blocks from a pinned manifest. Do not infer sentence-level correctness from a hash, link or unchecked MATCHED label.

A source correction identifies every dependent current explanation, figure/caption, status panel and export. Mark the affected interpretation stale or under review; block an obsolete positive verification presentation. Rebuild and re-review the affected outputs from a new coherent snapshot. Keep historical editions labelled and readable, unrelated pages unchanged, and all 25 original atlas bytes intact. Text/credit-only corrections should not trigger unrelated theorem replay.

T7-CMP measures correct understanding and time; T7-COR exercises a controlled upstream correction with an independently specified affected-output set. A manual bounded pilot may establish correspondence before a complete automated backend exists, but generated outputs still need exact dependency identity. Neither check has executed yet.

## 4. Physical schema and application options

The [earlier ER diagram and DDL catalogue](implementation_plan_v2_inputs/plan_01_sagas_and_schema_blueprint.md) remain a conditional PostgreSQL design. No normal-form or DKNF conclusion follows from naming relvars or prohibiting NULLs/arrays. State functional and join dependencies before selecting a physical design.

Adopting PostgreSQL/6NF, `codex_studio`, FastAPI, SQLAlchemy, Supabase or three storage layers requires: a product need; a single-writer/source-of-truth policy; schema/consumer compatibility; read/write workload measurements; synchronization semantics; transactional publication; privacy handling; backup/recovery and rollback evidence. G0–G4 do not depend on that choice.

If PostgreSQL is chosen, validate actual keys/domains and temporal exclusion behavior, define receipt identity separately from physical partition keys, and map all legacy edge kinds and intake types explicitly. Keep graph acyclicity, evidence correspondence and mathematical composition as independent semantic gates. A database constraint does not replace them.

## 5. Packet, patch and indexing contracts

Reuse `apps/codex_search/atlas/domain/services/packet_assembler.py` and reconcile the chat adapter. Correct post-loop term additions and silent truncation. A versioned evidence-packet contract includes the final envelope, required terms/warnings, source edition/spans, token-count method, explicit omissions and next-fetch handles. `PBNF` remains a planning alias; `TBNF` retains its established wire grammar.

The 3,000 estimated-token default and 2,500–4,000 derivation-slice range follow repository guidance. Tier-0/1 size examples and 120-line source slices are adjustable interface targets, not proven token bounds. Count the serialized representation using the declared tokenizer or labelled estimator. If required content does not fit, split or refuse. A complete omitted-ID manifest can be fetched outside the bounded envelope at the same snapshot.

Use bounded paginated neighbors and exact source spans. Cap summary displays without discarding authoritative records. Task-relative semantic compression is experimental: demonstrate preserved answers and allowed continuations, including after retraction.

A patch records its complete base and affected dependencies. A stale ETag refuses publication; a per-node ETag alone cannot protect a graph-wide invariant. Typed edge deltas reduce copying but do not eliminate shared-ID, reachability or supplier conflicts. Validate the combined candidate and atomically publish. Test two individually valid proposals whose union makes a cycle.

Current consumers require endpoint arrays. Keep them consistent until an expand-contract migration introduces validated derived adjacency and every affected reader/gate supports it. No edge-only writes that leave old endpoint indexes inconsistent.

## 6. Migration, checks and rollback

Publish manifest, claim versions, routes, relations/indexes and receipt bindings at one atomic snapshot boundary. Keep the preceding snapshot readable. Demonstrate interruption before publication, interruption after publication and idempotent retry. Rollback switches the active snapshot, records the event and invalidates derived caches while retaining attempted snapshots and findings.

Validate support, impact and artifact-reproduction closures separately. Adding an unrelated record should preserve mathematical judgments and avoid unnecessary artifact work. Retain global structural checking until incremental equivalence includes remote-cycle, distant-consumer and concurrent-composition controls.

Use T1–T10 in Plan 02, source/link/diff checks for prose, and the smallest meaningful runtime check for implementation changes. Reuse matching receipts; one heavy build at a time. Full Cargo/Lake runs require an explicit request or a changed required gate with no matching result. This plan changes no implementation and starts no build.
