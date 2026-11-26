# Omega Codex DAG plan — version 2

**Date** 26 November 2026  
**State** Proposed D₀ → D₁ architecture for review  
**AuthorityEffect** None  
**Implementation** Awaiting explicit authorization  
**Basis** The attached D₀ → D₁ prompt, the revised Gemini planning suite including Plan 05, targeted source inspection, and separate adversarial and constructive agent reviews.

D₁ should preserve D₀’s claim identities, source editions, terms, receipts, and existing readers while making justification, failure, presentation changes, and external credit queryable. Begin with route semantics and claim-to-evidence correspondence. Keep the horizontal heat map and all 25 loose atlas artifacts in the first reader milestone. Storage consolidation and orchestration changes need measured benefits and an explicit decision.

This document is the successor proposal to [the reviewed master plan](implementation_plan.md). It incorporates its atlas requirements and the subsequent [Plan 05 review](plan_05_review_round1_critique_and_llm_ergonomics.md). Sections F–I resolve which earlier prescriptions carry forward, change, or await a decision. Earlier sprint descriptions remain source material for estimation. Their 31-PR count and 43.7-hour estimate require revision after the semantic pilot.

## A. D₀ inventory and review baseline

### Editions and work state

The reproducible review baseline is Git commit **c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e** in the existing `redesign_research_dag` worktree. Its working tree was clean at inspection. Source links below resolve at that revision. This records the selected state without freezing any checkout.

The supplied main checkout started at **35026df902a17f0933a3c6ff3ec39d2f9ea2b9dc**, with 1,834 deleted tracked files, 16 modified tracked files, and 36 untracked entries reported by Git. Under the user’s preceding commit instruction, the already-written `cognitive_work_network_blueprint.md` was committed alone as **25f6b6b2d**. The planning suite and heat map reside outside Git in Gemini’s brain folder. Their prior edits have no existing Git commit target.

The cached `origin/main` is **db0f5598c25d9c3c8a2de415561e9441a1fe4cbf**. Its delta includes native records `DER-16573` and `DER-16574`, their inventory/manifest data, metric-holonomy evidence, and Chalmers and witnessed-transition experiments. The inspected cached-main diff updates Rust/Lean artifact bindings and adds nine registered declarations to DER-16574, including detector invariance and covariant regauging. Reconcile those updated receipts and the separate experimental sources before implementation from that revision. The current checkout, review pin, and cached remote are distinct editions. The remote server’s current head was not refreshed.

Gemini revised the suite after the preceding review. This investigation uses six pinned Markdown source editions, including Plan 05’s packet, proof-route, and attribution proposals. Plans 02–05 changed again after the first v2 save; the final reconciliation below incorporates their captured late revisions. The source register distinguishes initial review inputs from the frozen final inputs. This investigation produces an external plan. It performs source inspection and checks planning evidence without building D₁.

### Implemented records and services

| D₀ concern | Representation and evidence | Capability and remaining issue |
| --- | --- | --- |
| Canonical records and migration | v1 monograph plus v2 manifest, 256-bucket shards, indexes and migration receipt. [Store guide](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/dag/v2/README.md) | 4,796 nodes and 11,216 edges. Custody and structural parity are inspectable. A single publication policy is needed during coexistence. |
| Node | `DagNodeV2` has ID, statement/digest, bucket, detailed status, terms, locators, revision, gate status and optional alignment/discrepancy/taxonomy data. [Model](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/code/rust/src/checks/checks_g03/src/dag_v2/model.rs) | Records include results, supplied terms, questions, archived workflows and proposals. `DERIVED`, `OWED` and `IMAGINED` are coarse buckets. Evidence and operational permission require additional judgments. |
| Edge | `EdgeTransitionV2` has endpoints, kind, terms, optional premise groups, docs and gate state. Endpoint arrays index both directions. [Schema](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/dag/v2/schemas/dag_v2.schema.json) | `derives`, `supplies_terms`, `extends_to`, `discharges` are classed deductive. `motivates_bridge` is non-deductive. All 11,216 edges are `LEGACY_UNATTESTED`. Premise-group support is unpopulated here. |
| Terms | 116 catalog entries, node `holds_on`/`defines_terms`, and checked supplier edges. [Rust gate](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/code/rust/src/checks/checks_g03/src/dag_v2/gate.rs#L562) | Direct supply is checked. Route-specific inheritance and inference-rule discharge need explicit semantics. Keep Lean kernel axiom reports distinct from between-party Terms. |
| Evidence and four media | Nine locator variants cover local files, Git, Lean, Rust, vectors, databases, object storage and external URIs. 1,984 nodes have primary Lean pointers and 1,176 have Rust-check pointers. | Pointer existence, a run, a formal theorem and correspondence with prose are distinct evidence states. Python experiments and earlier Python receipts retain their historical identity. |
| Proposals and operational controls | Snapshot checks, leases, quarantined node/edge proposals, Rust verification. [Use cases](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/apps/codex_reader/chat_api/use_cases/proposals_and_leases.py) | Reuse existing controls. Patch operations and route-aware invalidation are future work. A gate verdict establishes its listed checks within its scope. |
| Imported routes | TFQM requires all inputs of one route and treats multiple routes as alternatives. `RECORD_PARENT` supplies reading order. [Source semantics](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/dag/v2/indexes/source_graphs_tfqm.json#L4) | Existing semantics can seed native routes. Preserve source IDs, edition and distinctions. |
| Open work | 1,348 open, 21 priced and 1,279 marked discharged. Zero `discharges` edges. Queue reports 1,065 ready and 283 blocked. [Queue](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/dag/next_owed.md) | Prose, inherited taxonomy and other edge kinds hold closure hints. The ready rule includes motivational parents and omits term-supplier edges. |
| Query and packets | Git snapshots, SQLite, source spans, search, term-related cones, omission-aware packets, queues and embedding deltas. [Atlas services](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/apps/codex_search/atlas/README.md) | Reuse the working path. The chat API’s second packet builder has truncation and accounting differences. Zero spans in v2 locators does not mean the estate lacks source slicing. |
| External work | Intake stores bytes and proposes quarantined attachment to a target. Export has bibliography and package metadata. [Intake](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/apps/codex_papers/use_cases/external_ingestion_pipeline.py) | Work, individual result, rights and local contribution need distinct identities. Two theorems in one file share a digest. |
| Migration estate | Rust WDP/CODA, DDA, finite Genesis adapters, cognitive-warfare kernels and contract corpus coexist with LGGR/TFQM imports, retained experiments, and OEWAS/Woland documents. | Repository presence establishes available source. Production wiring requires entry-point evidence. Historical cutover documents contain open binding work. |

### Existing mathematical and runtime mechanisms

| Programme | Inspected source | Reuse and scope |
| --- | --- | --- |
| WDP | `decoder_iff` and `three_window_frustrated_parity_obstruction`. [LocalCompatibility](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/WitnessedDifference/LocalCompatibility.lean#L151) | Record the supplied section and joint compatibility. The parity theorem states individual satisfiability and joint impossibility. Pairwise satisfiability is checked by the companion Rust fixture. |
| LGGR | `ExactLGGRWitness` and `exactPairFactorOrLGGRWitness`. [WorldLGGRWitness](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/LGGR/WorldLGGRWitness.lean#L28) | Expose a pair collapsed by a diagnostic but separated by the required readout. The classical alternative in Prop supplies no general executable search. |
| Presentation identity | `PresIso` composition/inverse, `identify_iff_iso`, `reading_factors`. [PresentationIdentity](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/WitnessedDifference/PresentationIdentity.lean) | Store witnessed equivalence and transport with their laws. A task observing the transport must retain its witness. |
| Compression | `summary_descent_iff_fibre_constant`, `checkSummarySufficient_iff` and an equal-summary/different-future fixture. [SummarySufficiency](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/Reasoning/SummarySufficiency.lean#L80) | Check preservation relative to a finite list, summary, operation and readout. Token count alone establishes a resource bound. |
| CODA | `QDescentGate`, strict descent, `AuthorityPolicy` and residual outcomes. [Descent](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/code/rust/src/wdp_engine/src/coda/q/descent.rs) · [Authority](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/code/rust/src/wdp_engine/src/coda/q/authority.rs) | Reuse typed support/residual traces under declared scope. |
| DDA / Symbol Game | `agent_contract` verifies forms and finite cochain operations. Active E, R, I, M, T. Carrier changes/imports produce `OracleNeeded`. [Contract](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/code/rust/src/wdp_engine/src/ddc/agent_contract.rs#L1) | Reuse failure/operation records. Preserve the unresolved licensing of a carrier change. |
| Genesis | Continuation tables declare `MAX_TERMS = 3`, `MAX_COUNT = 4`, `HORIZON = 2`. [Implementation](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/code/rust/src/wdp_engine/src/genesis_future_compression.rs#L1) | Retain finite bounds when testing future-observation preservation. |
| Woland / OEWAS | Chronological newest-recheck selection and historical typed ingress contract. [Selection](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/dag/derivations/06_wdp/woland_newest_recheck/README.md) · [Ingress](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/education/9_omega_engine_documentation/011_oewoland/09_woland_retinue_v0_1_oewas_ingress.md) | Extend existing ports. The ingress document records incomplete historical bindings, requiring fresh runtime checks before production claims. |
| Swarm and witness accounting | Exhaustion differs from refutation, and origin counting is provenance deduplication. [Ledger](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/WitnessedDifference/SwarmClaimLedgerContract.lean#L1) · [Witness origins](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/code/rust/src/cognitive_warfare/src/witness_independence.rs#L1) | Keep every outcome and record shared sources, models, tests and checker lineage. |

## B. Architectural and mathematical assessment

D₀’s mathematics and detailed dossiers already distinguish many concepts the proposed architecture needs. The frequent gap is between those records and a consumer answering a question about a particular claim version. Make those connections explicit through ordinary read, export and proposal entry points.

The compiler initializes available terms from the complete catalog. It also classifies a claim as `FORMAL_LEAN4` from the presence of a Lean locator. These shortcuts can misrepresent the evidence for displayed prose. `DER-49` is the concrete regression case. Its Lean file checks recorded arithmetic identities, while the node attributes broader matrix-polynomial claims to it. A source-bound receipt alone cannot establish that correspondence. [Compiler](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/apps/codex_papers/use_cases/paper_from_dag_compiler.py#L546) · [Lean scope](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/WitnessedDifference/TrotterCharPoly.lean#L5)

The perfected audit has 942 nodes, 1,303 internal deductive edges and 1,212 incoming boundary edges. An internal-only check is a useful scope. A result can also hold relative to reviewed external premises or supplied terms. Display that judgment and its boundary. Do not require a supplier of host terms to masquerade as a proved theorem.

Failure needs an exact target. `OWE-3665`’s resolver supplies a score-shift countermodel and further bridge terms remain necessary. A negative answer may resolve an obligation, while a partial result leaves a remainder. Record the original success criterion and version. A blanket rule allowing only positive `FULL` closure to appear resolved would hide decisive negative progress.

The constraints \(x_0=x_1\), \(x_1=x_2\), \(x_2\ne x_0\) show the composition problem directly. Each pair has a solution and the triple has none. A database join or a conjunction of green status labels cannot establish a common mathematical presentation. Request a joint witness only when the consuming task actually asserts such a presentation. Preserve incompatible research contexts as identifiable contexts.

A projection recovering an older readout from a richer presentation establishes that recovery under its terms. A necessity claim about the richer construction requires quantification over a declared class. Unique recovery, unique extension and existence of one successful construction are different propositions.

Keep the Chalmers and containerless programmes as research over the shared infrastructure. `ChalmersCoreBridge` explicitly supplies a carrier, shadow terms and projections on the Lean host. Its finite separation results retain those terms. A finite computational carrier, a repository-wide index, an externally held record and a model of participation each have their own role. An internally used distinction needs an account of who accesses it and how. Repository time stamps cannot silently supply internal physical time. Indexed claims need not admit a common physical state. [Bridge source](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/WitnessedDifference/ChalmersCoreBridge.lean#L1)

Apply LGGR to the reader. Two identical colour summaries can hide different answers to “does this proof establish the displayed claim?” Preserve scope, proof correspondence and unresolved counts whenever that is the task. The supplied carrier and type system remain recorded host terms. None of the inspected models constructs participation or qualia as a performed event.


## C. Independent adversarial report and disposition

The independent `dag_adversarial` agent completed nine bounded shell calls against the clean review worktree. Its assignment explicitly challenged both D₀ and the proposed improvements. Its assignment capped investigation at 12 tool calls and 12 minutes. It performed no writes or builds. The exact backend model identifier and per-agent token count were unavailable. A separate execution supplies independent criticism, with shared infrastructure and sources still limiting evidential independence.

| Adversarial finding | Concrete challenge | Response in version 2 |
| --- | --- | --- |
| Evidence presence becomes support | A Lean locator gives `FORMAL_LEAN4`, and catalog membership supplies terms. | Accepted. Repair compiler classification and the term check before increasing automated promotion. Use `DER-49` as a normal-entry-point regression. |
| Alternatives become collective debt | \(\{A,B\}\Rightarrow C\) and \(\{D\}\Rightarrow C\). Withdrawal of A breaks the first route, while D can still support C. | Accepted. Route-local premises and remaining supported alternatives govern the result. A alone cannot satisfy the first route. |
| A narrow validator can miss global damage | Adding \(u\to v\) closes a distant path \(v\to\cdots\to u\). A supplier edit affects consumers outside an incoming cone. | Accepted. Retain global structural validation until equivalent incremental validation covers authenticated reachability and all affected consumers. |
| Ancestor union overstates outstanding terms | A temporary hypothesis A used to derive B is discharged when proving \(A\Rightarrow B\). | Accepted. Record ambient terms, local hypotheses and the inference’s discharge/transport rule. Retain usage provenance while computing the conclusion’s actual terms. |
| Local success fails to compose | The Boolean triangle has three individually satisfiable constraints and no simultaneous assignment. | Accepted. Keep context IDs and require a joint witness for a claimed common presentation. |
| Extension labels overlap | A chosen representative can belong to a necessary equivalence class, with its necessity proof still owed. | Accepted. Necessity, selection and pending evidence are independent dimensions. |
| Observer completion searches supplied operations | The existing panel and adaptive-plan theorems receive observation functions and permitted queries. | Accepted. Search within a supplied grammar and proposal of a new grammar have separate evidence requirements. |
| Containerless reasoning can borrow inaccessible structure | A section-backed decoder receives its section and law. | Accepted. Record supplied structure and participant accessibility. An external witness does not automatically become internal evidence. |
| Facilities already exist | Atlas packets include serialized budgeting, warnings, spans and omission counts. | Accepted. Consolidate the divergent builder. Supply a retrievable omission manifest when listing every omitted ID exceeds budget. |
| Consolidation exceeds demonstrated need | Three stores, new API conventions, strict 6NF and 31 PRs have no measured cost justification here. | Accepted as a planning objection. Keep desired database work as an explicit product decision. Establish dependencies, benchmarks and recovery semantics before adoption. |

The remaining judgments concern the meaning of approval, inference-level term discharge, the scope of the perfected core, and whether database consolidation is independently desired. Section I records alternatives. The critique’s source anchors include [compiler propagation](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/apps/codex_papers/use_cases/paper_from_dag_compiler.py#L851), [global gate checks](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/code/rust/src/checks/checks_g03/src/dag_v2/gate.rs#L465), and [supplied observer panels](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/CognitiveWarfare/ObserverCompletion.lean#L86).

## D. Constructive review

The separate `dag_constructive` agent was commissioned after the adversarial report. Its assigned cap was eight tool calls and eight minutes. It made seven read-only shell calls and performed no builds or mutations. Its exact backend model ID and token usage were unavailable. These are proposals with demonstrations of utility.

| Capability | Construction and reuse | Convincing demonstration |
| --- | --- | --- |
| Find missing terms | `ClaimTerms.nodeOk` detects structural provider gaps. Mathematical restrictions remain proposed repairs. | Remove a provider link and diagnose it exactly. Remove a substantive restriction and retain the candidate until independently checked. |
| Detect equivalent derivations | Candidate search plus checked `PresIso` maps and invariant readings. Preserve attribution and transport witnesses. | Recognize renamed finite presentations. Reject equal-output evidence for an off-image equivalence. Retain distinct XOR automorphisms. |
| Reconstruct minimal dependencies | Bounded inclusion-minimal support sets, with separate cardinality and verification costs. | Exhaustively compare a depth-two fixture with all subsets. Include shared ancestors and alternative routes. Report search limits. |
| Invalidate incrementally | Separate backward support, forward impact and reproduction closures. Reuse restricted `splice_ok_iff` locality. | Match full recomputation after supplier edits, scope changes and retractions, with fewer visited records for unrelated additions. |
| Reconstruct evidence independently | Derive verdict from raw inputs through a separate checked path, recording common dependencies. | Mutate producer labels while keeping raw inputs. Require a disagreement. Then change the input and check both reconstructions. |
| Reuse obstruction patterns | `LocalGlobalSystem` requires sound adapters. `CompleteLocalGlobalSystem` adds a converse separately. | Reuse report and parity adapters, reject a broken map, and show a third adapter costs less than a fresh direct argument. |
| Compress result families | Name the queries and updates the summary preserves. Use finite fibre constancy and update closure. | Compare full and compressed answers before and after a retraction. Removing a scope distinction must yield a collision. |
| Expose non-derivability boundaries | Existing outcomes distinguish exhaustion, operational refusal and witnessed refutation. | Absent route, exhausted budget, bad digest and valid collision produce four scoped answers. |
| Generate research questions | Collision suggests a separating probe, smaller carrier, weaker answer or abandoned factorization. | Find a permitted probe, remove it and report the bounded failure. Check that probe bundles are jointly permitted. |
| Compare alternative presentations | Retain parity failure and compare single-constraint relaxations. | Enumerate assignments for original and repaired fixtures. Record lost constraints and rank only under a declared objective. |

Source connections include [ClaimTerms](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/Reasoning/ClaimTerms.lean#L60), [local-global adapters](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean#L88), and [finite obstruction](https://github.com/dbccpage/omega_codex/blob/c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e/lean4/WitnessedDifference/EngineObstructionGate.lean#L144). Prioritize direction-specific impact, independent reconstruction and query-preserving compression as validation work. Keep support minimization and repair generation bounded experiments until native routes are settled.

## E. Proposed D₁ architecture

### Canonical records and typed relations

Keep stable claim IDs with immutable claim versions. A claim version records the statement, relevant presentation/context, terms, source and evidence references, and scoped judgments. Preserve the old buckets for compatibility. Add the minimum associated records needed to answer the queries below. A small route record with premise rows is sufficient for joint inputs and alternatives.

| Candidate category from the prompt | Version 2 decision |
| --- | --- |
| External research | Source work/version plus individual claim linkage, with rights and original attribution. Research provenance does not assign proof status. |
| Verified derivation | A judgment on an exact claim and route, supported by correspondence and scoped evidence. Preserve current result IDs. |
| Obstruction | Reuse a result or dossier with an exact failed operation, presentation, terms and witness. Add structured indexing where queries need it. |
| Extension | A transition record identifying before/after presentations, operation and preservation results. |
| Open obligation | Retain existing obligation identity, with a versioned success criterion and explicit remainder/closure links. |
| Counterexample | A witness bound to the exact proposition or inference refuted, with scope and reproducible source. |
| Presentation transition | A typed relation with operation-specific semantics. Its construction may itself have proof dependencies. |
| Supersession | A version/history relation with reason, replacement scope and affected references. Earlier claims remain inspectable. |
| Non-derivability | A result quantifying over specified terms and operations, backed by a proof or exhaustive certified finite argument. Timeout and search exhaustion retain their own outcomes. |

Maintain an acyclic projection for justified derivational dependencies. Mathematical equivalence, inverse transport, incompatibility, historical succession, citation and implementation correspondence retain their own relation types and composition rules. An equivalence can be symmetric. Transport can compose only when endpoints and terms match. A transport loop can have nontrivial holonomy. Historical replacement must not be recast as logical implication. Authorization belongs to existing operational policies and their receipts. The database may index all these relations without asserting one universal composition law.

Executable compatibility, equivalence and dependency minimization use declared finite procedures or supplied proofs. When neither supplies a result, return an unresolved judgment with its scope and budget.

A route has an ID, conclusion claim version, jointly required premise versions, inference rule, context, terms in/out, locally discharged hypotheses, evidence bindings and judgment. Terms also identify the parties and suppliers where these are part of the source claim. Introduce optional fields incrementally with explicit unreviewed states for legacy records. Absence of a route does not license guessing one from adjacent cards.

For a fixed snapshot, task and context, compute supported claims as the least closure of reviewed terminal bases under applicable reviewed routes. A route is applicable only when every required premise is supported, the term bindings and inference discharge are valid, evidence matches the exact claim versions, and any required composition witness is present. Multiple applicable routes are alternatives. Supplied host terms are explicit relative inputs. An unseeded support cycle cannot support itself.

Within that fixed policy, adding supported premises is monotone. Retraction, policy changes or term changes alter the premises or rules and require recomputation or equivalent deletion propagation. Keep separate outcomes for obsolete evidence, invalid correspondence, a withdrawn route, a refuted proposition, and unknown support. No surviving known route establishes an unresolved state, unless a separate non-derivability result proves more.

### Presentation transitions and extension judgments

For every \(P_0\to P_1\), store the following ten fields or an explicit unresolved value.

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

A necessity proposition has the form “for every successful construction in class \(\mathcal C\), property F holds.” Require evidence that the comparison class admits a successful construction to avoid vacuous necessity. Uniqueness up to an equivalence is a separate stronger proposition. A lower bound identifies its task, class and cost. `CHOSEN` records an actual selection with its alternatives. `OWED` points to unmet obligations. These labels never replace proof status.

A quotient can preserve one readout while losing another. A gauge change can preserve gauge-invariant observations and retain a changed representative. Attaching a higher cell requires the particular boundary and the law it fills. A new observation needs an acquisition account. Retrodictive agreement with an old theory tests a map from the new presentation. It leaves open the inverse question of discovering or uniquely determining the richer presentation.

### Evidence, corrections and external credit

Attach each receipt to the artifact bytes, toolchain, command/options, check outcome, claim version, scope and acquisition/run provenance. Preserve failed attempts, supersession history and historical receipts. A semantic correction invalidates only the support whose correspondence or scope changed, while historical execution remains a fact about its earlier bytes. Compilation and replay are different operations. A model’s proposed `APPROVED` value is never trusted as its own evidence.

Source intake accepts an unplaced citation or privately shared idea. Store a work ID, version/DOI or repository commit, original creators and preferred credit, exact page/theorem/section, source and license/permission details for prose, code and data, disclosure terms, and contributed claim IDs. Unknown permission permits metadata-only intake. Our local work records whether it cites, imports, adapts, compares or independently reproduces the source, and credits our contribution separately. Export tests must follow that chain into the page, BibTeX, paper and deposit contributor roles. Original authors are not automatically coauthors of our paper.

The source policy and provenance register under `atlas/` remain inputs to this workflow. Citation counts, institutional affiliation, multiple model responses and publication venue are source metadata. Independent reconstruction records who acquired or computed which evidence, shared inputs/checkers and the dependency of each witness. A new actor ID alone establishes no statistical independence.

### Verified external material and proposed use

| Source actually inspected | What the source supports | Decision for D₁ |
| --- | --- | --- |
| Carlos Miguel Patiño, Lewis Tunstall, Ben Burtenshaw and Leandro von Werra, *Scaling Swarms to Thousands of Agents* | Their field report describes PyBot’s large coding swarm, merge congestion, controls on work in flight and an approval exchanged for goodwill. The published article was retrieved from the Space’s public app. Its README is the editor software’s README. | Use a bounded integration queue, independent comparisons and outcome-based progress measures. Treat reported scale and quality as the authors’ experiment. No authority follows from the number of agents. [Article](https://huggingfaceswarms-scaling-swarms.hf.space/) |
| Ziyang Cai and colleagues, *Fork-and-Flush*, v1 | The method carries a workspace into fresh conversational branches, evaluates fixed-horizon trajectories and selects a continuation. | Experiment with retaining receipts, terms, refutations and open obligations across context resets. Include costs and all failed branches. The proposed receipt-retention contract is Omega’s adaptation. [Paper](https://arxiv.org/abs/2610.07447v1) |
| Jimmie Adriazola, RH-Alpoge-Reconstruction | The README records passage-to-Lean correspondence, unresolved human reconstruction, corrections and source attribution. Revision inspected via the API is `b50dae1aa964142b04c11f791812ca7d4962e133`. | Reuse the idea of a passage ledger and explicit unresolved correspondence. Its author’s qualification of the reconstruction is part of the source record. This investigation does not independently certify the RH argument. [Pinned README](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/blob/b50dae1aa964142b04c11f791812ca7d4962e133/README.md) |
| Fiona Y. Wang and Markus J. Buehler, *Self-Revising Discovery Systems for Science*, v1 | They formulate a change of representational regime with a specified preservation map and distinguish transported content from additional content. Their categorical definition has stronger preservation conditions than an arbitrary schema edit. | Record transition maps, preservation tests, costs and residual obligations first. Trial a categorical adapter only when it improves a concrete task. Their preservation of accepted commitments needs an explicit correction operation when old claims are withdrawn. [Paper, ``4.4–4.5](https://arxiv.org/html/2606.01444v1) |

The Hugging Face Space source was pinned to `d118a679f1cdeb689c188d85b617040f86f7de00`. The separately served article HTML had SHA-256 `f1fbaa9f8735e37912d0cfe56ee6eaec09c6b6d036bc357bd0da0510e6873167` at retrieval. These are distinct source identities. Preserve the authors’ citation when recording the idea. The article was fetched read-only after the web tool could not open the Space.

### Swarm mechanisms and their proper home

| Mechanism | Existing support | Proposed boundary and utility test |
| --- | --- | --- |
| Receipt-preserving fork-and-flush | Existing finite ledger and chronological replay records. | Orchestrator chooses branches. DAG retains claim versions, sources and outcomes. Equal-budget comparison must show useful new checked results or decisive countermodels without lost obligations. |
| Presentation-aware context compression | Existing packet assembler and finite summary-sufficiency mathematics. | Query service declares the task, omissions and fetch handles. A counterexample is two equal summaries requiring different answers. Test both static answers and allowed continuations. |
| Obstruction-driven recruitment | DDA terminal results, Woland profiles and OEWAS instruction contracts. | Route a typed obstruction to an existing authorized method with known input/output terms. Compare time and cost to resolve held-out cases. Proposed methods outside the current grammar require their own verification. |
| Composition-aware integration | TFQM routes, WDP compatibility and presentation transport. | Check claim/context compatibility and interactions at integration. Use the triangle and incompatible term bindings as controls. |
| Independent evidence | Origin graph and separated checker IDs. | Record common sources, shared implementations and evaluator lineage. Independently reconstruct a small receipt using separately obtained inputs. Report residual dependence. |

### Reader and the loose atlas files

The first page is a simple horizontal heat map with labelled stages, counts and a text legend. Native rungs, research bands and unplaced nodes remain reachable. Selecting a group lists nodes. Selecting a node opens Prose, Math, Lean, Rust, Connections and Receipts, with stable IDs, keyboard navigation and return to the same selection. Mathematical and reading-order connections are distinguishable in the view.

The [existing review heat map](dag_heatmap_review.html) demonstrates this at c83fe2e6. It has all 4,796 native records and 11,216 edges, 253 indexed mathematical passages and selected inline source excerpts. It is a local snapshot whose original-file links use the review worktree. Generalizing it requires edition-specific links and per-edge state. Four-medium availability must be shown honestly for every node, including unindexed, missing, stale and inapplicable cases.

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



## F. D₀ → D₁ change ledger

Schematic successor \(D_1=T(D_0;\Delta_1,\ldots,\Delta_{10})\). T applies an ordered, reviewed set of changes and yields a candidate with its checks or an explicit unresolved incompatibility. These proposal statuses authorize no implementation.

### Δ1 — Claim/evidence correspondence and terms supply — REQUIRED

**Deficiency and evidence.** The compiler selects `FORMAL_LEAN4` from a locator and seeds supply with the catalog. `DER-49` exposes a scope mismatch.

**Repair, reuse and semantics.** Reuse locators, alignment and receipts. Bind medium correspondence to claim version, terms, declaration/passage and evidence scope. Compute outstanding terms from actual suppliers and inference rules, including temporary-hypothesis discharge.

**Components, preservation and risk.** Compiler, native gate, reader and query service share this interpretation. Preserve IDs, historical receipts and exact prior statements. Legacy correspondence starts explicitly unreviewed.

**Validation, cost and reversibility.** T1 tests normal export with a wrong-but-existing Lean pointer and an unsupplied catalog term. Cost is human correspondence review plus one shared evaluator. Cache bindings by full digest. Revert the metadata reader while preserving records if compatibility fails.

### Δ2 — Joint premises, alternatives and typed closure — REQUIRED

**Deficiency and evidence.** Native premise groups are unpopulated. Debt and terms union all parents. `OWE-3665` has a prose resolution via `extends_to`.

**Repair, reuse and semantics.** Adapt TFQM routes. Separate obligation outcome, review state and remaining gap. Positive completion, refutation, partial result and conditional resolution reference the original criterion. Non-derivability remains a separately scoped result.

**Components, preservation and risk.** Native schema/models, gate, compiler, queue and reader. Reconstruct legacy routes only with source evidence. Preserve unknown membership. An optional unfinished branch must not contaminate supported alternatives.

**Validation, cost and reversibility.** T2 covers joint premises, alternate withdrawal and legacy closure. Fixed-snapshot acyclic support evaluation is linear in inspected premise memberships. Enumerating minimal supports may be exponential and gets a separate cap. Add side records first with compatible legacy rendering.

### Δ3 — Presentation, relation and transition records — RECOMMENDED

**Deficiency and evidence.** Existing presentation/holonomy mathematics exceeds five native edge kinds. Universal acyclicity excludes inverses and loops.

**Repair, reuse and semantics.** Reuse `PresIso`, readout descent and local-global adapters. Add typed side relations and the ten-field transition record. Necessity is quantified, selection is recorded, and debt is linked independently.

**Components, preservation and risk.** Relation schema, inspector, query service and adapters. Preserve source proofs and distinguish readout preservation from isomorphism. A one-way reduction has no inferred inverse.

**Validation, cost and reversibility.** T3 tests reciprocal transport, nontrivial loop readout, retrodiction and finite necessity counterexamples. Per-type laws require maintenance. Pilot two existing presentation families. Side relations can be hidden without changing derivational support.

### Δ4 — Complete structural checks and incremental impact — REQUIRED

**Deficiency and evidence.** Plan 05’s local read scope can miss a distant cycle or outgoing consumer.

**Repair, reuse and semantics.** Retain whole-graph structural checks while scoping expensive replay. Later use a verified reachability/provider/impact index keyed to the whole snapshot. Separate backward support from reproduction dependencies.

**Components, preservation and risk.** Gate/store, index, receipt applicability and caches. Publish record/index changes atomically. Proof-rule or schema changes invalidate affected interpretation caches.

**Validation, cost and reversibility.** T4 compares incremental and full results and injects remote cycles. Initial structural traversal costs O(V+E). Artifact replay dominates. Roll back to full validation and index rebuild. Digest equality establishes bytes while semantic checks remain required.

### Δ5 — External identity, rights and contribution credit — REQUIRED

**Deficiency and evidence.** Intake requires a target and source-digest identity. Export has generic citation and package-creator fallbacks.

**Repair, reuse and semantics.** Extend intake/export with work, version, claim and contribution identities. Permit unplaced metadata-only sources. Bind reuse/disclosure terms to each artifact. Trace corrections to actual downstream uses.

**Components, preservation and risk.** Intake, source registry, medium bindings, export and UI. Preserve original creators, citation and notices. Keep permission and mathematical verification separate.

**Validation, cost and reversibility.** T5 follows two authors and two claims sharing one digest, including metadata-only handling and contributor roles. Metadata scales with source uses and requires human credit/rights review. Disable new copying/export paths while retaining citation records if necessary.

### Δ6 — One packet contract and task-relative compression — REQUIRED for fidelity, EXPERIMENTAL for semantic compression

**Deficiency and evidence.** Chat packets add terms after budgeting and clip statements. Atlas already has stronger budgeting. Packet `TBNF` conflicts with the established wire name.

**Repair, reuse and semantics.** Reuse the assembler and exact source slicing. Use a versioned evidence-packet contract. Reserve `TBNF` for its existing grammar. `PBNF` remains a planning alias pending an actual normal-form law. Count the final envelope and expose truncation and a revision-bound omission manifest.

**Components, preservation and risk.** CLI, API adapter, source index and context consumers. Keep required terms/warnings or refuse an insufficient packet. Complete omitted IDs remain retrievable outside its fixed envelope.

**Validation, cost and reversibility.** T6 covers hubs, tiny budgets and post-retraction queries. Record actual tokenizer usage where exposed and label estimates. Semantic sufficiency is task-specific. Disable family compression independently of ordinary source packets.

### Δ7 — Reader and loose atlas artifacts — REQUIRED

**Deficiency and evidence.** 1,395 nodes lack spine assignment, medium coverage varies, walls show older editions, and the prototype uses local links.

**Repair, reuse and semantics.** Keep the thin reader, claim/source views and all 25 file behaviours. Resolve links by edition, expose per-edge state and show scope when using colour.

**Components, preservation and risk.** Reader, file index and artifact delivery. Preserve IDs, print sheets, TSV columns, deep links and reading-order distinctions. Identify native/imported source editions.

**Validation, cost and reversibility.** T7 covers all 25 files, four media, unplaced nodes, narrow screens, keyboard use and source lineage. Paginate hubs and render displayed records. The existing reader remains a rollback entry point.

### Δ8 — Obstructions, composition and productive failure — REQUIRED for records, EXPERIMENTAL for generated repairs

**Deficiency and evidence.** Failures live in dossiers with uneven query support. DDA carrier changes retain `OracleNeeded`.

**Repair, reuse and semantics.** Index exact obstructed inferences and reuse local-global adapters, residue witnesses and outcome accounting. A repair states changed terms and preservation obligations. Demand joint compatibility when the task asserts it.

**Components, preservation and risk.** Dossiers, evidence service and proposal/queue adapters. Preserve failures and rejected branches. Refusal, timeout and non-derivability remain distinct.

**Validation, cost and reversibility.** T8 combines parity, malformed input, collision and removed-probe cases. Measure adapter cost against direct checks. Disable repair suggestions while retaining failure indexes.

### Δ9 — Existing swarm integration and bounded work in flight — RECOMMENDED, new orchestration DEFERRED

**Deficiency and evidence.** Contributions may share a failure source. The swarm field report illustrates congestion and reciprocal approval. Historical OEWAS binding remains incompletely evidenced.

**Repair, reuse and semantics.** Use existing proposals, leases, Woland, DDA and OEWAS ports. Typed obstructions select eligible methods. Preserve receipts/outcomes across experimental context resets. Actor separation is one property of evidence independence.

**Components, preservation and risk.** Existing orchestration adapters and queue. Runtime deployment needs observed integration and authorization. Source presence alone cannot establish live capability.

**Validation, cost and reversibility.** T9 compares a capped team with the current workflow under equal cost. Measure backlog, integration rejection, valid closures and decisive negatives. Stop a trial that fails to improve useful throughput. Disable its adapter and retain evidence.

### Δ10 — Storage consolidation and physical optimization — DEFERRED pending decision and measurement

**Deficiency and evidence.** Plan 05 identifies hubs and scans, then prescribes multiple stores and strict 6NF without functional/join dependencies or measured workload need.

**Repair, reuse and semantics.** Retain Git records and a rebuildable query view as the default proposal. If PostgreSQL consolidation is chosen, document dependencies, missingness, transaction boundaries and the canonical writer. Zero-null policy is an independent schema decision.

**Components, preservation and risk.** Repository store, database adapters and importer. Removing endpoint edge arrays changes the current integrity invariant and requires coordinated schema expansion. Use full digests for concurrency identity and short forms only for display.

**Validation, cost and reversibility.** T10 checks equivalent reads, stale proposals, crash recovery and rebuild. Additional stores add synchronization/backup costs. Keep old reader/writer compatibility until rollback is demonstrated. Partitioning and a fixed 120-line ceiling are tunable candidates.

### Composition and ordering

Δ1 and Δ2 jointly define support. Δ3 identifies relation semantics before Δ4 changes cycle checks. Δ4 covers supplier edits from Δ1 and routes from Δ2. Δ5 provides source versions for Δ1. Δ6 and Δ7 can start immediately on current read ports with availability labels. Δ8 uses Δ1–Δ3. Δ9 follows stable proposal/evidence boundaries. Δ10 follows the product decision and benchmarks.

A terminal obstruction does not acquire invented consumers. A history link from an obligation to a result must not create a proof cycle. Removing endpoint arrays while old validators require them is incompatible. A positive-only closure rule loses negative results. Merging terms across alternatives loses route scope. Preserving historical bytes is compatible with withdrawing their current acceptance.

### Conflicts with the earlier suite

| Earlier prescription | Version 2 disposition |
| --- | --- |
| 31 PRs and 43.7 hours as one execution unit | Use milestones G0–G5 and re-estimate after measured integration. Application consolidation remains an explicit product decision. |
| Internal perfected-core routes only | Retain as one audit view and also represent conditional results with reviewed external premises and supplied terms. |
| Attestation from receipt hashes | Deterministic record generation still requires reviewed inference use and correspondence. |
| Positive FULL closure required for resolution | Record positive, negative, partial and conditional outcomes against the criterion. |
| Ancestor terms union | Use rule-aware transport and discharge per route. |
| Monotone retraction | Fixed-input support is monotone. Deletions need justified recomputation and distinct stale/unsupported/refuted outcomes. |
| Target-only gate | Preserve global structural checking until incremental equivalence is demonstrated. |
| All omitted IDs inside one capped packet | Supply a bounded envelope and complete retrievable omission manifest. |
| New packet normal form | Use the existing packet service and a versioned contract first. |
| Edge-only writes without endpoint updates | Requires a coordinated derived-index invariant. Current v2 publication must satisfy both endpoint arrays. |
| Mandatory 6NF and three stores | Await data dependencies, product need, cost and recovery evidence. |
| New swarm framework and initial 3D explorer | Extend existing orchestration and start with the horizontal heat map. |



### Reconciliation of concurrent companion-plan revisions

Plans 02–05 were updated after the first version 2 save. Their captured final editions are preserved in the source register. The lead reviewer checked these revisions after the two independent reports; those reports have not been relabelled as reviews of later input bytes.

The later Plans 02–04 now explicitly carry AND-OR routes, obligation-closure records, per-medium scope, multi-claim attribution, bounded packets, typed proposal patches, the thin horizontal reader and the 25-file atlas checks. These are accepted requirements already represented by Δ1–Δ7 and T1–T7. The remaining differences concern their semantics and execution conditions:

| Late prescription or claim | Final version 2 treatment |
| --- | --- |
| Plan 02’s surviving-alternative, unsupplied-term, DER-49, OWE-3665, shared-source-credit and stale-ETag negative controls | Carry forward as concrete fixtures under T1–T6. Test that the original defect fails before fixing it. Proposed commands and test names remain future interfaces, not evidence that these tests exist or pass. |
| Plan 04 puts every code diff and every omitted-file entry inside a 24,000-token packet | A finite envelope cannot promise arbitrary complete inline contents. Split the review into separately scoped packets or refuse an oversized slice. Keep an exact, revision-bound manifest retrievable outside the envelope. No silent code omission; a Merkle digest plus two samples establishes neither complete semantic review nor validity of all generated entries. |
| Plan 03 says typed patches and derived hub indexes eliminate collisions | They reduce full-node rewrites. Concurrent changes can still conflict on graph invariants, shared IDs, reachability, supplier bindings and publication. Use a pinned base, explicit read/write dependencies, compare-and-swap publication and post-composition validation. Test individually valid concurrent proposals whose union makes a cycle. |
| Plan 04’s positive-closure invariant appears to require an obstruction/countermodel record for every green discharge | Require evidence appropriate to the stated criterion. A positive proof does not need a fabricated countermodel; a negative result records the inference it obstructs and can close a refutation task without satisfying a positive proof task. Keep the outcome and readiness display distinct. |
| Plans 02–03 prescribe full workspace builds once per integration wave | Apply AGENTS.md’s narrower rule: reuse matching completed results; start one heavy build only for an explicit request or a required gate with changed inputs and no matching result. Serializing builds controls contention but does not itself justify a full run. |
| Plan 03’s cross-family review, throughput claims and fixed worker counts | Preserve separated roles and source/evaluator lineage. A different model family does not establish statistical independence or certify findings. Worker counts, model availability, prices and runtime versions require deployment-time checks; they are not verified capacity commitments here. Use measured useful outcomes from H. |
| Plan 04’s finding-to-regression loop and bounded review rounds | Carry forward typed dispositions, exact-revision evidence, batched repairs and an explicit unresolved decision record. Do not promise that one regression prevents every future instance of a defect class. Memory writes and external messages still require the authorization applicable to those actions. |

These additions refine the existing deltas and validation cases. They do not authorize a database replacement, automatic source promotion, builds, skill installation, external messages or merges. The preserved source snapshots define the review cutoff; later changes to live Gemini files are a new edition.

## G. Migration plan and validation gates

Gates below are proposed acceptance requirements. The investigation inspected source and previous artifacts. It did not execute future implementation tests.

| Milestone | Implementation sequence after authorization | Exit evidence and rollback |
| --- | --- | --- |
| G0 — Baseline and reader pilot | Select exact source edition, capture migration status, expose existing reader/packet services and carry the 25-file inventory. Reconcile the two newer cached-main claims if using that base. | Known IDs, terms and artifact links resolve. A copied source edition remains separately identifiable. Keep the old reader entry point. |
| G1 — Correct interpretation | Implement Δ1’s compiler/term fixes and a small Δ2 native-route/closure pilot. Use `DER-49`, `DER-52`, `OWE-3665` and one TFQM multi-input route. | T1/T2 pass through real compiler, query and gate entry points. Whole-store invariants still pass. New metadata is additive and old snapshots remain readable. |
| G2 — Typed presentations and source credit | Add two existing presentation families and one external work with two results. Establish countermodel and negative-closure queries. | T3/T5/T8 pass, including original credit in export. Preserve historic statement/receipt versions and legacy aliases. |
| G3 — Complete incremental queries | Consolidate packets, version omission manifests, measure impact/reproduction closures and prototype incremental validation. | T4/T6 match full recomputation and retain independent structural verification. Rebuildable caches have demonstrated crash recovery. |
| G4 — Reader completion | Bind the first heat map to reviewed statuses, sources, transitions, credits, obligations and all loose atlas formats. | T7 passes on current and historical editions. The snapshot and coverage denominator are visible. |
| G5 — Optional scale trials | Evaluate storage consolidation, bounded fork-and-flush, recruitment and family compression only after their prerequisites. | T9/T10, costs and user-readable outcomes decide continuation. Each experiment has its own disable path. |

Independent work includes locator indexing, metadata-only citations and reader accessibility against existing ports. Route interpretation and its consumers require coordinated release. So do schema changes moving endpoint arrays to an index. Establish the architecture while inbound research continues, then process new batches through the same versioned interpretation.

Preserve theorem IDs and legacy aliases, term definitions/suppliers, original provenance, Lean declarations, Rust/Python correspondence, historical counterexamples, replay commands/toolchains, superseded/rejected records, operational boundaries and programme ownership. For each migration batch compare inventories and exact source digests, validate both endpoint indexes, and record every unresolved mapping. Treat references into incomplete imports as visible debt. Keep the source register outside mathematical proof authority.

Publication of a changed graph uses one atomic snapshot boundary for manifest, claim records, route records, relation/index data and receipt bindings. Recheck concurrent proposals against a complete base digest. Keep the prior snapshot readable. A rollback switches the active snapshot and invalidates derived caches. It adds a history event while retaining the attempted snapshot and its findings. The future migration must demonstrate interruption before publication, interruption after publication and retry without duplicate outcomes.

### Named tests and required evidence

| Test | Scenario and required observed outcome |
| --- | --- |
| T1 — Correspondence and Terms | Compile a claim with an unrelated existing Lean declaration and valid file hash. Reject or visibly downgrade the correspondence. List a catalog term without a supplier binding and reject the support. Exercise temporary-hypothesis discharge in an implication proof. |
| T2 — Routes and closure | Compare \(\{A,B\}\Rightarrow C\) and \(\{D\}\Rightarrow C\). A alone fails, A+B succeeds, withdrawal of A leaves D’s route. Preserve route-specific terms. Review `OWE-3665` under its original criterion and expose any remaining bridge obligation. |
| T3 — Typed transitions | Accept witnessed reciprocal transport without creating a derivation cycle. Preserve a loop’s observable holonomy. Show that old-readout recovery does not prove uniqueness of a successor. A second successful extension defeats an unjustified uniqueness claim. |
| T4 — Structural and impact equivalence | Insert a link closing a remote cycle. Change a term supplier with a distant consumer. Compare incremental and full results. Add an unrelated record and observe identical mathematical judgments with less artifact work. |
| T5 — Credit and permissions | Ingest two claims by two authors from one source digest. Preserve pinpoint citations and local contribution through UI, bibliography and export. Metadata-only material supplies no copied prose/code. Source correction identifies exactly the consumers of the corrected claim. |
| T6 — Packet fidelity | Compare CLI/API packet output for ordinary and hub nodes. Count the final serialized envelope including terms and omission metadata. A tiny budget refuses or yields an explicit partial packet. Fetch all omitted IDs by snapshot handle. Find a collision when a compressed scope is removed, including after retraction. |
| T7 — Atlas and UI | Resolve all 25 immediate atlas filenames and their source identities. Exercise both HTML pages, four SVGs, three PDFs, eight TSVs, six Markdown files, one JSON manifest and one YAML map. Check original print dimensions, an SVG node link, a broken reading adjacency, earlier file names, ledger round trip, all four media, unplaced search and keyboard/narrow-screen navigation. |
| T8 — Productive failure | Distinguish operational bad digest, missing route, exhausted finite search and a valid mathematical counterexample. Reject the parity triple as a common presentation. Test repairs with their removed constraints and a probe library lacking the needed separator. |
| T9 — Swarm evidence | Cap work in flight. Carry receipts, terms, rejected attempts and open questions into a fresh context. A label mutation must be detected by independent reconstruction. Compare useful results per cost and integration rejection with the prior workflow. |
| T10 — Storage and concurrency | Rebuild the query view from the selected Git edition, compare reads, submit a stale patch and refuse it, interrupt publication and recover, and migrate old endpoint-array consumers safely. Record cold/warm latency, memory and storage at each tested scale. |

The test inventory is broader than a JSON schema check. A passing file digest alone cannot satisfy correspondence, independence or composition tests. Use the smallest repository check covering the changed inputs. Reuse passing build evidence only when source, dependencies, toolchain and flags match, and observe the repository’s one-heavy-build rule.

## H. Research roadmap and 24-month sustainability

The immediate work is G0/G1 plus the thin reader. This closes known interpretation gaps and produces visible research value before application consolidation. Inbound migration can then supply evidence to G2/G3 incrementally. Family compression, operation synthesis and larger orchestration experiments remain later research with a declared baseline.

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

## I. Decision ledger before implementation

These are concrete choices for the user’s architectural judgment. The recommended column guides the proposed plan and is not an approval record.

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

Several choices can be settled independently. Implementation of route propagation requires the first four, while database design can remain deferred. New private-source handling requires an explicit contributor disclosure policy before copying private material. The user’s implementation approval remains a separate step after this report.

## J. Claim hygiene, evidence and completion of this investigation

| Label requested by the prompt | Use in this report |
| --- | --- |
| PROVED | Reserved for an exact mathematical statement with an identified proof and its terms/axiom dependencies. Existing Lean declarations are inspected as recorded formal results. This review performs no fresh compilation or axiom replay. |
| CHECKED | File identities, source existence, plan coverage, and the separately recorded prior browser checks have their actual scopes. Future T1–T10 acceptance tests remain proposed. |
| OBSERVED | Current Git states, source-code behaviours, plan contents and fetched external reports. External authors’ reported experiments retain that attribution. |
| ASSUMED | The proposed delivery constraints and future workload scenarios, explicitly conditional. Existing mathematical “Terms” retain the repository’s wording and between-party meaning. |
| CONJECTURED | Open research such as automatically proposing useful new presentation operations or containerless reconstruction. |
| PROPOSED | D₁ records, algorithms, interfaces, migration gates, experiments and decision recommendations. |

Source-level dependency statements include the Chalmers and EngineObstructionGate modules’ declared `propext`/`Quot.sound` ceiling, the classical alternative in LGGR’s `exactPairFactorOrLGGRWitness`, and the constructive finite-list hypotheses of `summary_descent_iff_fibre_constant`. Exact axiom reports belong to each selected declaration and its pinned receipt. Source comments alone are insufficient for a fresh axiom audit.

The two agents used 9 and 7 read-only shell calls respectively, sequentially commissioned. Their exact backend IDs and separate token usage were unavailable. The parent used targeted source/index reads, primary-source web retrieval and planning checks. No model-provider diversity is claimed. The earlier user-authorized blueprint commit is distinct from this read-only D₀ investigation. The saved report is outside the repository.

This review is bounded to the pinned D₀ implementation, named mathematical mechanisms, current planning suite and selected primary external sources. It did not replay every theorem, certify the external RH reconstruction, validate physical claims, or benchmark the proposed 24-month workloads. The remaining work is explicit in the change, test and decision ledgers.

The narrow defensible outcome for D₁ is a research record whose claim versions, supporting routes, terms, failure witnesses, source credit and presentation changes can be inspected and checked with stated scope. Global mathematical consistency, autonomous discovery of new laws and a construction of physical or conscious experience remain separate research obligations.

## Source register and coverage

The independent reviews and initial synthesis used these SHA-256 input editions. These links point to live Gemini documents; Plans 02–05 subsequently advanced. Frozen copies of the final reconciled editions follow this initial register.

| Input | SHA-256 |
| --- | --- |
| [implementation_plan.md](implementation_plan.md) | 572943681fd811d04ceaf70100e8362ce6bfc096c7c06c74a913cfe2a3fc2f99 |
| [plan_01_sagas_and_schema_blueprint.md](plan_01_sagas_and_schema_blueprint.md) | 5b6c26edda2508883af04ffdc0085e44658cb1fe5b4d1ddac714712d0826f065 |
| [plan_02_tdd_and_verification_attack.md](plan_02_tdd_and_verification_attack.md) | e45b01306b864af8bf20d9236639c617f6b880b38460bdc8e7a9c8623a8066c9 |
| [plan_03_parallel_swarm_models_and_skills.md](plan_03_parallel_swarm_models_and_skills.md) | d775ba3b817397790cb9b8fc0b3afb48f695913dae525cbb36f8fc586f42e25d |
| [plan_04_codex_adversarial_review_workflow.md](plan_04_codex_adversarial_review_workflow.md) | 2e766afacb599d534f7003199c24db1e95f5b2406f40695118bf2d3f2b5ecc38 |
| [plan_05_review_round1_critique_and_llm_ergonomics.md](plan_05_review_round1_critique_and_llm_ergonomics.md) | d5003c023f8181bf93fc5dcc4bdb920371d52c7a1df45eff086cf62327581eb6 |

### Frozen final input editions

These six byte-preserved copies are the final reconciliation inputs. The first two match the initial review; the four companion revisions are the later versions inspected during handoff. Subsequent live edits do not change this record. Their contents are source proposals, not adopted requirements except where version 2 explicitly accepts them.

| Captured input | SHA-256 |
| --- | --- |
| [implementation_plan.md](implementation_plan_v2_inputs/implementation_plan.md) | 572943681fd811d04ceaf70100e8362ce6bfc096c7c06c74a913cfe2a3fc2f99 |
| [plan_01_sagas_and_schema_blueprint.md](implementation_plan_v2_inputs/plan_01_sagas_and_schema_blueprint.md) | 5b6c26edda2508883af04ffdc0085e44658cb1fe5b4d1ddac714712d0826f065 |
| [plan_02_tdd_and_verification_attack.md](implementation_plan_v2_inputs/plan_02_tdd_and_verification_attack.md) | c0e5ec0336f6f7d06e305831753d4d94decfa7c4b7af7de4f0199fd91bde53b7 |
| [plan_03_parallel_swarm_models_and_skills.md](implementation_plan_v2_inputs/plan_03_parallel_swarm_models_and_skills.md) | 8ca5e57563b594661d75541b1d83be95c5b1fb4ffe2df0e5aa4af0690db211ab |
| [plan_04_codex_adversarial_review_workflow.md](implementation_plan_v2_inputs/plan_04_codex_adversarial_review_workflow.md) | 1c56d0db3ef9f0e832055881460a3e785f2fe53e784795161f3a1e0580691ba8 |
| [plan_05_review_round1_critique_and_llm_ergonomics.md](implementation_plan_v2_inputs/plan_05_review_round1_critique_and_llm_ergonomics.md) | d5714936c7286509e1477d85f566ea0d4d448f13aa75266138c59a95b4fe97b5 |

The [user-supplied investigation prompt](C:/Users/a343o/.codex/attachments/41fd14ec-5bad-4a58-b621-c493382030eb/pasted-text-1.txt) has SHA-256 845541fa6cd3cfccb91d9c3670515229c981add7cdc6eb1173c5f7a8d38a4317. Source links in this report are pinned to the reviewed Git edition, except explicitly dated external publications and their identified versions. The 25-file atlas inventory is carried forward verbatim from the revised input plan.

The previous browser verification covered the saved heat-map exhibit at c83fe2e6, desktop and 390-pixel viewport, all 25 original-file links, unplaced-node search, keyboard traversal, nine MathML expressions on TFQ-0548, DER-49 scope inspection and OWE-3665 lineage. It found no runtime errors or external network requests during those interactions. This report reuses that result for the unchanged exhibit and treats T1–T10 as future requirements.


The 16 prompt sections are covered as follows.

| Prompt requirement | Report location |
| --- | --- |
| 1–2 Objective and D₀ baseline | Opening and A |
| 3 Mathematical role and productive failure | B, E and Δ8 |
| 4 Proposed categories and extension labels | E and decision ledger |
| 5 Distinct relationship structures and existing programmes | A and E |
| 6 Ten transition fields and retrodiction | E |
| 7 Containerless programme | B and I |
| 8 External research and five swarm mechanisms | E |
| 9 Independent adversarial review | C |
| 10 Constructive review and utility demonstrations | D |
| 11 Change calculus with costs and compatibility | F |
| 12 Preservation and migration | G |
| 13 Twenty-four-month sustainability | H |
| 14 Bounded execution and resource accounting | A and J |
| 15 Deliverables A–J | Corresponding sections |
| 16 Stop at proposed plan | Implementation remains awaiting user authorization |
