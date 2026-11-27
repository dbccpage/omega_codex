# Plan 05 — Evidence Register, Contradiction Resolution and Packet Fidelity

**Status:** Planning only — synchronized with version 2 on 26 November 2026.  
**AuthorityEffect:** None. This PR changes planning documents only; it does not implement or run the proposed system. The user authorized this PR's merge after required checks pass.  
**Execution handoff:** After merge, Gemini reviews this version 2 suite and the [handoff](GEMINI_HANDOFF.md), then implements under the user's review-and-go task. Planning status describes this PR, not a permanent stop on that subsequent authorized work.  
**Pilot addendum:** Three original Algebrica-style pages for DER-52, DER-49 and OWE-3665; T7-CMP/T7-COR are proposed checks, not performed results.  
**Controlling design:** [Version 2](implementation_plan_v2.md), including its late companion-plan reconciliation.  
**Review baseline:** `c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e`; this is a pinned review edition, not a claim about today's `origin/main`. Re-pin the implementation base before executing any future slice.  

**Master:** [Master plan](implementation_plan.md). **Historical audit:** [Frozen Plan 05](implementation_plan_v2_inputs/plan_05_review_round1_critique_and_llm_ergonomics.md).  
This document separates recorded D₀ observations from proposed repairs and future measurements. The historical census below is retained at its exact edition. This planning synchronization does not recompute the full census or rerun theorem/build checks.

## 1. Evidence and edition rules

Version 2 is the source-grounded investigation and independent-review record. Its input snapshots preserve the earlier master and companion plans; the live suite now resolves their conflicting prescriptions in the text of each responsible plan.

Keep the review pin `c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e` distinct from the later cached `origin/main` edition described in version 2. Counts, line numbers, status labels and costs are edition-specific. Do not present the review pin as today's remote head. Re-pin and reconcile changed bindings before implementation.

Use PROVED only for the exact established theorem and its terms/kernel axiom dependencies. CHECKED identifies a performed check and its scope. OBSERVED identifies source inspection or measured behavior. CONJECTURED identifies open research. PROPOSED identifies future records, algorithms, interfaces and tests. A source comment, prior receipt and fresh replay are different evidence.

## 2. Historical D₀ census retained for traceability

These are observations recorded by the preceding review, not fresh results from this document edit. The source witnesses remain tied to c83fe2e6. The final column reports that prior reconciliation.

| Subject / Metric | Round 1 Claim | Recorded Disk Reality (`c83fe2e6`) | Exact Source Witness | Status |
| --- | ---: | ---: | --- | --- |
| **Immediate `atlas/` files** | `25` regular files + `archive/` | **`25`** regular files + **`1`** subdir (`archive/`, `8,357` files: `8,322` unreferenced, `35` referenced) | `Path('atlas').iterdir()`, `dag/taxonomy/summary.json` | Recorded match |
| **Total DAG v1 / v2 Nodes** | `4,796` | **`4,796`** (`OWED: 2,691`, `DERIVED: 2,095`, `IMAGINED: 10`; `gate_status`: `LEGACY_UNATTESTED: 2,364`, `OWED: 1,422`, `APPROVED: 1,010`) | `dag/derivation_dag.json`, `dag/v2/manifest.json`, `dag/v2/nodes/` | Recorded match |
| **Total DAG v1 / v2 Edges** | `11,216` (`LEGACY_UNATTESTED`) | **`11,216`** (`LEGACY_UNATTESTED: 11,216`, `0` unmatched; `supplies_terms: 4,972`, `motivates_bridge: 2,829`, `extends_to: 1,971`, `derives: 1,444`, `discharges: 0`; `terms_docs: 0`) | `dag/v2/edges/`, `dag/v2/manifest.json` | Recorded match |
| **942-Node Perfected Core Boundary** | `942` perfected; `1,303` internal; `1,212` entering (`8,387` deductive) | **`942`** `PERFECTED` (`20` `CONDITIONALLY_PERFECTED`, `3,834` `NON_PERFECTED`); `8,387` deductive edges: **`1,303`** internal, **`1,212`** entering (`supplies_terms: 1,133`, `derives: 62`, `extends_to: 17`), **`692`** leaving | `dag/tripartite_correspondence_audit.json`, `dag/derivation_dag.json` | Recorded match |
| **Obligations & Queue** | `1,348` open (`1,208` no outgoing), `21` priced, `1,279` discharged (`0` `discharges` edges); queue `1,065` ready / `283` blocked | **`1,348`** `OPEN_PROOF_OBLIGATION` (`1,208` with `0` outgoing), **`21`** `PRICED_PROOF_OBLIGATION`, **`1,279`** `DISCHARGED_PROOF_OBLIGATION` (`0` `kind: "discharges"` edges); `next_owed.md:12` = `1,065` ready / `283` blocked | `dag/v2/nodes/`, `dag/v2/edges/`, `dag/next_owed.md:12` | Recorded match |
| **`OWE-3665`, `OWE-10`, `OWE-05/06`** | `OWE-3665` prose `"Resolved by DER-33665"` via `extends_to`; `OWE-10` 2 `motivates_bridge` / 0 deductive; `OWE-05/06` 0 outgoing | **`OWE-3665`**: `DISCHARGED_PROOF_OBLIGATION`, `LEGACY_UNATTESTED`, incoming `EDGE::DER-33665::extends_to::OWE-3665`, `0` outgoing; `OWE-10`: `2` `motivates_bridge` (`OWE-4778`, `OWE-6309`), `0` deductive; `OWE-05`, `OWE-06`: `0` outgoing | `dag/v2/nodes/a4/owe-3665.json`, `dag/v2/edges/02/edge__der-33665__extends_to__owe-3665.json` | Recorded match |
| **Spine Unplaced Nodes** | `1,395` unplaced | **`1,395`** (`4,796 - 3,401` assigned in `codex_spine.json`) | `dag/codex_spine.json` | Recorded match |
| **Medium Pointers** | `1,984` Lean / `1,176` Rust | **`1,984`** nodes with Lean pointers (`lean_file`/`lean_module`/`receipt_json`/`lean_theorems`); **`1,176`** with `rust_checks` (`461` also have `rust_modules`) | `dag/derivation_dag.json` | Recorded match |
| **`DER-52` & `DER-49`** | `DER-52` across 4 media; `DER-49` Lean/Rust scope mismatch + missing Python path | **`DER-52`**: Prose (`der_52_*.md`), Math (`graph.math`), Lean (`LocalCompatibility.lean`, `15` theorems), Rust (`local_observation.rs` + `4` `rust_checks`); **`DER-49`**: DAG claims general `3x3` matrix-word invariance (`LEAN4_AND_RUST_VERIFIED`), whereas `TrotterCharPoly.lean:5-15` checks `33` `evalCleared`/dimension/multiplicity constants for `M=1..3`, Rust computes `G^{(2)}_{4,M}` for `M<=8`, and prose `:80,83` cites absent `code/python/` | `dag/v2/nodes/b2/der-52.json`, `dag/v2/nodes/b8/der-49.json`, `TrotterCharPoly.lean`, `trotter_poly.rs` | Recorded match |
| **Historical Open & Wall Counts** | `1,353` open rows; `4,769` nodes / `11,088` edges on wall | `csv.DictReader` yields **`1,353`** unique `dag_id` rows (`e61d056e`; raw `splitlines()` = `1,365` due to embedded newlines); `reconstruction_wall.svg` prints **`4,769`** / **`11,088`** | `atlas/reconstruction_open.tsv`, `atlas/reconstruction_wall.svg` | Recorded match |
| **Estate Taxonomy Counts** | `2,654` Lean, `4,569` Rust, `9,027` derivations, `8,322` archive, `1,967` exp, `2,564` edu, `369` NF, `33` relocations, `103` Python-gated | All 9 counts match `dag/taxonomy/summary.json`, `atlas_relocations.tsv`, and `tripartite_correspondence_audit.json` (`RECORDED_UNDER_PYTHON: 103`) | `dag/taxonomy/summary.json`, `dag/tripartite_correspondence_audit.json` | Recorded match |
| **`dag_heatmap_review.html`** | `4,796` nodes, `11,216` edges, `253` math passages, `0` missing paths | Decoded gzip+base64 payload: `rev=c83fe2e6...`, `4,796` nodes, `11,216` edges, **`253`** `math` entries, `3` `snips`, `335` `tax`, `1` `caseNotes`, **`0` missing of `9,647` unique paths** | `dag_heatmap_review.html` Script 1 | Recorded match |

The historical open-register and wall counts intentionally differ from the newer native graph. Preserve those editions rather than rewriting their evidence to make the counts match.

## 3. Concrete defects and planning dispositions

| D₀ observation or earlier prescription | Corrected requirement | Owner / test |
| --- | --- | --- |
| Compiler chooses FORMAL_LEAN4 when any Lean locator exists. | Require evidence bound to the exact claim version and reviewed scope/correspondence. DER-49's narrower arithmetic/finite checks cannot silently certify a broader claim. | Plan 01 G1; T1. |
| Compiler starts supplied terms from the whole catalog. | Require actual supplier bindings plus rule-level transport/discharge. Separate ambient terms from temporary hypotheses. | Plan 01 G1; T1. |
| Any-parent owed propagation and pooled ancestor terms conflate alternatives. | Joint premises within each route; alternatives across routes; retain only applicable route terms and conclusion terms after discharge. | Plan 01 G1; T2. |
| Retraction described as a monotone Horn update. | Monotonicity holds for additions under fixed premises/rules/policy. Deletion or changed policy requires recomputation or equivalent deletion handling. Unknown support is not refutation. | Plans 01/02; T2/T4. |
| All 1,279 prose-discharged obligations lack discharges edges at this pin. | Review exact success criteria; record positive, negative, partial, conditional or historical outcomes, evidence and remaining debt. Preserve old labels as history. | Plan 01 G1/G2; T2/T8. |
| A positive FULL closure is required for any completed question, or every positive closure is required to have a countermodel. | Positive proof and refutation tasks need their respective evidence. Do not invent countermodels for positive proofs or convert a negative result into proof of its target. | Plans 01/02/04; T2/T8. |
| Perfected-core attestation is treated as unconditional support. | Separate internal-only audit coverage from conditional boundary-aware support. Review inference and correspondence, not just file hashes. | Plans 01/02; T1/T2. |
| Target-only gates and edge-only writes are assumed sufficient. | Retain complete structural checks; cover remote cycles and distant consumers. Keep endpoint arrays consistent until every consumer migrates. | Plans 01–04; T4/T10. |
| Shared source digest and mandatory attach_to collide with multiple external results. | Work/edition/result identity, optional DAG attachment, original credit, pinpoint anchors, modality rights and local contribution roles. | Plan 01 G2; T5. |
| Generated creators replace original source authors. | Preserve source authors and distinguish local contribution roles through page, bibliography and export; authorship of a new paper is separate. | Plans 01/02; T5. |
| Packet terms are appended after budgeting and statements are silently clipped. | Count the final envelope, retain required terms/warnings or split/refuse, mark truncation and expose revision-bound fetch handles. | Plans 01/02; T6. |
| Every omitted ID/path and all code diffs must fit one bounded packet. | Keep a complete fetchable manifest; split code review into explicit scopes or refuse. No silently unreviewed code inside a claimed complete review. | Plans 02/04; T6. |
| Typed patches are said to eliminate contention. | They reduce copying. Validate read/write dependencies and the combined snapshot; reject stale bases and conflicts including cycles created by concurrent proposals. | Plans 01/03/04; T4/T10. |
| Full workspace builds run automatically once per wave. | Reuse matching completed results. A full run needs an explicit request or a changed required gate with no matching result; serialize heavy jobs. | Plans 02–04. |
| Mandatory 6NF, three stores, FastAPI replacement and cloud sync precede reader value. | Start with existing services and authoritative Git/rebuildable views. Defer consolidation pending product need, dependency analysis, measurements and recovery design. | Plan 01 G5; T10. |
| Necessity, actual choice and open debt form one exclusive enum. | Record the three judgments independently. Necessity needs a declared successful comparison class; uniqueness and least cost are separate claims. | Plan 01 G2; T3. |
| New framework, fixed provider/model roster, worker counts and 31 PRs/43.7 hours are execution commitments. | Reuse current runtime ports, bound work in flight, select actual capacity at execution and re-estimate after G0/G1. | Plans 01/03. |
| Different models/actors automatically establish independent evidence; one regression prevents a whole defect class forever. | Preserve evidence/evaluator lineage, independently reconstruct selected results, and measure recurrence and integration rejection. | Plans 03/04; T9. |
| Advanced visualizations become the initial UI. | First deliver the horizontal heat map, node list and four-media detail; preserve all 25 loose atlas files. Advanced views remain optional later work. | All plans; T7. |

The PR #592 review also restores all ten presentation-transition fields from version 2 in Plan 01, makes T10 mandatory at the first affected publication/migration slice rather than only optional G5, and requires predeclared human-sample thresholds for T7-CMP. The execution handoff distinguishes this planning-only PR from Gemini's subsequent review-and-go task.

These contradictions are resolved in the planning prescriptions. The observed implementation defects remain open until their corresponding slices are implemented and checked.

### Historical wording and structural corrections carried forward

The minimal-chain scripts already had 14, 11 and 20 assertions at the review pin. The repair question is execution coverage and behavior under optimized Python, not whether they contain zero assertions. Preserve real failure checks when those scripts are within the selected slice.

The stdlib server's recorded 1,112 lines do not justify replacing its framework. The old SQL proposal's domain values, partition keys and missing relvars are conditional design issues if that storage option is selected. An edge enum or DDL constraint cannot establish sound inference.

Use `Terms`, `holds_on` and `supplies_terms` for the repository's between-party meaning. Existing legacy identifiers stay unchanged until their own rename work. Keep Lean kernel axioms in their actual formal role. Avoid assigning source metadata, institutional affiliation or publication venue proof authority.

The existing HTML exhibit uses a machine-local atlas link and an edition-wide statement that all edges are LEGACY_UNATTESTED. Preserve the exhibit as a historical snapshot; future reader reuse needs portable edition-specific routes and per-edge status.

## 4. Packet and storage observations

The figures below are earlier on-disk observations. Byte/4 token estimates are rough and have no asserted ±15% accuracy bound. Runtime latency, cost savings and scalability require measurement.

| Bloat / Failure Source | Measured Reality (`c83fe2e6`) | Impact on LLM Agents |
| --- | --- | --- |
| **Top-level monoliths (`atlas/` + `dag/`)** | `25` `atlas/` files = **`45,238,614` B (`45.24 MB`, ~11.3M tok)** (`atlas_claim_ledger.md` `10.50 MB`, `atlas_claim_map.yaml` `7.12 MB`); `dag/derivation_dag.json` = **`16,915,881` B (`16.92 MB`)**; `atlas/archive/` = `8,357` files (`396.3 MB`). | Loading these complete monoliths into a bounded worker context is unsuitable; use revision-bound slices. |
| **`dag/v2/nodes/` inline bloat & outliers** | `4,796` files = **`18,598,180` B (`18.60 MB`)** (mean `3,878` B / `~970` tok; P99 `11,345` B). Outliers: **`OWE-3000`** = **`117,774` B** (`2,400` inline edges), **`OWE-01`** = **`106,473` B** (`2,225` inline edges), **`DER-9710`** = **`23,605` B** (`250+` inline theorem names), **`DER-263`** = `21,353` B. `subjects[]` consumes **`3.86 MB` (`20.8%`)** via repeated 64-char `statement_sha256` strings. | Whole-node replacement copies large endpoint records and increases shared-write conflicts; token figures are rough byte-based estimates. |
| **`0 / 14,327` line spans & schema block** | **`0` of `14,327`** `ArtifactLocator` entries carry `line_start`/`line_end`. `dag_v2.schema.json:101-136` sets `"additionalProperties": false` on `LeanDeclLocator` and `RustCheckLocator`, **forbidding** `line_start`, `line_end`, `symbol`, and `theorem_spans`. | Workers solving gaps cannot slice `.lean`/`.rs` symbols and fall back to whole-file reads. |
| **`TBNF` naming collision** | `normal_forms/nf.representation.tbnf.yaml` and `normal_forms/nf.representation.tbnf.md:144-184` define **`TBNF`** as a **38-symbol wire-string grammar** (`a-z`, `0-9`, `<`, `>`), unrelated to LLM packet token budgets. | Calling LLM packet budgets `TBNF` in `implementation_plan.md:81,96` and `plan_01:86` invites schema/module collision. |
| **Split-brain `chat_api` packet builder** | `dag_v2_store_adapter.py:452-571` silently truncates `statement[:800]` and `supplier.statement[:400]` without `truncated` flags, grabs raw `incoming_edge_ids[:4]`, appends `term_defs` **after** the token-budget loop (`lines 526-553`), and runs `O(N)` scans per term. | Packets silently exceed `token_budget`, drop key premises, and hide missing source context. |
| **Full-store scans & full-node `ProposalV2` copies** | `ShardedDagV2ReadAdapter._load_unlocked()` and `FsStoreReader` (`store.rs:114-124`) scan all `16,012+` JSON files (`17.3k–24.4k+` post-Saga 3) per cold load or `verify_proposal` (`gate.rs:55`). `CreateEdgeProposalUseCase` clones whole `from_node`/`to_node` JSON (`106.5 KB` for `OWE-01`) into `ProposalV2.nodes`. | Cold-load latency and concurrent-proposal costs require measurement; full-node replacements create avoidable copying and shared-write risks. |

### Versioned packet contract

Reuse the existing atlas assembler and reconcile CLI/API behavior. Reserve `TBNF` for its existing 38-symbol wire grammar. `PBNF` remains a planning alias until a normal-form law is actually specified and demonstrated.

A packet states its exact source edition, task/context, required terms and warnings, selected claims/routes/evidence, source spans, counting method, explicit truncation and next-fetch handles. Count the final serialized envelope, including metadata and terms.

For a declared candidate cone C, the included set I and omitted set O must form an exact disjoint partition: I ∩ O is empty and I ∪ O = C. The bounded envelope may contain only O's count, identity/digest and fetch handle; O itself remains completely retrievable at the same snapshot. A truncated enumeration cannot masquerade as the full cone.

Default derivation packets use the repository's 3,000 estimated-token budget with a normal 2,500–4,000 slice. Suggested Tier-0/1 sizes, 120-line slices and a 24,000-token review envelope are operational targets. Count with the configured tokenizer where possible, label estimates, and split/refuse when required evidence cannot fit.

Source spans bind path, revision, symbol and exact line interval to source identity. Paginate hub neighbors and theorem lists. Do not remove authoritative items to meet a display limit. A fetch handle must fail clearly or resolve the pinned edition if the live file has changed.

### Task-relative compression and closures

Summary sufficiency is relative to specified questions. Test two equal summaries that require different answers. If future changes are allowed, require the corresponding update/continuation property; static answer preservation does not survive every retraction automatically.

Keep mathematical support closure, change-impact closure and artifact reproduction closure distinct. A source edit may stale a receipt without refuting the proposition. An unrelated record should not change mathematical judgments or require unrelated replay.

Global structural checks remain until incremental validation is equivalent for the declared mutation class. An incoming cone alone misses remote reachability and supplier consumers. Derived indexes require validated freshness and atomic publication.

## 5. Atlas preservation and UI

The [master inventory](implementation_plan.md#inventory-of-files-directly-under-atlas) preserves **all 25 loose atlas files**: **2 HTML, 4 SVG, 3 PDF, 8 TSV, 6 Markdown, 1 JSON and 1 YAML**. Keep original bytes, source identities, historical counts, print dimensions, links, TSV meanings, provenance and ledger/map relations. The archive tree is outside this inventory.

The initial **horizontal heat-map UI** leads from a labelled stage to a node and its **Prose, Math, Lean, Rust, Connections and Receipts**. Expose missing/unindexed/stale/inapplicable media, scope mismatches, criterion-sensitive outcomes and unplaced nodes. Preserve keyboard/narrow-screen navigation, deep links and selection on return.

The early reader is G0; G4 completes reviewed evidence/history bindings. A database migration, worker feed, treemap or 3D visualization is not a prerequisite. T7 checks the original-file behaviors and foundational examples, not merely that 25 filenames appear in a menu.

### Algebrica debate disposition and three-page pilot

The requested FOR/CON/MEDIATOR debate supported an original explanatory pilot inside the existing reader. It did not establish an available Algebrica proof backend, authorize copying its corpus or justify reorganizing derivations. The [master pilot](implementation_plan.md#three-page-algebrica-style-pilot) adds exactly DER-52, DER-49 and OWE-3665; no fourth page is included.

| Debate finding | Planning response and remaining evidence |
| --- | --- |
| Examples, figures and concept navigation may make existing research easier to understand and challenge. | Test three original pages alongside G0/G1 and integrate checked views at G4. T7-CMP measures the proposed benefit; it has not run. |
| Correct hashes and metadata can surround an incorrect explanation. | Bind substantive paragraphs/examples/figures to exact source scope and require expert correspondence review. DER-49 is a discrepancy page while its mismatch remains. |
| Exposition can merge different checks or turn a negative result into positive closure. | DER-52 must distinguish Lean and Rust coverage; OWE-3665 must show the failed inference and residual bridge in place. Include both distinctions in the answer rubric. |
| A second editorial corpus creates drift and hidden maintenance. | Canonical derivation prose owns the explanation; generated pages/exports share a dependency manifest. T7-COR tests complete correction propagation, including captions and exports. |
| Apparent speed can measure misunderstanding rather than usefulness. | Report correctness and all attempts first. The proposed 25% median time target uses matched correct tasks only; added critical scope/credit errors block expansion. |
| Authoring, review and correction costs are unknown. | Set a bounded pilot budget and record actual effort plus one upstream-correction cycle before proposing expansion. |

These are planning requirements from source inspection and debate, not completed comprehension trials, fresh theorem checks or demonstrated publishing automation. The evidence cases were inspected at Omega revision 25f6b6b2d; keep that separate from the c83fe2e6 historical census above. Version 2 remains the unchanged investigation record.

All 25 loose atlas artifacts, their foundational explanations and native formats stay preserved. The horizontal heat-map UI remains the initial entrance, with Prose, Math, Lean, Rust, Connections and Receipts. Preserve historical versions during correction; flag derived current views rather than changing original atlas bytes.

## 6. Version 2 change crosswalk

| Version 2 delta | Live-plan home and status |
| --- | --- |
| Δ1: correspondence and Terms supply | Plan 01 G1, Plan 02 T1, Plan 04 review invariant — required. |
| Δ2: joint premises, alternatives and closure | Plan 01 G1/G2, T2/T8 — required. |
| Δ3: typed presentations/relations/transitions | Plan 01 G2 and T3 — recommended bounded pilot, not a universal category imposed on all research. |
| Δ4: complete structural checking and impact | Plan 01 G3 and T4/T10 — required; global coverage retained. |
| Δ5: external identity, rights and credit | Plan 01 G2 and T5 — required. |
| Δ6: one packet contract and compression | Plans 01–04 and T6 — fidelity required; semantic compression experimental. |
| Δ7: reader and loose artifacts | Master inventory, Plans 01–04 and T7 — required; horizontal first view. The three-page pilot adds T7-CMP/T7-COR under G0/G1 and G4. |
| Δ8: obstructions and productive failure | Plan 01 G2 and T8 — structured records required; generated repairs experimental. |
| Δ9: existing swarm integration | Plan 03 and T9 — bounded reuse recommended; new orchestration deferred. |
| Δ10: storage consolidation | Plan 01 option gate and T10 — deferred pending product decision and measurement. |

## 7. Measurement and remaining decisions

Measure cold/warm query latency, depth, hub degree, bytes read, memory/storage, evidence age, invalidated consumers, replay work, actual or estimated tokens, human review effort and useful results per total cost. Label synthetic 10×/100× workloads. Compare against the existing system; do not promise sub-50-ms queries, overnight closure rates or savings without measurements.

The master retains version 2's decision ledger. Storage/application consolidation, disclosure policy and experimental scope remain explicit choices. The Chalmers/containerless programme remains scoped research rather than a universal ontology. Timeout does not prove impossibility, retrodiction does not prove uniqueness, and a finite host model does not establish physical or conscious experience.

This synchronization updates six planning documents only. It preserves version 2, its frozen inputs, all atlas originals and the HTML exhibit. Runtime fixes, fresh theorem checks and T1–T10 executions remain future work.
