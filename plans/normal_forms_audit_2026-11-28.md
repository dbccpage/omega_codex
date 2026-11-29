# Normal-forms audit, 2026-11-28

Review artifact only. This file does not change a contract, a checker, an index, or a proof obligation.

Reviewed revision: `13ddfcd35f68b350af528a77ce3a2f2431b28e2c`
Commit time: `2026-11-28 02:08:19 -0500`
Subject: Phase 1 Slice 2: inspect Rust mathematical ownership (#609)
Retrieval date: 2026-11-28

No repository file was modified by the audit. No `cargo test`, `lake`, or Python suite was run. Counterexamples below are derived from the pinned source and were not executed.

## A. Executive verdict

The active catalog does not establish 112 normal forms. At `13ddfcd35f68b350af528a77ce3a2f2431b28e2c` it establishes a declared-cover relational kernel, a handful of exact canonicalizers and witness checkers, and a large protocol layer whose status words are stronger than their evidence. Six running checks accept inputs their own contracts exclude.

Of the 25 active index entries, the defensible core is Boyce–Codd on a declared functional-dependency cover, the 2NF and 3NF screens on that same cover, 4NF for a supplied multivalued-dependency list once BCNF holds, ETNF and RFNF for a supplied join-dependency list once BCNF holds, and DKNF as an explicit non-decision. De Bruijn least rotation, the fixed-basis sign gauge, and the meron involution checker are the strongest non-relational procedures. The discrete Hodge statement in `nf.cochain.dhnf` is a real theorem and is still only a draft.

The weakest active claims are `nf.classical.6nf`, `nf.classical.sknf`, `nf.ddc.hodge_canonical`, `nf.operational.schema-totality`, and the S(n) fixture evaluators behind `nf.derivation.rpnf`, `nf.derivation.scnf`, `nf.derivation.pdnf`, and `nf.epistemic.state`. Each accepts a detached or incomplete witness and reports the success terminal named in the contract.

These are registration or migration problems, not false theorems: `nf.cohomology.acnf` listed in both `draft` and `deprecated`; `nf.classical.eknf` active in the index while its contract says `draft`; README path `code/rust/src/checks/normal_forms` against the crate `code/rust/checks/normal_forms`; `verification_status: absent` on classical checkers that exist; `theory_status: admitted`, which is outside the schema enum; two identical blobs for `nf.physics.bqnf_fsign`; stale citations in the rational-quotient and sign-switching contracts; the fermion module header that advertises an L1 quotient-distance solver. The retirement ledger still marks the classical proof obligations open. Rust–Python parity was not promoted to a proof.

What Omega Codex currently has is an executable declared-cover relational toolkit, plus exact procedures for a least cyclic shift, a rational cochain quotient on a fixed matrix, an F2 vertex gauge on a fixed ordered graph, and a supplied meron involution. It does not have a machine-checked normal-form hierarchy, a computed Hodge decomposition, or a physics normal form.

## B. Per-form ledger

One row per distinct contract ID. `nf.physics.bqnf_fsign` is one ID stored twice as the same blob `ceda8bf56b8e2246272acc5922c85435e8992f53`. Evidence and runtime are separate. “Digest” means the contract text extracted from the pinned YAML. “Inspected” means the function body was read. Nothing in the runtime column is a test that was run.

### Relational kernel

| ID | Actual kind | Evidence status | Runtime status | Distinct use | Disposition | Reason and source |
|---|---|---|---|---|---|---|
| `nf.classical.bcnf` | Relational schema NF | Established statement on a declared FD cover. Obligation `bcnf.functional_dependency_superkey_condition` is `theorem_shaped`. Claim ledger OWE for 3NF’s neighbor stays `OPEN_PROOF_OBLIGATION`. Lean `bcnf_implies_3nf` is an encoding implication, and the ledger says the declaration does not discharge the schema theorem | Inspected `check_bcnf`. Sound for the declared cover: a violating implied FD would require a violating declared FD | Membership test used by ETNF, RFNF, DKNF, and the BCNF tree | **KEEP** | Every nontrivial declared FD has a superkey determinant. `domain/relational.rs` `check_bcnf`. `verification_status: absent` understates the checker and does not make the proof closed |
| `nf.classical.2nf` | Relational schema NF | Standard partial-dependency statement. Ledger obligation open | Inspected `check_2nf`. Closure of proper key subsets against non-primes. Inherits the weak 1NF name screen | Blocks partial key dependencies on a declared cover | **KEEP** | The procedure matches the contract’s partial-dependency clause |
| `nf.classical.3nf` | Relational schema NF | Zaniolo superkey-or-prime condition, stated as equivalent to Codd’s transitive condition. That equivalence is the open obligation | Inspected `check_3nf`. Scans declared FDs after `check_2nf`. Completeness on a non-canonical cover was not re-proved and no counterexample was finished | Declared-cover 3NF screen; Bernstein synthesis sits beside it | **KEEP** | Keep the screen on a declared cover. Do not cite it as a discharged proof of Zaniolo’s theorem |
| `nf.classical.4nf` | Relational schema NF | Fagin: every nontrivial MVD has a superkey determinant. Dependency-preservation line in the golden definitions was not checked against Fagin 1977 | Inspected `check_4nf`. Requires BCNF, then screens the supplied MVD list. An empty list means “no MVD beyond the FDs” | MVD screen on top of BCNF | **KEEP** | Sound for a supplied MVD cover. FD-implied MVDs are already superkey MVDs when BCNF holds |
| `nf.classical.etnf` | Relational schema NF | Darwen–Date–Fagin essential-tuple characterization. The invariant says “explicitly declared”; the obligation says “implied” | Inspected `check_etnf`. BCNF, then each supplied nontrivial JD must have a superkey component | Strictly between the 4NF screen and 5NF | **KEEP** | On a BCNF schema, FD-implied Heath splits already have a superkey component. The checker is that screen, not a chase of every implied JD |
| `nf.classical.rfnf` | Relational schema NF | Heading is covered by the superkey components of each JD (Darwen, Date, Fagin 2012, Thm 1.19) | Inspected `check_rfnf`. Refuses a missing JD theory. Empty list plus BCNF returns true | Different quantifier from SKNF: union of superkey components, not every component | **KEEP** | Same cover reading as ETNF. The refusal of `None` is the right screen |
| `nf.classical.dknf` | Relational schema NF, no decision procedure | Fagin’s domain-key theorem. Contract says unrestricted membership is undecidable and sets `qualifies_as_true_normal_form: false` because pillar IV fails | Inspected `check_dknf`. Keyword scan, then BCNF, then always `false` with `DKNF_SCREEN_NOT_DECISION` | Stops a BCNF pass from being reported as DKNF | **KEEP** | The checker is an honest non-decision. That is the result |
| `nf.classical.0nf` | Boundary admission | Parse of a finite body. Contract already excludes it from the true-NF profile | No separate checker read | Names the pre-relational carrier so it is not sold as 1NF | **KEEP** | Useful only as that boundary |
| `nf.classical.nf2` | Nested-relation theorem | Roth–Korth–Silberschatz: nest and unnest invert on partitioned normal form, and not outside it. Draft, `true` flag false. NF2 is not 2NF | `pnf_nest` / `pnf_unnest` exist at `relational_advanced.rs` 190 and 219. Bodies not read | Prevents the flat chain from absorbing nested relations | **KEEP** | Keep the draft theorem. The functions are not yet evidence for it |
| `nf.classical.1nf` | Relational schema NF | Contract and OWE-7000: set of tuples, declared scalar domains, candidate key. Ledger status `OPEN_PROOF_OBLIGATION` | Inspected `check_1nf`. Rejects an empty heading, blank names, and brackets. Domains are checked only when a map is supplied. Atomicity is 18 exact tokens. No key is required | Weak name-and-domain screen under 2NF and BCNF | **REPAIR** | The active checker decides a thinner predicate than the active contract |
| `nf.classical.5nf` | Relational schema NF | Fagin project-join: every nontrivial JD implied by the constraints is implied by the keys. Chase is the decision. `BudgetUnknown` is incomplete search in the golden standard | Inspected `chase_join_dependency` and `check_5nf`. Chase returns `is_implied: None` on budget exhaustion and its comment forbids reading that as non-implication. `check_5nf` treats `implied != Some(true)` as a 5NF violation | The only chase in the kernel | **REPAIR** | The theorem stands. The membership function reports a violation for an unfinished chase |
| `nf.classical.6nf` | Relational schema NF | Date: every JD that holds is trivial. Decision text: every JD implied by the declared cover | Inspected `check_6nf`. Refuses `None` and `[]`. Any nonempty list of trivial JDs, plus some candidate key, returns true. FDs are not chased | Would be the top of the project-join chain | **REPAIR** | False accept. Heading `ABC`, FDs `A→B`, `A→C`, supplied JD `*[ABC, ABC]`. Key `{A}` exists, the supplied JD is trivial, `check_6nf` returns true. Heath yields nontrivial `*[AB, AC]` |
| `nf.classical.sknf` | Relational schema NF | Every component of every irreducible JD in the consequence closure is a superkey. Strictly weaker than 5NF | Inspected `check_sknf`. No BCNF test, no closure, no irreducibility test. Empty list returns true | Separates “every component is a superkey” from 5NF | **REPAIR** | False accept. Heading `ABC`, only FD `B→C`. Not BCNF. `check_sknf` on `[]` returns true |
| `nf.classical.eknf` | Relational schema NF | Zaniolo: for every elementary FD `X→A`, `X` is a superkey or `A` is an elementary-key attribute. `true` flag set. Contract status `draft`. Index lists it under `active` | Inspected `check_eknf`. Elementary-key test uses closure. Violation scan walks every declared FD. A concrete false accept or false reject was not found; closure completeness stays open | The 3NF/BCNF intermediate with a narrower prime notion | **REPAIR** | Repair the index. Keep the statement. Do not call the scan a proof of Zaniolo 1982 |

### Exact canonicalizers and witness checkers

| ID | Actual kind | Evidence status | Runtime status | Distinct use | Disposition | Reason and source |
|---|---|---|---|---|---|---|
| `nf.representation.dbcnf` | Canonical representative | Least rotation of a finite word under cyclic shift. Contract correctly refuses to call a periodic power a Lyndon word | Inspected `canonicalize_dbcnf` / `is_dbcnf`. Lexicographic minimum over rotations. Empty word stays empty | Unique representative of a necklace for a fixed alphabet order | **KEEP** | Sound, idempotent, and canonical on that ordered carrier |
| `nf.change.rational_quotient` | Canonical representative | Quotient by `im(d0)` on a fixed ordered rational matrix. Contract forbids relabeling and says the L1 norm is not the quotient distance. Formal statement field is empty in the quadrilateral extractor | Prior pass read `normalize_cochain`. A later pass confirmed the symbol and the module header “exact L1 quotient distance solver”. Cited Python paths are absent at this SHA. Tests were not run | Unique pivot representative for a fixed `d0` | **REPAIR** | The normalizer is the result. Repair the header, the citations, and the empty statement field |
| `nf.change.sign_switching` | Canonical representative | F2 vertex gauge on a fixed ordered undirected graph, loops gauge-invariant. Same non-claims as the quotient | Prior pass read `normalize_sign_cochain`. A later pass confirmed the symbol. Same stale citations | Forest gauge with least-index root 0 | **REPAIR** | Laws hold for that ordered graph. Citations do not |
| `nf.fsp.bssnf` | Invariant or obstruction certificate | Real symmetric matrix, diagonal ±1 gauge, odd positive-sign cycle is the obstruction. Fixed basis. `proposed` / `absent` | Inspected `verify_bssnf`. Refuses non-square, float, and asymmetric input. BFS 2-coloring, root 0, cycle via the search parent | Gauge-or-obstruction for weighted signs. Do not merge with F2 edge parity | **KEEP** | Prose and function agree. Set `verification_status` to match the function |
| `nf.fsp.micnf` | Validator of a supplied witness | Five involution laws, nonempty positive survivor, `Z` equals the survivor sum. Does not claim every signed sum has such a map | Inspected `verify_micnf` through the return of `MeronExactCancellation`. Floats and bad signs are refused. The map is an argument | The cancellation witness the fermion contracts refer to | **KEEP** | A witness checker with the right refusal terminals |
| `nf.runtime.zfnf` | Certificate schema | Reduced rationals, weak duality, zero gap. Contract separates scalar canonicity from optimality | Inspected `verify_zfnf`. Floats refused when present. `primal_feasible` and `dual_feasible` default to `true`. No solution vectors and equal objectives yield `CertifiedOptimalZeroGap` | Exact gap certificate when the vectors are actually checked | **REPAIR** | Default-true feasibility is a detached witness |
| `nf.cochain.dhnf` | Decomposition theorem | Unique orthogonal split `c = d0 p + h + d1* q` for declared compatible rational inner products. Harmonic part is a successful component | `verification_status: absent`, which matches the contract. `verify_dhnf` does not implement this theorem | The Hodge statement the active HCNF row is using | **KEEP** | Keep the draft theorem. Do not point it at `verify_dhnf` |
| `nf.coda.tsnf` | Invariant certificate plus an integer algorithm | Ordered simplices, Stokes, Smith factors of the boundary matrices. Obligation `tsnf.boundary_nilpotence_identity` is marked `machine_checked`. Euler–Poincaré is `open_proof_obligation` | Inspected `verify_tsnf` and `compute_smith_normal_form`. Ordering and `d1·d2`, `d2·d3` are recomputed up to dimension 3. `repair_divisibility` was not re-proved. The function returns sorted positive invariant factors | Finite complex screen. Distinct from Smith normal form as a matrix theorem, and from the ordering check alone | **REPAIR** | The product check is a finite recomputation. “Machine-checked” asks for a proof. Smith correctness stays open |
| `nf.representation.tbnf` | Rewrite normal form | 38-symbol alphabet and a unique prefix decoding, with a decoding bijection | Inspected `check_tbnf`: alphabet membership and `parse_packet` success. Unique prefix and the inverse were not proved from this function | Wire predicate shared, not identical, with the MSS-N alphabet | **REPAIR** | Keep the alphabet-and-parse check. Narrow the bijection sentence to what `parse_packet` decides |
| `nf.physics.l1_constraint_closure` | Certificate schema | Zero duality gap and exact constraint closure are different. `im(D) ∩ C⁰ = {0}` is a separate term | `verification_status: absent`. No checker found. Decision line is the declaration boilerplate | The distinction the fermion L1 header needs | **KEEP** | Keep as a draft specification. It is not an executed solver |

### Active claims that do not match their checkers

| ID | Actual kind | Evidence status | Runtime status | Distinct use | Disposition | Reason and source |
|---|---|---|---|---|---|---|
| `nf.ddc.hodge_canonical` | Supplied-split validator, catalogued as a decomposition | Statement is the orthogonal split. Decision text says membership in `im(d0)` is BFS integration and `d1 x = 0`, which is the closed condition | Inspected `verify_dhnf`. Coordinate sum and coordinate dot product of four caller maps. No `d0`, no `d1`, no declared inner product. Whole cochain stored in `d0_p` returns `HodgeDecomposedExact`. Nonzero coexact part with zero harmonic part uses that same terminal name (`tower_forms.rs` 256) | None until it either computes the split or is renamed as a witness check | **REPAIR** | Active, `established`, `executable`. The function checks a supplied partition |
| `nf.recursion.asrf` | Evaluator guard | Declared hash inequality plus role separation plus acyclicity. Computes no cohomology | Inspected `verify_asrf`. Compares trimmed strings. Does not hash. Path from target to caller is prefixed with the caller, so one edge `target → caller` is reported as `[caller, target, caller]`. A caller self-loop that misses the target is also refused. Roles are not read | The guard ACNF points at | **REPAIR** | The refusal witness is not a cycle. The role clause is unenforced |
| `nf.cohomology.acnf` | Historical alias | Deprecated alias of `nf.recursion.asrf`. Contract disclaims cohomology | No separate function | A name that still occupies `draft` and `deprecated` | **ARCHIVE** | Keep the file as the alias record. Remove it from `draft` |
| `nf.operational.schema-totality` | Operational SQL screen | Contract: for each table, declared minimal SQL keys, project `K ∪ {a}`, chase losslessness and dependency preservation. Open obligation `sql_totality.semantic_nf4_nf5_nf6`. Identity statuses are null. Index lists it `active` | Inspected the module header and `total_columns` / `row_fence`. The port installs NULL, binary, and CDC fences. The file says SQLite execution is out of scope | Null-totality fence for a pinned schema. Not 4NF/5NF/6NF | **REPAIR** | The active sentence and the running function are different checks |
| `nf.physics.rpcnf` | Instance screen | Schema claim: no bare coordinates, key `{φ0,φ1,φ2,φ3}`, Heath on observer sheets. Non-claims exclude Einstein equations and quantum gravity | Inspected `evaluate_rpcnf`. Hard-coded key names and a bare-coordinate denylist. FD and Heath are tested on the supplied rows, then the key must equal exactly those four names | A guarded example of Heath on one relation instance | **REPAIR** | One body’s join is not the schema theorem the decision line states |
| `nf.experimental.qm_classical` | Evidence schema | Closed sum type, canonical rationals, serialization idempotent on admitted inputs. Solver exhaustion is a refusal. Strong non-claims. It is the experimental row in the active index | Only catalog and domain-index references were found (`domain_contracts.rs`, `nf_domain_index.rs`). The carrier validator was not located | Would be a replayable experiment record if the validator exists | **UNRESOLVED** | Do not keep it active, and do not discard the statement, until the validator is identified |
| `nf.change.bqnf_fermion_sign` | Certificate schema | Active. Extracted formal statement is empty. Invariant combines the rational quotient class, a separate L1 distance, and an equal-weight pairing | Not traced to one function | Overlaps the quotient and MIC-NF. Not the same carrier as either | **RECLASSIFY** | Call it a paired certificate. Do not merge until the empty statement field is filled from the YAML body |
| `nf.derivation.pdnf` | Witness schema | Irreflexive witnessed difference on a carrier of size at least 2 | Inspected `evaluate_sn_pdnf`. `scope_declared` defaults to true. Witness counts come from the supplied map | Bound by `lookup_form` | **REPAIR** | A missing scope flag is treated as declared |
| `nf.derivation.rpnf` | Witness schema | Regime equals the fold of a declared history | Inspected `evaluate_sn_rpnf`. `history_declared`, `genesis_quiescent`, and `certified_fold` default to true. Missing `recomputed_regime` is copied from `target_regime` | Bound by `lookup_form` | **REPAIR** | A thin fixture with a history and a target accepts |
| `nf.derivation.scnf` | Witness schema | Unique minimizer under a declared measure | Inspected `evaluate_sn_scnf`. `measure_declared` defaults to true | Bound by `lookup_form` | **REPAIR** | A truthy `measure_name` is enough |
| `nf.epistemic.state` | Witness schema | Value, authority, cause, freshness, confidence. Contract says draft until packet checks exist. Index status is draft, and the evaluator is live | Inspected `evaluate_sn_state`. Missing confidence skips the threshold. Threshold default `0.8` is a float comparison | Bound by `lookup_form` | **REPAIR** | Default acceptance plus a float confidence test |
| `nf.epistemic.pvnf` | Witness schema | Provenance traced to source facts | Inspected `evaluate_sn_pvnf`. Missing `model_version` refuses. The other fields are caller-supplied | Bound by `lookup_form` | **REPAIR** | Require the lineage fields to be recomputed or mark every field as a declaration |

### Protocols worth keeping under an honest kind

| ID | Actual kind | Evidence status | Runtime status | Distinct use | Disposition | Reason and source |
|---|---|---|---|---|---|---|
| `nf.change.bqnf` | Operational protocol | Exact defect `ω = d0 α` may be patched. Closed non-exact defects may not. Reconstruction is recomputation on an admitted additive SPJA fragment, explicitly not Heath or Fagin | `evaluate_bqnf` exists in `composition/examples.rs`. Body not read. Obligations `theorem_shaped` | The change-stream rule. Distinct from fermion BQNF, Regge BQNF, and MSS-N BQNF | **KEEP** | The draft already says what it is. Leaving it in the mathematical NF list is the defect |
| `nf.coda.gbqnf` | Operational protocol | Same exact-coboundary repair licence. Formal statement empty. Obligations `upstream_theorem` | Not traced | Same core as `nf.change.bqnf` | **MERGE** | Destination `nf.change.bqnf`. Keep any GBQNF-only clause visible; the statement field is empty, so that comparison is not finished |
| `nf.mssn.bqnf` | Operational protocol | MSS-N cycle repair. Syntactic `qed<exact>` stays `UNVERIFIED` until an exact replay | Checker body not read | The unverified-receipt firewall | **RECLASSIFY** | Do not merge into change-BQNF. The firewall is the part that would be lost |
| `nf.mssn.mssnf` | Operational protocol | Stage alphabet `A_N`, retraction `r∘ℓ = id`, budgets 65536 / 4096 / 32 | Checker body not read | The MSS-N grammar, not the TBNF bijection | **RECLASSIFY** | Shared retraction slogan with SERNF and PFNF. The grammar stays |
| `nf.derivation.sernf` | Operational protocol | Split retraction on a declared base | No body read | The retraction equation | **RECLASSIFY** | One retraction schema can serve SERNF, PFNF, and MSSNF. The carriers stay named |
| `nf.pfp.pfnf` | Certificate schema | Proposal packet with `r(u(b)) = b` | No checker found | Upstream of the retraction slogan | **RECLASSIFY** | Certificate schema, obligation `upstream_theorem` |
| `nf.ddc.loss_ledger` | Evidence schema | Tail is stored. Concatenation of projection and tail recovers `x`. Loss of the tail is not reversible. `AuthorityEffect: None` | `build_sealed_loss_ledger` and `verify_loss_ledger_integrity` exist. They were not re-read in the last pass. Domain-contract tests record JSON acceptance | The loss rule in `loss_ledgers.md` | **RECLASSIFY** | Keep the protocol. “Executable established normal form” overclaims the integrity check |
| `nf.ddc.context_boundary` | Evidence schema | Disjoint edge partition and monotonic defect mass | No function found. JSON fixture expectation only | Sheaf-boundary checklist | **RECLASSIFY** | Declaration schema |
| `nf.ddc.dual_witness` | Evidence schema | Exact rational dual circulation; secondary metric only on primary ties | No function found | Dual certificate schema. Related to ZFNF and L1 closure, different carrier | **RECLASSIFY** | Do not merge with ZFNF |
| `nf.ddc.lift_ledger` | Evidence schema | Chained finite ledger, step adjacency | No `FiniteLambdaLedger` symbol in the crate | Step-adjacency schema | **RECLASSIFY** | |
| `nf.ddc.refusal_receipt` | Evidence schema | Seven refusal reasons, step is the identity on state | A composition test name mentions refusal receipts. The predicate was not found as a decision procedure | Refusal vocabulary | **RECLASSIFY** | |
| `nf.ddc.terminal_partition` | Evidence schema | Nine-way stop predicate, four-axis firewall, authority none | No `CanContinue` symbol found | Authority firewall | **RECLASSIFY** | |
| `nf.ddc.trace_merkle` | Evidence schema | SHA-256 over RFC 8785 receipts. Replay recovers state only when the receipts contain the transitions and the interpreter is fixed | No tape checker found beyond the JSON expectation | Hash chain | **RECLASSIFY** | Forward replay is not source recovery |
| `nf.coda.mur_transport` | Evidence schema | Declaring `χ_F` is not verifying it. A loss ledger does not prove semantic preservation | Transport hop code refuses a missing CODA-MUR ledger. The compatibility law is not recomputed here | Descent witness | **RECLASSIFY** | Agrees with `loss_ledgers.md` |
| `nf.coda.eqnf` | Evidence schema | Claim hygiene, `AuthorityEffect: None`. Formal statement empty | Not traced | A reminder that a green suite is not a proof | **RECLASSIFY** | The non-claim is already how this audit treats m13 |
| `nf.compilation.cpnf` | Evidence schema | Replay of a declared compile chain plus a loss ledger. `authorized_by` left null | Not traced | Compile ledger | **RECLASSIFY** | Not a relational NF |
| `nf.ontology.ainf` | Certificate schema | Triangle identities. Explicitly not an adjoint equivalence | No checker found | Adjunction witness | **RECLASSIFY** | |
| `nf.logic.qanf` | Bounded decision procedure | Prenex sentence inside a declared alternation bound and step budget. Budget halt is not a decision of unbounded arithmetic | Checker not read | Budgeted evaluation schema | **RECLASSIFY** | |
| `nf.query.spja` | Operational protocol | Bag lanes, AVG uses non-null count, repair delegated to BQNF. `executable` claimed | Function not located | Incremental-view statistics | **UNRESOLVED** | The statement is a protocol. The executable claim was not tied to a function |
| `nf.security.efnf` | Evidence schema | Commutation square is not an authorization oracle. Permission soundness is an open obligation. `executable` claimed | Checker not located | Policy schema | **RECLASSIFY** | Keep the non-claim. Drop the executable status until a function is named |
| `nf.runtime.mtnf` | Unclear | Invariant names Foata / Mazurkiewicz commutation. Formal statement and decision fields are empty | No canonizer found | Would be a trace normal form if the statement existed | **UNRESOLVED** | Empty statement. Do not merge with trace Merkle |
| `nf.bridge.wir_relvar` | Unclear | Invariant: WIR relations to typed relvars. Formal statement empty. Obligation `theorem_shaped` | No code read | Possible import bridge | **UNRESOLVED** | |
| `nf.physics.dfnf` | Research proposal | Equivariant dressing and idempotent retraction. Existence is not claimed globally. `executable` claimed | “Equivariance and idempotence on test inputs” was not read | Dressing-field specification | **UNRESOLVED** | |
| `nf.ai.ascnf` | Research proposal | Narrative cochain exactness under a declared adapter. Obligation `theorem_shaped`. `verification: absent` | No checker | Sheaf-gluing metaphor for agent text | **RECLASSIFY** | Specification. Exactness is not computed |
| `nf.wdp.wdnf` | Witness schema | Same irreflexive witnessed-difference predicate as PDNF, carrier size at least 2 | PDNF evaluator is the bound check. WDNF itself is not in `lookup_form` | Duplicate witness schema | **MERGE** | Shared core with `nf.derivation.pdnf`. Keep APNF’s cotransitivity out of the merge |

### Derivation and epistemic checklists

These derivation and epistemic rows are specifications or pasted checklists. Removing them from the mathematical catalog removes no checked theorem. `nf.derivation.apnf` must stay visible beside PDNF because it adds symmetry and cotransitivity.

| ID | Actual kind | Evidence | Runtime | Disposition | Reason |
|---|---|---|---|---|---|
| `nf.derivation.aonf` | Research protocol | Two-arm menu at an obstruction. Obligations upstream | Not traced | **RECLASSIFY** | Selection rule, not a normalizer |
| `nf.derivation.apnf` | Research protocol | Apartness: irreflexive, symmetric, cotransitive | Not traced | **RECLASSIFY** | Stronger than PDNF. Do not merge |
| `nf.derivation.ignf` | Open specification | Lex-least representative under the full symmetric group. Polynomial time is disclaimed | No canonizer found | **RECLASSIFY** | A uniqueness claim without an algorithm |
| `nf.derivation.irnf` | Open specification | Coprime integer rays, exact cross-multiplication | No code read | **RECLASSIFY** | |
| `nf.derivation.lsnf` | Open specification | Parent attachments and signed boundaries | No code read | **RECLASSIFY** | |
| `nf.derivation.obnf` | Research protocol | A collision is an obstruction only relative to a declared law | Not traced | **RECLASSIFY** | |
| `nf.epistemic.authority` | Evidence checklist | Pasted anomaly/invariant statement. Declaration boilerplate | Absent | **RECLASSIFY** | |
| `nf.epistemic.cnf` | Evidence checklist | Same pattern | Absent | **RECLASSIFY** | |
| `nf.epistemic.efnf` | Evidence checklist | `established` / `absent`. Distinct file from `nf.security.efnf` | Not traced | **RECLASSIFY** | Status `established` is unsupported |
| `nf.epistemic.enf` | Evidence checklist | Same template | Absent | **RECLASSIFY** | |
| `nf.epistemic.freshness` | Evidence checklist | Same template | `evaluate_freshness` exists and was not read | **RECLASSIFY** | A freshness helper is not this contract until the body is matched |
| `nf.epistemic.location` | Evidence checklist | Same template | Absent | **RECLASSIFY** | |
| `nf.epistemic.nar_nf` | Evidence checklist | `established` / `executable` in the status triad. Statement follows the template | Not traced | **RECLASSIFY** | |
| `nf.epistemic.observer` | Evidence checklist | Same template | Absent | **RECLASSIFY** | |
| `nf.epistemic.odnf` | Evidence checklist | Same template | Absent | **RECLASSIFY** | |
| `nf.epistemic.onf` | Evidence checklist | Same template | Absent | **RECLASSIFY** | |
| `nf.epistemic.replica` | Evidence checklist | Same template | Absent | **RECLASSIFY** | |
| `nf.epistemic.snnf` | Evidence checklist | Same template | Absent | **RECLASSIFY** | |
| `nf.evidence.cdc` | Evidence checklist | Same template | CDC fences live in schema-totality, not as this theorem | **RECLASSIFY** | |
| `nf.evidence.certificate` | Evidence checklist | Same template | Absent | **RECLASSIFY** | |
| `nf.evidence.ddanf` | Evidence schema | 13-tuple event record. A final hash is not step replay | Absent | **RECLASSIFY** | More specific than the template, still a schema |
| `nf.evidence.loss_ledger` | Evidence schema | Sibling of the DDC loss ledger | Integrity helper exists | **MERGE** | Destination `nf.ddc.loss_ledger`. Preserve the evidence-family wording if it differs |
| `nf.evidence.provenance` | Evidence checklist | Semiring annotation sentence pasted as statement and invariant | Absent | **RECLASSIFY** | |
| `nf.motion.flow_control` | Evidence checklist | Template | Absent | **RECLASSIFY** | |
| `nf.motion.horizon_emission` | Evidence checklist | Template | Absent | **RECLASSIFY** | |
| `nf.motion.locality_lrb` | Evidence checklist | Finite cone or a residual ledger. Lieb–Robinson for a general Hamiltonian is disclaimed. Obligation `deferred` | Absent | **RECLASSIFY** | The non-claim is the careful part |
| `nf.relativistic.lightcone` | Evidence checklist | Interval order versus consensus serialization. Overlap abstains | Absent | **RECLASSIFY** | |
| `nf.relativistic.time_sync` | Evidence checklist | Bounded clock intervals. Overlap is not simultaneity | Absent | **RECLASSIFY** | |
| `nf.representation.gnf` | Evidence checklist | Gauge change or a loss-ledger entry. The ledger does not restore the erased field | Absent | **RECLASSIFY** | |
| `nf.experimental.7nf` | Research checklist | Observer-minimal assertions. Marked experimental and not 6NF | Absent | **ARCHIVE** | No theorem and no checker |
| `nf.experimental.bell_contextuality` | Research checklist | Same invariant sentence as the observer-ontology row. Quarantined from BCNF | Absent | **ARCHIVE** | |
| `nf.experimental.gauge` | Research checklist | “Protected skeleton must be declared” | Absent | **ARCHIVE** | |
| `nf.experimental.quantum_observer_ontology` | Research checklist | Same invariant as Bell contextuality | Absent | **ARCHIVE** | One quarantine note can cover both |

### Physics drafts with no checker

`theory_status: admitted` is not in the contract enum. The decision line on these rows is the declaration checklist. Several non-claims are accurate (trivial Ginsparg–Wilson solution `R = I`, absolute residual is not kernel membership, Euler characteristic is not a topology certificate, a scaling regression is not an asymptotic theorem). Those non-claims belong in a literature notebook. They are not normal forms. No checker was found. Disposition for each: **ARCHIVE**. Keep the files.

`nf.physics.bianchi_regge`, `nf.physics.bqnf_regge`, `nf.physics.cdt_fermion_sign`, `nf.physics.cdt_kd_doubling`, `nf.physics.cdt_matter_coupling`, `nf.physics.cdt_overlap_fermions`, `nf.physics.cdt_spectral_dimension`, `nf.physics.cdt_susy_witten`, `nf.physics.cdt_topological_charge`, `nf.physics.cdt_wick_mc`, `nf.physics.cdt_zolotarev_overlap`, `nf.physics.lorentzian_cdt`, `nf.physics.pachner_lp_scaling`, `nf.physics.pwnf`, `nf.physics.rcnf`, `nf.physics.schlafli_nf`, `nf.physics.wdwnf`.

`cdt_zolotarev_overlap`, `lorentzian_cdt`, `pwnf`, `rcnf`, `schlafli_nf`, and `wdwnf` are marked `established` with `verification_status: absent`. That status is unsupported. Archiving them removes no executable check.

`nf.physics.bqnf_fsign` is the duplicate-path ID: experimental draft, sign-free determinant or a 4-axiom involution. `verify_bqnf_fsign` exists in `cochain/bqnf_fsign.rs` and was not read. **RECLASSIFY** as the involution witness, and **MERGE** the two paths. Suspected overlap with MIC-NF stays unresolved until that function is read.

## C. Findings that justify removal or narrowing

1. **6NF false accept.** `check_6nf` (`relational.rs` 870–884) returns true when a key exists and every supplied JD is trivial. The contract requires every JD implied by the declared cover. Counterexample: `ABC` with `A→B`, `A→C`, supplied `*[ABC, ABC]`. Heath’s `*[AB, AC]` is nontrivial, so the schema is not in 6NF. Surviving result: the Date statement, and a checker that correctly refuses a missing list. Repair: generate the FD-implied JDs, or refuse unless a separate complete-cover witness is itself checked.

2. **SKNF false accept.** `check_sknf` (803–818) never calls `check_bcnf` and treats an empty list as success. Counterexample: `ABC` with only `B→C`. Not BCNF, and the empty call returns true. The contract quantifies over the consequence closure. Surviving result: the component test on a JD that was actually supplied. Repair: require BCNF and a JD theory that the checker closes, and test irreducibility.

3. **5NF turns an unfinished chase into a violation.** `chase_join_dependency` (752–753) returns `None` / `BudgetUnknown` when the budget runs out while the tableau is still changing. `check_5nf` (790–796) reports “not logically implied”. The chase comment says budget exhaustion is never a false non-implication. The golden standard says the same. Surviving result: `Some(true)` and `Some(false)` from a finished chase. Repair: propagate `BudgetUnknown`.

4. **HCNF’s executable check is a supplied partition.** `verify_dhnf` (218–256) dot-products four maps in the coordinate basis. It can return `HodgeDecomposedExact` for a cochain that was merely written into the `d0_p` slot, and it uses that terminal when the coexact part is nonzero and the harmonic part is zero. The draft `nf.cochain.dhnf` states the actual theorem and does not claim this function. Repair: rename the function’s terminal, or compute `d0`, `d1*`, and the declared inner products.

5. **ASRF fabricates a cycle.** `verify_asrf` (147–155) prepends the caller to a path from the target to the caller. One edge `target → caller` becomes the reported cycle. A caller self-loop that excludes the target is also a refusal. Hashes are not recomputed, and the role split in the ASRF contract is not read. Surviving result: refuse equal trimmed strings. Repair: require a path in both directions before calling it a cycle, and check the role fields or delete that sentence.

6. **Default-true certificates.** `verify_zfnf` defaults both feasibility flags to true (172–173). `evaluate_sn_rpnf`, `evaluate_sn_scnf`, and `evaluate_sn_pdnf` default the certification flags to true (`sn_forms.rs` 46–47, 132, 145, 166, 181). A fixture that omits the witness still reaches the success terminal. Repair: default those flags to false.

7. **Schema-totality is not the chase it states.** The active contract describes key projections and a chase. `schema_totality.rs` builds NULL, binary, and CDC predicates and says SQLite is out of scope. Surviving result: the fence generator. Repair: change the active sentence to the fence, or implement the chase and stop calling the fence a normal form.

8. **1NF checker is thinner than OWE-7000.** `check_1nf` does not require a domain map or a candidate key. The ledger still has `1nf.set_semantics_and_domain_admissibility` open. Surviving result: the name-and-bracket screen. Repair: require domains and a key, or narrow the contract to the screen.

9. **Status words.** Eight DDC contracts are `established` / `active` / `executable` without a found decision procedure, except the supplied Hodge split and the loss-ledger integrity helper. Six physics drafts are `established` with `verification_status: absent`. `admitted` is not a schema value. EKNF is active in `index.yaml` line 16 and `draft` in its contract. ACNF is on lines 40 and 118. Repair the index. Do not treat `executable` as a theorem.

10. **Lean and m13.** The claim ledger at this SHA leaves the classical obligations `OPEN_PROOF_OBLIGATION` and says the YAML declaration does not discharge them. m13’s Rust port is behavioral parity with pinned Python. Parity is not a proof. `bcnf_implies_3nf` on a caller-supplied `is_superkey` does not state the schema theorem.

EKNF is deliberately not on this list as a refutation. The contract’s elementary-FD quantifier and the code’s scan of every declared FD agree on every counterexample that was finished. Closure completeness remains an obligation.

## D. Consolidation map

Shared cores, and what must stay visible:

- **Declared-cover relational chain.** Destination: one module whose public theorems are closure, keys, BCNF, 2NF, 3NF, 4NF-on-an-MVD-cover, chase, ETNF, RFNF, and the DKNF non-decision. 6NF and SKNF stay in that module only after finding 1 and finding 2. Consumers: the checkers call each other; the claim ledger cites the contracts; Lean cites the BCNF encoding.
- **Retraction `r∘u = id`.** SERNF, PFNF, MSSNF. One lemma. MSSNF keeps the stage grammar and the budgets. SERNF keeps the S(n) carrier.
- **Exact coboundary repair.** `nf.change.bqnf` absorbs GBQNF. MSS-N BQNF stays, because `qed<exact>` is defined to be unverified. Fermion BQNF and Regge BQNF stay named and are not this protocol.
- **Witnessed irreflexive difference.** PDNF absorbs WDNF. APNF stays because of cotransitivity.
- **Loss ledger.** DDC loss ledger absorbs `nf.evidence.loss_ledger` and is the target of CODA-MUR and GNF. The reconstruction target is the pair `(projection, tail)`.
- **Sign witnesses, not one form.** Rational quotient (additive coboundaries), F2 sign switching (edge parities), BSS-NF (weighted symmetric matrix), MIC-NF (supplied involution). Shared idea: a gauge or an involution on a fixed carrier. Different carriers, different erased data.
- **Smith versus TSNF.** `compute_smith_normal_form` returns invariant factors. `verify_tsnf` also checks orientation and Stokes. The contract name TSNF is the complex. Do not treat the two as aliases.
- **Identical file.** `normal_forms/nf.physics.bqnf_fsign.yaml` and `normal_forms/bqnf/bqnf_fsign_contract.yaml` are the same blob. One path should be a pointer.
- **ACNF.** Alias record only. ASRF is the guard, after the cycle repair.

`contract_catalog.md` is a ten-row brochure with broken canonical paths and a 2026-09-29 verification date. It is not the catalog. `nf_domain_index.yaml` lists the short extended-form subset. `index.yaml` is the 112-ID index, with the two defects above. Names in `standard.yaml` with no contract found: RBGNF, IZQNF, RBNF.

## E. Recommended retained collection

Keep these in the active mathematical collection, each with the limit written on the entry:

- **BCNF, 2NF, 3NF, 4NF, ETNF, RFNF** on a declared cover, with the cover quantifier in the contract.
- **DKNF** as the theorem whose membership function refuses to decide.
- **0NF and NF2** as the two boundary markers outside the flat chain.
- **5NF** once `BudgetUnknown` stays unknown.
- **6NF and SKNF** once the false accepts are closed. Until then, keep the prose and demote the functions.
- **DBCNF, BSS-NF, MIC-NF**, and the rational-quotient and sign-switching normalizers after the citations match the Rust.
- **DHNF** as the draft Hodge theorem.
- **L1 constraint closure** as the draft distinction between a zero gap and a zero residual.
- **TSNF** as a finite orientation and Stokes screen, with Smith correctness marked open.
- **TBNF** as alphabet plus parse, with the bijection marked open.
- **Change-BQNF** as a protocol, not as a relational normal form.

Keep, outside the mathematical catalog, the loss-ledger rule, the ASRF guard after the cycle repair, the NULL-fence that schema-totality actually implements, and the MSS-N unverified-`qed` firewall.

Remove from the active index now: the eight DDC rows, `qm_classical`, `bqnf_fermion_sign`, and schema-totality under its current sentence. Archive the physics and experimental checklists. Leave every archived file in the tree.

What is lost if the retained core disappears: the ability to decide BCNF and its neighboring screens on a finite declared cover, to chase a join dependency with an explicit budget, to refuse a fake DKNF decision, to canonicalize a necklace, a fixed rational coboundary class, and a fixed graph’s sign pattern, and to check a supplied meron witness. What is not lost: cohomology, a Hodge decomposition, a solution of the fermion sign problem, or a relational normal form for CDT.

## F. Follow-up work

1. Add a unit test whose schema is `ABC`, FDs `A→B` and `A→C`, JD `*[ABC, ABC]`, and assert `check_6nf` is false. Generate or refuse FD-implied JDs.
2. Add a unit test for `ABC` with only `B→C` and an empty JD list, and assert `check_sknf` is false.
3. Make `check_5nf` return the chase status `BudgetUnknown` unchanged. Test a budget of 0.
4. Change `verify_dhnf` so a caller-supplied slot cannot be named `HodgeDecomposedExact`. Stop citing it from `nf.ddc.hodge_canonical` until `d0`, `d1`, and the inner product are inputs.
5. In `verify_asrf`, report a cycle only when both directions exist. Add the one-edge fixture `target → caller`.
6. Default ZFNF feasibility and the SN flags `certified_fold`, `measure_declared`, and `scope_declared` to false.
7. Split `index.yaml`: remove ACNF from `draft`, move EKNF’s index bucket to `draft` or mark the contract `active` on purpose, and move the eight DDC IDs plus schema-totality and `qm_classical` out of `active`.
8. Point the README at `code/rust/checks/normal_forms`. Delete the L1-solver sentence in the fermion module header, or implement the distance the contract says is not claimed.
9. Replace the schema-totality active paragraph with the NULL-fence behavior, or implement the key-projection chase the paragraph describes.
10. Retitle `tsnf.boundary_nilpotence_identity` from `machine_checked` to a finite check, and leave Euler–Poincaré open.
11. Replace the duplicate `bqnf_fsign` path with one file. Narrow 1NF’s contract to the checker, or extend the checker with required domains and a key.
12. Leave OWE-7000 and the neighboring classical obligations open until a Lean 4.33 proof or a finite countermodel exists. Do not close them from Rust–Python parity.

## G. Coverage and reproducibility

Reviewed revision: `13ddfcd35f68b350af528a77ce3a2f2431b28e2c`, commit time `2026-11-28 02:08:19 -0500`, subject `Phase 1 Slice 2: inspect Rust mathematical ownership (#609)`. Retrieval date 2026-11-28. `git rev-parse origin/main` returned that SHA again in the continuation that closed the audit.

Filesystem: 369 files under `normal_forms/` (122 SVG, 121 YAML, 115 Markdown, 6 JSON, 3 SQL, 2 JPG). Top-level `nf.*.yaml` count 112. Contract rows 113 because of the identical `bqnf_fsign` pair. Distinct IDs 112. Index: 25 active, 87 draft, 1 deprecated, 112 unique IDs. Files and index IDs match. Multi-bucket ID: `nf.cohomology.acnf`. Status drift: `nf.classical.eknf`.

Material read: `AGENTS.md` had no normal-form section. README, `index.yaml`, `contract_catalog.md`, both domain indexes, the golden standard, definitions, and contract schema, `loss_ledgers.md`, and a digest of all 113 contract rows. Load-bearing contracts were re-opened in the digest, including 5NF through SKNF, the DDC block, ASRF, schema-totality, TSNF, DBCNF, TBNF, ZFNF, BSS, MIC, BQNF, RPCNF, and the physics cluster.

Code inspected: `check_1nf` through `check_dknf`, the chase, `check_eknf`, `check_tbnf`, `canonicalize_dbcnf`, `verify_zfnf`, `verify_dhnf`, `verify_asrf`, `verify_bssnf`, `verify_micnf`, `evaluate_sn_*`, `evaluate_rpcnf`, `compute_smith_normal_form`, `verify_tsnf` through the Stokes product, and the schema-totality fence header. `normalize_cochain` and `normalize_sign_cochain` were read in an earlier pass; a later pass confirmed their lines and the L1 header.

Checks executed: `git rev-parse`, `git log -1`, `git grep` for the fermion normalizers, `git rev-parse` of the two `bqnf_fsign` blobs. No `cargo test`, no `lake`, no Python test. The counterexamples were not run.

A later line-ending check on the review worktree reported 363 “real” diffs only because empty `git diff --numstat --ignore-cr-at-eol` output was counted as content. Raw diffs of those paths are equal insertion and deletion counts. `git diff --ignore-cr-at-eol` is empty. Those paths are CRLF-only and are not part of this audit’s evidence.

Reported by the repository and not re-executed: m13’s `cargo test -p normal_forms` parity with simplex-normal-forms `17a9adf`; the claim ledger’s count of open obligations; in-crate golden tests. The ledger text for OWE-7000 through the 5NF obligation was read and still says `OPEN_PROOF_OBLIGATION`.

Not inspected: SVG diagrams, a systematic Markdown-versus-YAML reconstruction scan, `pnf_nest` / `pnf_unnest` bodies, `verify_bqnf_fsign`, `repair_divisibility`’s proof, the eight DDC procedures beyond the search that did not find them, and `governance/rust/math_ownership/INSPECTION.md`. The 4NF “preserved” line in the golden definitions was not checked against Fagin 1977. `contracts_json` count 116 versus m13’s 121 was not re-hashed.

Adversary and defender were two passes by the same reader. No subagent was launched. The second pass withdrew an unfinished EKNF false-reject and kept 6NF, SKNF, the 5NF budget, the Hodge slot, the ASRF cycle, and the default-true flags, because those were read off the source. The defender’s surviving results are the KEEP rows and the “surviving result” sentences in section C.

Unresolved on purpose: `nf.bridge.wir_relvar`, `nf.runtime.mtnf`, `nf.physics.dfnf`, `nf.experimental.qm_classical`, `nf.query.spja`’s function, the unread `verify_bqnf_fsign` body, and whether WDNF’s non-claims differ from PDNF’s by more than the digest shows.
