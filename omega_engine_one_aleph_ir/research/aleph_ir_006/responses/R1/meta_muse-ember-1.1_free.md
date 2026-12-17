## D.1 Executive conclusion

Continue the existing Aleph pipeline as a **storage and reconstruction system**, and experimentally challenge it as a **mathematical-discovery system**. Do not abandon it, and do not treat its present success as evidence for law compression.

The central conclusion is that one representation cannot simultaneously be:

1. a faithful elaborated Lean expression,
2. a shared structural DAG for storage,
3. a generator-plus-substitution system for laws,
4. an equivalence-checked normal form, and
5. an obstruction-preserving representation for a protected question.

These are the packet's distinct claims:

- $P_i = G[\sigma_i]$: proof-term / record compression, if every $P_i$ reconstructs.
- $T_i = F[\theta_i]$: many theorems are instances of one law $F$. This is different from (1).
- $N(x)=N(y)$ while $q(x)\ne q(y)$: $N$ erases a distinction $q$ still needs. This is an obstruction witness, not a successful compression.

`pack_records` / `unpack_records` address, at most, (1) at the record level. The packet reports $0$ verified mathematical equivalences in the PR 1390 baseline, and `search` sets `verified_pairs` to $0$. Therefore (2) is not established by round-trip packing, subtree sharing, or candidate detection.

The existing approach should be **continued in one particular respect** — faithful `DeclRecord` capture, `canon_module` identity, dependency fingerprinting for invalidation, and Ball round-trip as C0 storage — **modified** by keeping Equivalence, Generative, and Obstruction views explicitly separate from Structural IR, and **experimentally challenged** by a bounded prototype that tries to state and check a law-level representation on named declarations such as `Factors`, `Descends`, `Adequate`, and `SameProfile`, without assuming it will succeed.

No corpus-scale claim about the 190,773 Math files is warranted.

## D.2 Established research

All references below are marked **unverified** in the sense required by the prompt: I did not open them in this call and have no repository or tool access beyond the packet. They are starting points, not adopted commitments, and no result below is claimed as checked here.

**1. *Programming in Martin-Löf's Type Theory* — Bengt Nordström, Kent Petersson, Jan M. Smith, 1990. No DOI/arXiv cited here — unverified.**
Matters here because dependent types make types, terms, and proofs interdependent: a term cannot in general be moved, shared, or generalized without its type and context. This is the basic reason a purely untyped expression DAG is insufficient for kernel reconstruction.

**2. *Practical Foundations for Programming Languages* — Robert Harper, 2016. DOI: 10.1017/C9781316579220 — unverified.**
Matters here for the distinction between internal language (typed terms, contexts, substitutions) and external presentation (notation, binder names, surface syntax). Aleph's `DeclRecord` already reflects this split: trees use de Bruijn variables, while binder names are kept in separate binder lists.

**3. *The Lambda Calculus: Its Syntax and Semantics* — H. P. Barendregt, 1984. No DOI/arXiv cited here — unverified.**
Matters here for de Bruijn representation, $\alpha$-equivalence, substitution, and why binder-name erasure is sound for structural identity but lossy for human-readable reconstruction and for provenance.

**4. Anti-unification — Gordon D. Plotkin, 1970, work on least general generalization; John C. Reynolds, 1970, related work. No DOI/arXiv cited here — unverified.**
Matters here because `anti_unify` in `generalize.py` is an instance of this idea: given two terms, compute a common generalization and substitutions. The mathematical caveat is central: existence of a least general generalization for first-order terms does not by itself prove that the generalization is a mathematical law, is type-correct in a dependent setting, or preserves the intended equivalence.

**5. *egg: Fast and Flexible Equality Saturation* — Max Willsey, Chandrakant Nair, Yisu Remy Liu, et al., 2021. arXiv:2104.01523 — unverified.**
Matters here as a contrast: equality saturation represents many equivalent terms in an e-graph and rewrites under stated equations. Aleph's `detect.py` emits candidate pairs; it does not, on the packet evidence, maintain an e-graph with checked rewrite rules. Importing the name "e-graph" without the rewrite-checking discipline would duplicate vocabulary, not capability.

**6. *DreamCoder: Growing generalizable, interpretable knowledge with wake-sleep Bayesian program synthesis* — Kevin Ellis, Catherine Wong, Maxwell Nye, et al., 2021. arXiv:2006.08381 — unverified.**
Matters here for library learning: learning reusable abstractions (a library) plus programs that use them, with a cost model. This is analogous to claim (2), $T_i=F[\theta_i]$, but DreamCoder-style evidence requires reconstruction of the original programs from library + residual, not merely discovery of repeated subterms.

**7. Minimum description length — Jorma Rissanen, 1978, "Modeling by shortest data description," *Automatica*. DOI: 10.1016/0005-1098(78)90005-5 — unverified.**
Matters here because "compression" is meaningless without a stated code: generator $G$, substitutions $\sigma_i$ or $\theta_i$, dictionary, and decoder. Aleph's Ball account reports raw bytes, packed bytes, and dictionary bytes for records; that is a code-length statement for records, not yet a code-length statement for laws.

**8. Abstract interpretation / counterexample-guided abstraction refinement — Patrick Cousot and Radhia Cousot, 1977, "Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation, by fusion and widening of program iterations and by non-iterative descent in Widening and Narrowing Methods," POPL. DOI: 10.1145/800228.806647 — unverified; CEGAR line generally unverified here.**
Matters here for the Obstruction view: an abstraction is useful only relative to a property $q$ it must preserve. If $N(x)=N(y)$ but $q(x)\ne q(y)$, refinement — keeping more structure — is required, not celebration of the smaller representation.

No reference above is used as evidence that Aleph satisfies any contract. In particular, a name match with `nf.derivation.irnf`, `nf.derivation.pdnf`, or `nf.change.bqnf` is not contract satisfaction, per the packet.

## D.3 Comparison against Aleph

**Keep.**

- `canon_module` and `module_components` in `inventory.py`: they keep `A.«B.C»` distinct from `A.B.C`. Any alternative IR must preserve this distinction or explicitly state that it erases module identity and accept the resulting non-reconstructibility of source identity.
- `dependency_fingerprint` as `H(dep-fp/v1, source digest, sorted child fingerprints)`: correctly an invalidation fingerprint, with completeness carried by `closure_status`, not hidden in the digest. A law-level IR should reuse this for cache invalidation, not reinvent it.
- `DeclRecord` in `ir.py`: module, name, kind, level parameters, type tree, body tree, binder lists, dependency lists. This is the right substrate for Source/Kernel/Structural views because it separates erased trees from binder names and dependencies.
- `pack_records` / `unpack_records` / `verify_archive` in `production.py`: keep as the C0 storage layer. The packet's fresh synthetic check is not a confirmation of the reported 49.85% four-module figure, and neither figure is evidence for C4 law sharing.
- The production repairs named in the packet: `budget_exhausted` (6-hour runtime budget from run start, no calendar deadline), `resume_reuse_decision` (all four digests must match), `verification_report` (digest-only $\ne$ full verification; independent process $\ne$ independent implementation), `package_ownership` (lakefile-driven, empty if absent), `classify_shards` (refuses missing/digest-mismatched JSONL), `_save_state` (atomic replace; invalid or incomplete state is not resumed). These are engineering repairs, not theorems.

**Missing, relative to the six views.**

- *Source IR* is partially present via `DeclRecord.module` and `package_ownership`, but package identity is honestly empty when no lakefile is found. Much of `fm/lean/Aleph` may have no lakefile beside the file. An alternative IR must not fabricate the name Aleph.
- *Kernel IR* is present as elaborated type/body trees, but the packet does not establish kernel replay as part of `search`; `verified_pairs` is $0$.
- *Structural IR* is present via shared DAG packing after binder-name erasure. This is exactly where loss occurs: binder names, notation, comments, and intended generality are not in the trees.
- *Equivalence IR* is missing as a checked object. There is no stated equivalence relation plus checker that promotes a candidate pair from `bucket_pairs` to a verified equivalence. `exact_key` / `type_key` give keys, not mathematical equivalence.
- *Generative IR* is missing as a validated object. `anti_unify` can propose a generalization; nothing in the packet shows a typed substitution $\theta_i$, a residual, and a reconstruction $F[\theta_i]=T_i$ checked against the original declaration, let alone a positive cost delta at corpus scale.
- *Obstruction IR* is missing as a first-class output. The packet's Lean files contain obstruction results, but the Python pipeline has no representation of "this normal form erases a distinction $q$ still needs" as a pipeline output distinct from failure.

**What would duplicate an existing function.**

- A new canonicalizer duplicating `canon_module`.
- A new fingerprint duplicating `dependency_fingerprint`.
- A new packer duplicating `pack_records` / `unpack_records`.
- A new candidate enumerator duplicating `bucket_pairs` — noting the known limit: at `detect.py` line 631 a bucket walks `itertools.combinations`, and `max_pairs_per_bucket` bounds emission, not the combinations loop. Any prototype must state its enumeration bound honestly.
- A new "verifier" that only compares digests, duplicating the digest-only mode that `verification_report` correctly refuses to call full verification.

**What cannot be recovered from an elaborated Lean expression alone.**

From a `DeclRecord` tree alone one cannot recover: binder names (stored separately, erased from trees); surface notation and comments; source package ownership when no lakefile exists; the intended equivalence under which two declarations should count as "the same law"; the protected question $q$ that a normal form must not erase; the intended generality of a generalization (which variables were meant to be universally quantified laws vs. accidental coincidences); and provenance/motive for a candidate pairing. These must be represented as separate, explicit data if they are to be used at all — they cannot be read off the elaborated term.

## D.4 Mathematics

I separate formulas I have executed from formulas I have not. **I executed nothing in this call.** The only proof below is given in full in this section; everything else is definition or conjecture.

**Definitions.**

- An *expression* is a tree/DAG over sorts, constants, application, lambda, pi, let, nat, string, projection, and de Bruijn variables, as in `DeclRecord` trees.
- A *type* is an expression classified by a sort, together with its context (level parameters, binder types). Types survive only if the representation stores them; a body-only DAG erases them.
- A *proof term* is a term whose type is a proposition and which is checked by the kernel. Proof-term compression (claim 1) requires reconstruction of the exact proof term, not merely a proof of the same proposition.
- A *law* is a universally quantified statement $F$ with typed parameters, intended to generate instances $T_i = F[\theta_i]$. A law is not a subterm; it is a statement plus a substitution discipline.
- An *operation* is a function symbol with arity and typing rules in a signature. Operations belong to the signature, not to any one proof.
- A *carrier* is the type/set on which operations act. Identifying two carriers (e.g. a sum's carrier with a cochain carrier) is a substantive claim requiring a stated isomorphism or equality, not a naming coincidence.
- An *invariant* is a function $I$ such that $I(x)=I(y)$ is necessary (or sufficient, if stated) for $x$ and $y$ to be equivalent under a stated relation.
- A *transformation* is a map $t$ on expressions/objects. Descent/factorization statements concern whether $t$ respects a map $p$.
- An *equivalence relation* $\sim$ must be stated with its checker: reflexivity, symmetry, transitivity are not enough; there must be a decision or proof procedure for the instances claimed.
- A *witness* is data certifying a claim: e.g. a substitution $\theta_i$ with $F[\theta_i]=T_i$ checked, or a pair $(x,y)$ with $N(x)=N(y)$ and $q(x)\ne q(y)$.
- An *obstruction* is a proof that no decoder / no factorization / no append-merge exists under stated assumptions.
- A *theory* is a signature plus axioms/equations plus the equivalence they generate. Two theories can share expressions while differing in laws.

**Theorem (erasure obstruction) — PROVED here.**

*Statement.* Let $N:X\to Y$ be any representation map and $q:X\to Z$ any predicate/function. If there exist $x,y\in X$ with $N(x)=N(y)$ and $q(x)\ne q(y)$, then there is no function $D:Y\to Z$ with $D(N(x))=q(x)$ for all $x$. In particular, no decoder from $N$-representations alone can recover $q$.

*Proof.* Suppose such $D$ existed. Then $q(x)=D(N(x))=D(N(y))=q(y)$, contradicting $q(x)\ne q(y)$. ∎

*Corollary.* A normal form $N$ can be simultaneously a successful compression for reconstruction of $x$ (if $N$ is injective on the relevant domain, or a decoder $D(N(x))=x$ exists) and an obstruction for $q$ (if $N$ is not $q$-faithful). Success for one task does not transfer to another. This is a proof about the stated functions; it is not a measurement of Aleph.

**Reconstruction criterion (stated, not executed).**

Claim (1), $P_i=G[\sigma_i]$, is established for a finite set $\{P_i\}$ iff a decoder is exhibited with $\mathrm{Decode}(G,\sigma_i)=P_i$ for every $i$, checked term-by-term, and $\mathrm{cost}(G)+\sum_i\mathrm{cost}(\sigma_i) < \sum_i\mathrm{cost}(P_i)$ under a stated code. Claim (2), $T_i=F[\theta_i]$, additionally requires $F$ to be a stated law with typed $\theta_i$ and a checker that $F[\theta_i]$ is the original theorem statement (and, if proof compression is also claimed, its proof). Neither criterion is discharged by subtree sharing counts or by candidate-pair emission.

**Counterexample schema (not executed).**

If $N$ is binder-name erasure plus DAG sharing, take $x,y$ differing only in binder names that a protected question $q$ (e.g. readability, provenance, or a name-sensitive contract) distinguishes. Then $N(x)=N(y)$, $q(x)\ne q(y)$, and by the Theorem no decoder from $N$ alone recovers $q$. This schema is instantiated by Aleph's design choice to erase binder names from trees; whether a specific $q$ in a specific contract is so affected is UNRESOLVED without naming that contract's $q$.

## D.5 Positive example

Use the named declarations `Factors`, `Descends`, `Adequate`, and `SameProfile` from the packet. Two materially different representations:

**Representation A — Kernel/Structural record (essentially `DeclRecord` + Ball).**

- *Kept:* module via `canon_module`, name, kind, level parameters, type tree, body tree (de Bruijn), binder lists, dependency lists; shared DAG + string table + literal encoding via `pack_records`.
- *Erased:* binder names from trees (kept separately in binder lists), surface syntax, comments, intended law generality, protected question $q$.
- *Types survive?* Yes, as stored type trees, provided the type tree is packed and unpacked; reconstruction of the record is exact if `unpack_records(pack_records(r)) = r` canonically.
- *Reconstruction requires:* the full record decoder; kernel replay is a separate check (`verification_report` distinguishes record reconstruction, kernel replay, mathematical equivalence).
- *Operations supported:* storage, deduplication of identical subtrees, digest-based invalidation via `dependency_fingerprint`, exact-key grouping via `exact_key`/`type_key`.
- *Cost:* reported in the packet for a four-module Ball account (172 declarations, 567,793 raw bytes → 284,716 packed bytes, 49.85% reduction, reconstruction reported exact) — **not re-run here, not confirmed by the packet's synthetic check**. Cost is dictionary + packed bytes; no law-level cost is stated.

In this representation, `Descends` is a predicate on maps, `Adequate` is a predicate, `adequate_iff_quotient` relates them, and `Factors` is fiber/quotient constancy data. Nothing is collapsed: `Descends` (factorization of $p$ and $p\circ t$) is not identified with `quotientStep` (an endomorphism of $\mathrm{Image}\,p$). That non-identification is the positive content: the representation does not over-claim.

**Representation B — Law/Generative + Obstruction record (proposed, not existing).**

- *Kept:* a stated signature (carriers, operations), a stated law $F$ with typed parameters, substitutions $\theta_i$, residuals, the equivalence $\sim$ under which $F[\theta_i]\sim T_i$ is claimed, the checker used, and an explicit obstruction field: the protected predicate $q$ and whether $N$ is $q$-faithful.
- *Erased:* proof terms (unless proof compression is separately claimed and checked), binder names, and any structure not needed by $F$ — but erasure is declared per-field, not implicit.
- *Types survive?* Only as the typing discipline of $F$ and $\theta_i$. Full elaborated types of instances are recoverable only if $F[\theta_i]$ plus the typing rules reconstruct them; otherwise types are erased and must be listed as such.
- *Reconstruction requires:* $\mathrm{Decode}(F,\theta_i)$ checked against $T_i$ under $\sim$, plus, for proof claims, kernel replay. For `SameProfile`, reconstruction of the *profile equivalence* requires only the cross-multiplication invariant (see below), not division or a gcd-1 representative — and the packet explicitly warns `WeightProfile.lean` is not an IRNF instance and states no gcd-1 primitive representative.
- *Operations supported:* instantiation of laws, equivalence checking under $\sim$, obstruction reporting when $N(x)=N(y)$ but $q(x)\ne q(y)$, cost accounting $\mathrm{cost}(F)+\sum\mathrm{cost}(\theta_i)$ vs. $\sum\mathrm{cost}(T_i)$.
- *Cost:* unknown until $F$, $\theta_i$, and the code are exhibited. This is the honest cost of Representation B: it may be larger than A for storage, and smaller only if genuine law sharing exists.

`SameProfile` is the cleanest positive illustration: stating profile equality by cross-multiplication, without division, keeps exactly the invariant needed (proportionality of weights) while erasing the representative. That is a Representation-B-style move done correctly in Lean: the erased structure (choice of representative/scale) is precisely what the invariant does not need, and the packet's warning that this is not IRNF shows the discipline of not over-claiming a contract (`nf.derivation.irnf` has `verification_status: absent` and no bound local evaluator).

Neither representation is best for every task: A is right for archival storage and invalidation; B is right for law discovery and obstruction reporting; conflating them produces false compression claims.

## D.6 Negative example

**Assumption that fails:** "If two declarations share structure / a candidate pair is detected / a normal form identifies them, then they are instances of one law, or the identification is harmless."

Counterexamples already written down in the packet:

1. **Total decoder vs. quotient decoder.** `Descends` is `Factors` of $p$ and $p\circ t$; `quotientStep` is an endomorphism of $\mathrm{Image}\,p$. Replacing `Descends` with `adequate_iff_quotient` changes the statement. A representation that identifies them erases the distinction between factorization through $p$ and an endomorphism on the image — by the Theorem in D.4, if a protected question $q$ distinguishes these, no decoder from the collapsed representation recovers $q$.

2. **Carrier identification refused.** `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`; it does not mention `FiniteCochain`. Identifying those carriers is refused by the compression-experiments note. A Structural IR that merges them on syntactic similarity would manufacture a law that was never stated.

3. **Append obstruction.** `no_partition_append_decoder` in `0.8.1.0.8.PartitionAppendObstruction.lean` is not a reason to delete `combine_normalizeColumn`, and the converse is also refused. Treating an obstruction theorem as an instruction to delete code, or treating existing code as refuting the obstruction, both fail: the obstruction is about decoders under stated assumptions, not about the existence of a function with that name.

4. **Empty source vs. total decoder.** The packet lists this as a separate witness from `empty_source_no_factors`. Collapsing "no source" with "a total decoder exists" is exactly an $N(x)=N(y)$, $q(x)\ne q(y)$ error.

In each case the failing assumption is that structural/normal-form identity implies mathematical identity for the question at hand. The pilot note quoted in the packet — 12 definitional equalities recompiled, of which body matching misses 7 (the note's counts, not recomputed here) — points the same way from the other side: body matching (a structural criterion) both misses genuine definitional equalities and cannot be promoted to equivalence checking.

## D.7 Bounded experiment

**Status: proposed on paper. Not run. No results claimed.**

*Inputs.* The named declarations only: `Factors`, `Descends`, `Adequate`, `quotientStep`, `adequate_iff_quotient`, `SameProfile` (from `WeightProfile.lean`), plus `finSum_eq_period` / `CyclePeriod.C1` as a negative control. Source: `DeclRecord`s as produced by the existing pipeline at the pinned revision; no Math corpus, no estate re-run.

*Algorithm.*

1. Encode each declaration in Representation A via existing `pack_records`; verify `unpack_records` round-trip per record.
2. Encode each in Representation B by hand-specifying, per declaration: signature fragment, candidate law $F$ (if any), typed substitution $\theta_i$, stated equivalence $\sim$, checker, protected predicate $q$, and cost under a stated code (e.g. byte length of a canonical serialization of $F$ and $\theta_i$).
3. For each pair that Representation B identifies, run the stated checker for $\sim$; for each pair Representation A shares subtrees between, record whether B identifies them.
4. For the negative control (`finSum_eq_period` vs. `FiniteCochain`), require B to either exhibit a stated carrier identification with checker, or record an obstruction.

*Expected outputs.* A table: per declaration, A-cost and round-trip result; per candidate law, B-cost, checker verdict, and $q$-faithfulness verdict; per negative control, obstruction recorded. No aggregate corpus figure.

*How to check.* Round-trip equality for A; checker-produced proof/witness for each B identification; explicit $q(x)\ne q(y)$ witness for each obstruction claim. Digest agreement alone is not accepted as verification, per `verification_report`.

*Success.* B identifies at least one pair (e.g. a genuine `Descends`/`Adequate` relationship) with a checked $\sim$, positive cost delta under the stated code, and no $q$-erasure for the stated $q$; and B correctly refuses the negative-control identification.

*Failure.* B identifies nothing checkably, or identifies the negative control, or achieves identification only by erasing a distinction some stated $q$ needs, or cost delta is non-positive. Any of these refutes the law-compression claim *for these declarations under this code* — not for all possible codes.

*Resource bound.* Inputs bounded to the named declarations (tens of records, not 45,527). Enumeration: no `bucket_pairs` over large buckets; pairs are hand-listed, so the known `itertools.combinations` blow-up in `detect.py` is avoided by construction and must be reported as avoided, not solved. Runtime budget: the existing 6-hour `DEFAULT_RUNTIME_BUDGET_S` is an upper bound from run start; the experiment should target minutes and stop at the first checker failure per candidate. No calendar deadline is introduced.

## D.8 Recommendations

- **continue existing implementation** — `DeclRecord`, `canon_module`, `dependency_fingerprint`, `pack_records`/`unpack_records` as the C0 storage and invalidation layer. Do not present Ball round-trip as mathematical equivalence.
- **repair existing implementation** — keep `verification_report`'s distinctions (digest-only $\ne$ full; independent process $\ne$ independent implementation) enforced at every call site; keep `resume_reuse_decision` requiring all four digests; keep `classify_shards` refusing missing/mismatched shards. State the `bucket_pairs` enumeration bound honestly wherever candidate generation is described.
- **prototype an alternative** — Representation B (law/generative + obstruction record) on the bounded declaration set in D.7 only, reusing `anti_unify` as a proposer and requiring a separate checker for $\sim$ and reconstruction. Do not build a second packer, canonicalizer, or fingerprinter.
- **investigate a mathematical obstruction** — for each candidate normal form (`nf.derivation.pdnf`, `nf.derivation.irnf`, `nf.change.bqnf`), name its protected predicate $q$ explicitly and test $q$-faithfulness before any use; note `irnf` and `bqnf` have `verification_status: absent`, `bqnf` is `theory_status: proposed`, and MIN/MAX are not given the additive repair licence stated for SUM, COUNT, AVG. The packet records the review's reading that `BqnfValidator::evaluate` returns `Unsupported` for MAX/MIN; that reading was not re-executed here.
- **defer pending evidence** — any corpus-scale law-compression claim, any C0→C4 inference, and any Math-ingestion claim (190,773 files awaiting). The PR 1390 baseline is preserved context, not a result of this campaign.
- **reject** — the inference from subtree sharing, candidate detection, digest agreement, or a contract name match to verified mathematical equivalence or contract satisfaction. Also reject identifying `Descends` with `quotientStep`, and identifying the `finSum_eq_period` carrier with `FiniteCochain`, absent a stated and checked identification.

## D.9 Claim classification

Labels follow the prompt strictly: PROVED only where I give the proof; CHECKED/MEASURED only for executions/measurements I actually performed (none in this call); otherwise CONJECTURED or UNRESOLVED. Packet-reported figures are attributed to the packet and are not re-claimed as my measurements.

- The erasure-obstruction theorem and corollary in D.4 (no decoder recovers $q$ from $N$ when $N(x)=N(y)$, $q(x)\ne q(y)$): **PROVED** — proof given in D.4.
- The universal claim "structural/normal-form identity implies mathematical identity for every protected question": **REFUTED** — by the proved theorem applied to any $N,q$ with a distinguishing pair; concrete Aleph instances (binder-name erasure; `Descends` vs. `quotientStep`) are **SUPPORTED** by the packet's descriptions but the specific $q$ for a specific contract remains **UNRESOLVED** until $q$ is named.
- PR 1390 baseline figures (939 classified, 544 exported, 237 failed, 158 blocked, 45,527 declarations, 18,180 theorem bodies, ~1.48 GB, 0 shard mismatches, 0 verified equivalences, 190,773 Math files awaiting) and the four-module Ball account (172 declarations, 567,793 → 284,716 bytes, 49.85%, reconstruction reported exact): **UNRESOLVED** as claims by me — reported in the packet, explicitly not re-run there or here. I make no MEASURED claim for them.
- The packet's fresh synthetic check (deterministic packing, round-trip on one synthetic declaration, exit-2 refusals, digest-only refusal): **UNRESOLVED** as my claim — reported in the packet, not performed here; it does not confirm the 49.85% figure, per the packet itself.
- Pilot-note counts (12 definitional equalities, body matching misses 7): **UNRESOLVED** — the note's counts, not recomputed here or in the packet.
- "Existing Aleph objects (`DeclRecord`, `canon_module`, `pack_records`, production repairs) are correctly described in the packet": **UNRESOLVED** by independent inspection — I have no repository access beyond the excerpts; I rely on the packet's pinned-revision reading.
- "Representation B can achieve checked law identification with positive cost delta on `Factors`/`Descends`/`Adequate`/`SameProfile`": **CONJECTURED** — testable by the D.7 experiment; no evidence yet.
- "C0 subtree sharing is evidence for C4 shared laws": **REFUTED** as a logical inference — sharing is consistent with both law sharing and accidental/structural coincidence (negative control in D.6); whether any specific sharing instance is a law is **UNRESOLVED** pending a checker.
- "A detected law pattern satisfies a normal-form contract (`pdnf`/`irnf`/`bqnf`)": **UNRESOLVED** — `pdnf` is draft/executable, `irnf` and `bqnf` are draft with verification absent, per the packet; name match is not satisfaction.
- "What cannot be recovered from an elaborated expression alone" (binder names, notation, package ownership, intended equivalence, protected $q$, intended generality, provenance): **CONJECTURED** in its general form, **PROVED** only for the formal core (any $q$ distinguished within an $N$-fiber is unrecoverable from $N$ alone, D.4). The itemized list follows from the packet's description of `DeclRecord` (binder names erased from trees, kept in binder lists; package empty without lakefile) but was not independently verified here.
- Research references in D.2: **UNRESOLVED** — all marked unverified; bibliographic details are from memory and must be checked before citation in any downstream document.

**Non-claims.** I do not claim to have run any code, re-measured any corpus figure, re-proved any Lean file in `fm/lean/Aleph/`, re-executed the Rust checkers under `code/rust/checks/normal_forms/`, or verified any contract in `omega_engine_normal_forms/`. I do not claim Representation B is superior overall, that any law compression exists in the 45,527 declarations, or that the six views should become six systems — the packet states they are research distinctions, not an authorized split, and this response respects that.