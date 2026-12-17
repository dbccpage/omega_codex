## D.1 Executive conclusion

Central conclusion: equivalence in Aleph IR should be represented as a relation annotated with a normal-form contract and an explicit proof obligation, not as a bare equality class, content hash, or DAG node. Merging an equivalence class is valid only when the contract's protected skeleton is present in the elaborated record and every erased distinction is irrelevant to every protected question still open.

The existing Aleph approach should be **modified**, not abandoned, in one particular respect: candidate generation in `detect.py`/`bucket_pairs` and generalization in `generalize.py` must carry an explicit contract id from `omega_engine_normal_forms/index.yaml` and must refuse a pair unless the `DeclRecord` can present that contract's protected skeleton. `verification_report` must record the contract id and must not treat `digest_only` as equivalence. Do not create a competing `normal_forms/` catalogue; use `omega_engine_normal_forms/`.

## D.2 Established research

- **Equality saturation and e-graphs.** Tate, Stepp, Tatarchuk, and Lerner, "Equality Saturation: A New Approach to Optimization," PLDI 2009. DOI: 10.1145/1531266.1531279 (reference not opened; unverified). Willsey et al., "egg: Fast and Extensible Equality Saturation," PLDI 2021; arXiv:2004.03082 (reference not opened; unverified). Matters here because e-graphs merge terms into congruence classes, which is exactly the operation that can erase binder names, universe levels, and definitional distinctions in `DeclRecord` trees.
- **Congruence closure.** Nelson and Oppen, "Fast Decision Procedures Based on Congruence Closure," 1980 (reference not opened; unverified). Matters here because it decides ground equality but says nothing about definitional versus propositional equality in dependent types.
- **Dependent type theory / Calculus of Constructions.** Coquand and Huet, 1988 (reference not opened; unverified). Matters here because Aleph IR trees use de Bruijn variables, sorts, constants, application, lambda, pi, let, nat, string, and projection; equivalence must respect conversion, not merely syntactic identity.
- **Proof irrelevance.** No specific citation opened (unverified). Matters here because Lean's `Prop` is not proof-irrelevant by default; merging proof terms can break proof-relevant obligations that a protected question still needs.
- **Typed anti-unification.** Plotkin 1970; Reynolds 1970; Kutsia et al. (references not opened; unverified). Matters here because `anti_unify` in `generalize.py` must respect types and binders, or it will over-generalize and manufacture invalid law patterns.
- **Minimum description length.** Rissanen, 1978 (reference not opened; unverified). Matters here as motivation for compression only; it does not establish equivalence.

## D.3 Comparison against Aleph

**Keep:**
- `canon_module`, `module_components`, `dependency_fingerprint` in `fm/aleph_ir/aleph_ir/inventory.py` — component display keeps `A.«B.C»` and `A.B.C` distinct; the fingerprint is an invalidation fingerprint, not completeness.
- `DeclRecord`, `exact_key`, `type_key` in `fm/aleph_ir/aleph_ir/ir.py` — de Bruijn trees with binder lists kept separate; the right substrate for attaching contract metadata.
- `bucket_pairs` in `fm/aleph_ir/aleph_ir/detect.py` — the cap bounds emission, not the combinations loop; keep the loop but extend the emitted pair with a contract id and obligation.
- `anti_unify` in `fm/aleph_ir/aleph_ir/generalize.py` — keep as the generalization primitive, but require typed, binder-aware anti-unification.
- `pack_records`, `unpack_records`, `verify_archive`, `budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards` in `fm/aleph_ir/aleph_ir/production.py` — keep the round-trip, the 6-hour budget, the digest-based resume gate, and the four-check verification report.
- Entry `fm/aleph_ir/ballc.py` calling `aleph_ir.ball.main`.

**Missing:**
- No normal-form contract object in Python; no link from a candidate pair to `omega_engine_normal_forms/index.yaml`.
- No `protected skeleton` or `erased structure` fields on `DeclRecord`; no obstruction class in the Python pipeline.
- `verification_report` has flags (`byte_integrity`, `record_reconstruction`, `kernel_replay`, `mathematical_equivalence`, `independent_process`, `independent_implementation`) but no contract id, and `digest_only` is explicitly not full verification.
- `resume_reuse_decision` accepts on four digest equalities only; digest agreement is not reconstruction or mathematical equivalence.
- `bucket_pairs` emission cap does not stop the `itertools.combinations` loop; enumeration can still continue.

**Duplicate (do not build):**
- Do not add a `normal_forms/` directory; the catalogue is `omega_engine_normal_forms/`.
- Do not reimplement `canon_module`, `dependency_fingerprint`, `pack_records`, or `unpack_records`.
- Do not build a second Python IR under `src/aleph/ir/`; that tree is a small Rust check crate at this revision.

## D.4 Mathematics

Definitions (unexecuted formulas):

Let `Γ ⊢ t : T` be a dependent type theory with universes `Type u`, Π-types, Σ-types, and de Bruijn binders. Definitional equality `t ≡ u` is convertibility, kernel-checkable. Propositional equality `t = u` is an identity type requiring a proof term. Proof irrelevance would identify any two proofs `p q : t = u`; this is not derivable in Lean's `Prop` without an axiom or `SProp`.

A normal-form contract `C` has a protected skeleton `skel(C)` and erased structure `erase(C)`. A term `t` presents a candidate for `C` only if `skel(C)` is present in the structure of `t` and every element of `erase(C)` is irrelevant to every open protected question `q`.

Counterexample (formula not executed in Lean; proof given here):

Let `N : ℕ → ℕ` be `N(x) = x mod 2`, and let `q(x) = x`. Then `N(2) = N(4) = 0`, but `q(2) = 2 ≠ 4 = q(4)`. If an e-graph or congruence closure merges `2` and `4` into one equivalence class because `N` agrees, then any function `f` respecting that class must satisfy `f(2) = f(4)`. Taking `f = q` yields `2 = 4`, a contradiction. Proof: by definition of the merged class, `2 ~ 4`; by congruence of `f`, `f(2) = f(4)`; but `q(2) ≠ q(4)`; therefore `q` cannot respect the class. The merge is mathematically invalid for any protected question that distinguishes magnitude. This proof is given in this report, so the logical claim is PROVED; a Lean formalization is unexecuted.

Dependent-types variant: merging `Fin 2` and `Bool` because both have two elements erases the type constructor. The protected question `q` = "is this term eliminable by `Fin.cases`?" distinguishes them, so the merge is invalid for elaboration.

## D.5 Positive example

Use `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean`: `Descends` is `Factors` of `p` and `p ∘ t`, and `adequate_iff_quotient` states an equivalence with a stated check. `canon_module` keeps `Aleph.TransformationDescent` distinct from `Aleph.Obstruction`. A candidate pair emitted by `bucket_pairs` could carry contract `nf.derivation.pdnf` if the asserted difference carries a witness and a consequence, matching PDNF's purpose line.

Also `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean` states `SameProfile` by cross-multiplication `a*d = b*c` without division. That supplies a witness and a consequence, so a record containing it could present a PDNF candidate. The proof obligation still missing in Python is to reconstruct the Lean proof term and run kernel replay; `verify_archive` currently reports `record_reconstruction`, `kernel_replay`, and `mathematical_equivalence` as false unless all four checks are performed. The packet states `WeightProfile.lean` is not an IRNF instance, so it must not be offered as one.

## D.6 Negative example

`fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean`: `SameProfile` is proved by cross-multiplication but does not state a gcd-1 primitive representative. IRNF's protected skeleton lists carrier, primitive weights, total mass, and gcd factor. Assuming `WeightProfile` satisfies IRNF because of a name match fails: the erased structure permits arbitrary positive scalar multiples, so `w` and `2w` would be merged, destroying primitivity. The assumption that fails is "a detected law pattern satisfies a normal-form contract" (equivalently, "theory_status established implies contract satisfaction").

Secondary obstruction: `fm/aleph_ir/ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md` records that `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1` but does not mention `FiniteCochain`; identifying those carriers is refused. The assumption "same `ℕ` sort implies same normal form" fails there.

## D.7 Bounded experiment

**Inputs:**
1. `omega_engine_normal_forms/index.yaml` at revision `e4afcfd7cca6c6d459a4a60961d7b9e7e8027dfb`, specifically the entries for `nf.derivation.pdnf`, `nf.derivation.irnf`, and `nf.change.bqnf` with their `theory_status`, `contract_status`, and `verification_status`.
2. `DeclRecord`s from `fm/aleph_ir/aleph_ir/ir.py` for the four-module Ball account (172 declarations) or the single synthetic declaration used by `ballc.py run`.
3. The recorded protected skeletons: PDNF (asserted difference with witness and consequence); IRNF (carrier, primitive weights, total mass, gcd factor); BQNF (boundary, quotient, MIN/MAX/SUM/COUNT/AVG with additive repair licence only for SUM, COUNT, AVG).

**Algorithm (not run here):**
For each contract `C`, read `index.yaml` only; do not create a competing catalogue. For each `DeclRecord`, walk `type_tree` and `body_tree` looking for constructor names/fields matching `skel(C)`. If the skeleton is absent, output "no candidate". If present, output "candidate" and name the missing proof obligation:
- PDNF: exhibit the witness and consequence for the asserted difference.
- IRNF: prove existence of a gcd-1 primitive representative and that arbitrary positive scalar multiples are erased.
- BQNF: prove the additive repair licence for SUM/COUNT/AVG, non-use for MIN/MAX, and transport of compiled shapes.

**Expected outputs:** a three-row table: contract | could existing elaborated records present a candidate? | missing proof obligation. Based on the packet: PDNF — possibly yes for `WeightProfile`-like records; IRNF — no for `WeightProfile` (no gcd-1 primitive representative); BQNF — no (theory_status proposed, verification_status absent).

**How to check:** a Python script reads `DeclRecord`s and prints the table. Success: output matches the packet's statuses and no record is marked contract-satisfied without a skeleton. Failure: any record claims contract satisfaction without presenting the protected skeleton.

**Resource bound:** O(n · |tree|) over n ≤ 172 records (or 1 synthetic record), tree size bounded by the shared DAG; wall-clock under 5 minutes, memory under 1 GB, within the 6-hour `budget_exhausted` but practically bounded. This report does not claim to have run it.

## D.8 Recommendations

- **Continue existing implementation:** `pack_records`/`unpack_records` round-trip; `dependency_fingerprint` invalidation; `canon_module` component display; `budget_exhausted` 6-hour bound.
- **Repair existing implementation:** `bucket_pairs` to attach a contract id and equivalence relation and refuse pairs lacking the protected skeleton; `verification_report` to require a contract id and not treat `digest_only` as full verification; `resume_reuse_decision` to not treat digest agreement as equivalence.
- **Prototype an alternative:** the bounded Python contract checker over `omega_engine_normal_forms/index.yaml` described in D.7, without modifying `production.py`.
- **Investigate a mathematical obstruction:** whether definitional equality in `ir.py` trees can be safely merged with propositional equality under proof irrelevance for `Prop`; the `no_partition_append_decoder` obstruction and whether `combine_normalizeColumn` should be preserved.
- **Defer pending evidence:** corpus-scale claims about the 190,773 Math files; C0 subtree sharing as evidence for C4; the 49.85% storage reduction (not re-run here).
- **Reject:** creating a `normal_forms/` second catalogue; treating `digest_only` as `full_verification`; using `WeightProfile.lean` as an IRNF instance; treating `independent_process` as `independent_implementation`.

## D.9 Claim classification

- The counterexample in D.4 (merging `2` and `4` under `N(x) = x mod 2` is invalid when `q(x) = x`) is **PROVED**: the proof is given in this report. A Lean formalization is unexecuted.
- The recommendation that Aleph should be modified rather than abandoned is **CONJECTURED**: it follows from the packet's distinctions but is not established by any execution or measurement in this report.
- The claim that `bucket_pairs` emission cap does not stop the combinations loop is **CONJECTURED** from reading the packet; this report did not execute the loop.
- The claim that `WeightProfile.lean` is not an IRNF instance is **UNRESOLVED** from this report's standpoint: the packet states it, but this report did not verify the Lean file.
- The packet's reported measurements (939 modules, 544 exported, 45,527 declarations, 49.85% storage reduction, 0 verified equivalences) are **UNRESOLVED** here: they are packet-reported, not measured by this report.
- The claim that `resume_reuse_decision` digest agreement is not reconstruction or equivalence is **CONJECTURED** from the packet's text; not tested here.
- The claim that `omega_engine_normal_forms/` is the catalogue and `normal_forms/` is absent is **CONJECTURED** from the packet's directory listing; not re-checked by this report.

Non-claims: agreement with this prompt is not evidence. References marked unverified are not adopted. The architectural review's reading of `BqnfValidator::evaluate` is not re-executed. No corpus-scale claim about the 190,773 Math files is made.