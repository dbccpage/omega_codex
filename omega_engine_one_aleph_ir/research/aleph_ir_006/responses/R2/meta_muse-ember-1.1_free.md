## D.1 Executive conclusion

Continue the existing Aleph storage pipeline, but experimentally challenge — and do not yet accept — generative mathematical compression as a claim about the estate.

The Ball account in the packet (172 declarations, 567,793 raw bytes to 284,716 packed bytes, 49.85%) is, by the packet's own account, storage compression of exported records with exact record reconstruction. It is not a generator theorem $P_i=G[\sigma_i]$, not a theorem-family law $T_i=F[\theta_i]$, and not evidence that the 45,527 extracted declarations have a generating system $B=(G,\Theta,C,R)$ with $\mathrm{Decode}(B,i)$ equivalent to $L_i$ and positive cost delta. Verified mathematical equivalences in the estate run were 0, and `search` in the production payload sets `verified_pairs` to 0.

The one respect to modify is the inference from C0 subtree sharing / Ball packing to C4 shared laws. That inference should be abandoned until a named family passes a reconstruction obligation stated in advance, with cost counted including generators, substitutions, adapters, certificates, and residuals. The family proposed below, `SameProfile` from `WeightProfile.lean`, is a suitable bounded test because its equivalence is already stated by cross-multiplication without division, and because the packet explicitly warns that this file does *not* state a gcd-1 primitive representative and is *not* an IRNF instance. A generator for it must therefore be proved, not name-matched to `nf.derivation.irnf`.

## D.2 Established research

All references below are from memory and were not opened in this call; each is marked unverified. No reference is used as evidence for an Aleph-specific claim.

1. **Plotkin, "A Note on Inductive Generalization," 1970; Reynolds, "Transformational Systems and the Algebraic Structure of Atomic Formulas," 1970.** DOI/arXiv: unverified (pre-arXiv; no DOI verified here). *Why it matters:* anti-unification gives a least general generalization for first-order terms under a stated signature. Aleph already has `anti_unify` in `generalize.py`; the relevant question is whether the typed, dependent setting of `DeclRecord` trees preserves Plotkin's properties, which is not automatic.

2. **Willsey et al., "egg: Fast and Flexible Equality Saturation," PLDI 2021.** arXiv:2104.04381 — unverified. *Why it matters:* equality saturation represents many equivalent terms in an e-graph and delays choice of normal form. It is a candidate mechanism for Equivalence IR, but adopting it would be a new implementation, not a consequence of Ball packing.

3. **Rissanen, "Modeling by Shortest Data Description," Automatica 1978.** DOI: 10.1016/0005-1098(78)90005-5 — unverified. *Why it matters:* minimum description length is the principled ancestor of the cost account $\mathrm{Cost}(L)-\mathrm{Cost}(B)$ required here, provided $\mathrm{Cost}(B)$ includes substitutions and residuals, not only generators.

4. **Ellis et al., "DreamCoder: Growing generalizable, interpretable knowledge with wake-sleep Bayesian program synthesis," ICML 2021.** arXiv:2006.08381 — unverified. *Why it matters:* library learning is the closest systems analogue of learning a generator library $G$ from a corpus. Its compression claims are measured against a stated grammar and cost model — the discipline Aleph's generative claim currently lacks.

5. **Léonard, "Compression de preuves" / proof-compression literature generally.** No specific citation verified — unverified. *Why it matters:* proof-term compression $P_i=G[\sigma_i]$ with reconstruction is a distinct claim from theorem-family compression $T_i=F[\theta_i]$. Conflating them is exactly the error the packet warns against in its three-way distinction.

No survey is intended: items 1–4 supply, respectively, a generalization algorithm, an equivalence representation, a cost principle, and a library-learning precedent. None discharges Aleph's reconstruction obligation.

## D.3 Comparison against Aleph

**Keep.** `pack_records` / `unpack_records` / `verify_archive` in `production.py` (Ball normal form `AlephIR.BallNormalForm`): shared DAG, string table, literal encoding, smallest encoding that unpacks to the same canonical records. This is storage compression and should be retained as such. `canon_module` and `dependency_fingerprint` in `inventory.py`: module identity with `A.«B.C»` distinct from `A.B.C`, and an invalidation fingerprint that is not a completeness bit. `DeclRecord` in `ir.py` with de Bruijn trees and binder names erased from trees but kept in binder lists: this is Structural IR, honestly scoped. The production repairs — `budget_exhausted` (6-hour runtime budget, no calendar deadline), `resume_reuse_decision` (all four digests must match), `verification_report` (digest-only is not full verification; independent process is not independent implementation), `package_ownership` (absent lakefile leaves package empty), `classify_shards` (refuses missing or digest-mismatched JSONL) — should be kept; they are engineering repairs, not theorems.

**Missing for a generative claim.** (i) A stated equivalence per family: `verification_report` already distinguishes byte integrity, record reconstruction, kernel replay, and mathematical equivalence, but no family in the packet yet supplies the fourth. (ii) A typed substitution language connecting a generator to instances: `anti_unify` in `generalize.py` produces candidate generalizations, but nothing in the packet shows its outputs are typed substitutions $\theta_i$ with a decoder $R$ and residuals. (iii) A cost ledger: `pack_records` records raw/packed/dictionary bytes, which is a storage ledger, not $\mathrm{Cost}(B)$ including certificates and adapters. (iv) A termination/scaling argument for detection: `bucket_pairs` in `detect.py` walks `itertools.combinations` at line 631 and `max_pairs_per_bucket` bounds emission, not enumeration, per `ALEPH_IR_004_ARCHITECTURAL_REVIEW.md`.

**Would duplicate existing functions.** A new "normalizer" that re-implements DAG sharing would duplicate `pack_records`. A new module-identity scheme would duplicate `canon_module`. A new candidate-pair generator would duplicate `bucket_pairs` in `detect.py`. A new generalization routine would duplicate `anti_unify`. Any proposal below therefore calls these functions and states which obligation they do *not* discharge: `pack_records` does not discharge mathematical equivalence; `anti_unify` does not discharge typed reconstruction; `bucket_pairs` does not discharge enumeration bounds.

**A naming hazard to avoid.** The compression-experiments note records that `Descends` is `Factors` of $p$ and $p\circ t$, while `quotientStep` is an endomorphism of $\mathrm{Image}\ p$, and that replacing `Descends` with `adequate_iff_quotient` (from `0.2.3.1.1.TransformationDescent.lean`) is a different statement. Likewise `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1` and does not mention `FiniteCochain`. A generative proposal must not silently substitute a quotient statement for a fiber statement, or identify carriers the note refuses to identify.

## D.4 Mathematics

Fix a carrier of positive integer weight vectors. This is a proposal on paper; no code below has been executed.

**Definition (family).** Let $n\ge 1$ and let $g\in\mathbb{Z}_{>0}^n$ be primitive, i.e. $\gcd(g_1,\dots,g_n)=1$. For $k\in\mathbb{Z}_{>0}$ let $L_k = k\cdot g \in \mathbb{Z}_{>0}^n$. The family is $\mathcal{L}=\{L_k : k\in K\}$ for a finite index set $K\subset\mathbb{Z}_{>0}$.

**Definition (candidate generator system).** $B=(G,\Theta,C,R)$ where $G=g$ (the generator), $\Theta=K$ (typed substitutions: a positive integer scalar $k$, typed as an element of the carrier's scalar sort, not an arbitrary term), $C$ is the certificate that $\gcd(g)=1$ and $k>0$, and $R(k)=k\cdot g$ is the decoder/residual reconstruction map. The residual is $0$ *relative to this family definition* — which is precisely why the family must be checked against real declarations before any compression is claimed (see D.5, D.7).

**Definition (equivalence).** Two notions must be kept apart:
- *Reconstruction equivalence:* $\mathrm{Decode}(B,k)=L_k$ exactly, as vectors. This is the obligation for generative compression.
- *Profile equivalence:* $\mathrm{SameProfile}(a,b) \iff \forall i,j.\ a_i b_j = a_j b_i$, the cross-multiplication form stated in `WeightProfile.lean` (`0.4.4.0.143.WeightProfile.lean`), without division.

**Theorem (proved here, elementary).** For $a,b\in\mathbb{Z}_{>0}^n$, $\mathrm{SameProfile}(a,b)$ holds iff $a$ and $b$ are positive rational multiples of each other; and if moreover $a=k\cdot g$, $b=\ell\cdot g$ with $g$ primitive and $k,\ell\in\mathbb{Z}_{>0}$, then $\mathrm{SameProfile}(a,b)$ holds, while $a=b$ iff $k=\ell$.

*Proof.* ($\Rightarrow$) Fix $j$. For all $i$, $a_i b_j = a_j b_i$, so $a_i/a_j = b_i/b_j$ in $\mathbb{Q}$ (all entries positive, so division is legitimate in the proof, even though the Lean statement avoids it). Hence $a = (a_j/b_j)\, b$ in $\mathbb{Q}^n$. ($\Leftarrow$) If $a=\lambda b$ with $\lambda\in\mathbb{Q}_{>0}$, then $a_i b_j = \lambda b_i b_j = a_j b_i$. For the last clause: $k\cdot g=\ell\cdot g$ implies, taking any coordinate $g_i>0$, $k=\ell$; conversely $k=\ell$ gives equality. $\square$

**Corollary (obstruction to coarse abstraction).** Let $N(a)$ be the primitive direction of $a$ (divide by $\gcd$). Then $N$ is constant on a `SameProfile` class, but the protected quantities $\gcd(a)$ and total mass $\sum_i a_i$ are not determined by $N(a)$. Hence $N(a)=N(b)$ and $\mathrm{SameProfile}(a,b)$ do not imply $a=b$, and a decoder receiving only $N(a)$ cannot reconstruct $a$. The scalar $\theta=k$ is not optional residual; it is load-bearing.

**Cost account (formula, not executed).**
$$\mathrm{Cost}(B) = \mathrm{Cost}(g) + \sum_{k\in K}\mathrm{Cost}(k) + \mathrm{Cost}(C) + \mathrm{Cost}(R), \qquad \Delta = \sum_{k\in K}\mathrm{Cost}(k\cdot g) - \mathrm{Cost}(B).$$
$\Delta>0$ is a *conjecture to be measured per family*, not a theorem: for small $k$ and large $n$ the expanded form may be cheaper once $C$ and $R$ are charged. No minimality is claimed.

Unexecuted illustrative pseudocode (marked unexecuted, not run):

```python
# UNEXECUTED — on-paper sketch only. Would call anti_unify (generalize.py)
# to propose g, then require exact reconstruction before any cost claim.
def decode(g, k):            # R(k) = k * g
    return tuple(k * x for x in g)
def same_profile(a, b):      # cross-multiplication, no division
    return all(a[i]*b[j] == a[j]*b[i] for i in range(len(a)) for j in range(len(a)))
```

## D.5 Positive example

Take $g=(1,2)$, primitive. Instances: $L_1=(1,2)$, $L_2=(2,4)$, $L_3=(3,6)$. Generator $G=g$; substitutions $\theta_k=k\in\mathbb{Z}_{>0}$; certificate $C$: $\gcd(1,2)=1$; decoder $R(k)=k\cdot g$. Reconstruction is exact by the Theorem in D.4: $R(1)=(1,2)$, $R(2)=(2,4)$, $R(3)=(3,6)$, and `SameProfile` holds pairwise by cross-multiplication, e.g. $1\cdot4=2\cdot2$.

What is preserved: the full vector, hence total mass ($3,6,9$) and gcd factor ($1,2,3$) — because $\theta$ is retained. What the residual is: zero *for this synthetic family*. The honest caveat, per the packet: `WeightProfile.lean` states `SameProfile` by cross-multiplication but does not state a gcd-1 primitive representative and is not an IRNF instance, so the existence of $g$ and $C$ for any actual Aleph declaration family is UNRESOLVED until D.7 is run. The packet's IRNF contract (`nf.derivation.irnf`, `theory_status: established`, `contract_status: draft`, `verification_status: absent`, no bound local evaluator supplied) lists carrier, primitive weights, total mass, and gcd factor as protected skeleton and arbitrary positive scalar multiples as erased structure — consistent with the Corollary, but a name match is not contract satisfaction.

## D.6 Negative example

**Counterexample to the overly coarse abstraction $N$ alone.** Let $a=(2,2)$ and $b=(3,3)$. Then $N(a)=N(b)=(1,1)$ and $\mathrm{SameProfile}(a,b)$ holds ($2\cdot3=2\cdot3$), yet $a\ne b$, $\gcd(a)=2\ne3=\gcd(b)$, and total mass $4\ne6$. So $N(x)=N(y)$ while $q(x)\ne q(y)$ for $q=$ total mass (equivalently gcd factor): this pair is an obstruction witness in the packet's sense (3), not a successful compression. **Assumption that fails:** that profile equivalence (`SameProfile`) is reconstruction equivalence. Dropping $\theta$ destroys decodability; retaining $\theta$ is mandatory, and its cost must be charged in $\mathrm{Cost}(B)$.

A second, packet-recorded obstruction of the same shape: the append obstruction `no_partition_append_decoder` in `0.8.1.0.8.PartitionAppendObstruction.lean` shows a decoder that does not exist for a stated partition-append problem; per the note it is neither a reason to delete `combine_normalizeColumn` nor is the converse licensed. The lesson transfers: absence of a decoder for one abstraction does not refute a different, finer one, and presence of a coarse invariant does not supply a decoder.

## D.7 Bounded experiment

Not run. Proposed for later, within the packet's authority limits (no corpus run is authorized by this packet).

- **Inputs.** (a) The synthetic family of D.5, $n\in\{2,3,5\}$, $K=\{1,\dots,200\}$, as `DeclRecord`-shaped fixtures built in the test harness (not estate data). (b) If and when estate access is separately authorized: declarations whose types/bodies match the `WeightProfile` pattern, selected by `exact_key`/`type_key` (`ir.py`), with `classify_shards` digest checks passing.
- **Algorithm.** (1) Call `anti_unify` (`generalize.py`) on pairs from the family to propose a generator candidate; record whether the output is a primitive vector with a scalar hole. (2) Attempt reconstruction: for each instance, check $\mathrm{Decode}(B,i)=L_i$ exactly (record reconstruction), then kernel replay if a Lean checker is wired up. (3) Compute $\Delta$ from D.4 with $C$ and $R$ charged, using `pack_records` byte counts only as the storage baseline, not as $\mathrm{Cost}(B)$. (4) Run the D.6 pair through any proposed normalizer $N$ and confirm it is flagged as an obstruction (same $N$, different $q$), not emitted as a verified pair. (5) Bound detection cost: instrument `bucket_pairs` (`detect.py`) to count `itertools.combinations` iterations actually performed, not only pairs emitted.
- **Expected outputs.** A table: family, $|K|$, $\mathrm{Cost}(L)$, $\mathrm{Cost}(B)$ itemized, $\Delta$, reconstruction exact yes/no, kernel replay yes/no, mathematical equivalence yes/no (via `verification_report`, expecting `full_verification` false unless all four checks pass).
- **How to check.** Independent re-run of `unpack_records` on the packed archive; `verify_archive`; the existing tests `test_production_defects.py` and `test_ball_production.py` must still pass; digest-only mode must still exit 2 with `full_verification` false.
- **Success.** Exact reconstruction on all family instances, $\Delta>0$ with certificates charged, D.6 pair correctly classified as obstruction, and enumeration count reported. **Failure.** Any instance failing reconstruction, $\Delta\le0$, or the coarse normalizer emitting $(2,2)$/$(3,3)$ as a verified equivalence — each refutes the generative claim for that family/abstraction.
- **Resource bound.** Synthetic only: $\le 1000$ declarations, $\le 10$ minutes wall clock, memory $\le 1$ GB, single process; abort via `budget_exhausted` with an explicit small budget rather than the 6-hour default. No Math corpus (190,773 files) ingestion.

## D.8 Recommendations

1. **Continue existing implementation** — Ball storage pipeline (`pack_records`/`unpack_records`), `canon_module`, `dependency_fingerprint`, and the production repairs in `production.py`. They are sound within their stated scope.
2. **Repair existing implementation** — instrument `bucket_pairs` in `detect.py` to report combinations enumerated, since `max_pairs_per_bucket` bounds emission only. (Repair of observability, not of semantics.)
3. **Prototype an alternative** — the D.7 experiment on the `SameProfile` family, calling `anti_unify` and charging full $\mathrm{Cost}(B)$. Prototype only; no architecture change.
4. **Investigate a mathematical obstruction** — formalize, in Lean, the gcd-1 primitive representative for `SameProfile` classes over $\mathbb{Z}_{>0}^n$ (or prove it false for the actual carrier in `WeightProfile.lean`), since the packet states this is not currently stated there. Also formalize the D.4 Corollary as an obstruction witness schema: $N(x)=N(y)\land q(x)\ne q(y)$.
5. **Defer pending evidence** — any claim that the 45,527 declarations admit $B=(G,\Theta,C,R)$ with $\Delta>0$, and any corpus-scale claim about the 190,773 Math files. Evidence required: D.7 success on a real family plus kernel replay.
6. **Reject** — the inference from Ball storage compression (49.85% on four modules) or C0 subtree sharing to C4 shared laws / theorem-family compression, and any identification of `Descends` with `adequate_iff_quotient` or of `CyclePeriod.C1` with `FiniteCochain`, which the packet's note refuses.

## D.9 Claim classification

- Ball packing round-trips records and the four-module account is 49.85% storage reduction: **UNRESOLVED** here (packet-reported; not re-run in this call; the packet's fresh check was on one synthetic declaration and explicitly does not confirm 49.85%).
- Verified mathematical equivalences in the estate run were 0: **UNRESOLVED** here (packet-reported baseline; not independently measured in this call).
- Theorem in D.4 (`SameProfile` iff positive rational multiple; $k\cdot g=\ell\cdot g\Rightarrow k=\ell$ for $g_i>0$): **PROVED** (proof given in D.4).
- Corollary in D.4 / D.6 counterexample ($(2,2)$ vs $(3,3)$: same primitive direction and `SameProfile`, different gcd and total mass, hence no decoder from $N$ alone): **PROVED** (explicit counterexample; arithmetic shown).
- The claim "profile equivalence implies reconstruction equivalence": **REFUTED** (by the D.6 counterexample).
- Existence of a primitive generator $g$ and certificate $C$ for an actual Aleph `WeightProfile` declaration family: **UNRESOLVED** (packet states `WeightProfile.lean` does not state a gcd-1 representative; no proof given here for the Aleph carrier).
- $\Delta>0$ for the D.5 synthetic family once $C$ and $R$ are charged: **CONJECTURED** (formula stated in D.4; not executed, not measured).
- The 45,527 declarations have a generating system with positive cost delta: **CONJECTURED** (packet lists this as conjectural; no evidence added here).
- C0 subtree sharing is evidence for C4 shared laws: **CONJECTURED** at best; as an inference from Ball packing alone, **REFUTED** as stated (storage compression does not entail a generator theorem — D.1, D.8.6).
- `bucket_pairs` enumeration is bounded by `max_pairs_per_bucket`: **REFUTED** as stated (packet and architectural review: the cap bounds emission, not the `itertools.combinations` loop at `detect.py` line 631).
- IRNF (`nf.derivation.irnf`) is satisfied by `WeightProfile.lean`: **REFUTED** as a name-match claim (packet: the file is not an IRNF instance; contract verification status is absent).
- References in D.2 are accurate as cited: **UNRESOLVED** (all marked unverified; none opened in this call).

**Non-claims.** No minimality of any generator is claimed. No corpus run was performed; no Math files were read; no Lean or Python code in this response was executed (the D.4 snippet is marked unexecuted). No theorem about mathematical compression of the Aleph estate is proved here. The elementary Theorem and Corollary in D.4 concern abstract positive integer vectors only and do not discharge any obligation for `DeclRecord` reconstruction, kernel replay, or mathematical equivalence in Aleph IR.