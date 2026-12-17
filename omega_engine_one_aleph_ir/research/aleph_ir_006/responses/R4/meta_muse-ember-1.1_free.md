## D.1 Executive conclusion

A failed compression can produce a useful mathematical distinction, but only when the failure is recorded as an obstruction witness, not counted as compression.

The witness shape is

$$N(x)=N(y)\quad\text{while}\quad q(x)\ne q(y)$$

for a stated normalisation $N$ and a stated protected distinction $q$. Such a pair proves that $N$ cannot, by itself, support a decoder reconstructing both $x$ and $y$. It does not by itself prove that $q$ is a new parameter, a new operation, a new invariant, or merely evidence that $N$ was the wrong representation. That classification requires additional structure: whether $q$ is preserved by the permitted operations, whether it is definable from a refined representation, and whether the refinement is stable under those operations.

The existing Aleph approach should therefore be **continued in its separation of storage compression from mathematical equivalence, and experimentally challenged in its candidate discovery**: `pack_records`/`unpack_records` round-trip is not `verified_pairs`, digest agreement is not reconstruction, kernel replay, or mathematical equivalence, and the emission cap in `bucket_pairs` does not bound the `itertools.combinations` enumeration at `detect.py` line 631. The missing piece is an obstruction layer that, given a collision under $N$, records the distinguishing $q$, the decoder kind that fails, and the permitted operation under which the failure appears.

No conclusion here supports a corpus-scale claim about the 190,773 Math files, a generating system for the 45,527 declarations, or minimality of any refinement from finite examples.

## D.2 Established research

All references below are marked **unverified** in the sense required by the packet: they are named from memory as starting points, not opened in this call. No reference is used as evidence for a claim about the Aleph corpus.

1. **Abstract interpretation** — Patrick Cousot and Radhia Cousot, 1977, “Abstract Interpretation: A Unified Lattice Model for Static Analysis of Programs by Construction or Approximation of Fixpoints,” *POPL*. DOI: 10.1145/359576.359585. **Unverified.**
   Matters here because $N$ is an abstraction and $q$ is a property that may or may not be preserved. Abstract interpretation already supplies the language of abstraction, concretisation, soundness, and precision loss. An $N$-collision with $q(x)\ne q(y)$ is a precision failure for $q$, not automatically a new concrete parameter.

2. **Counterexample-guided abstraction refinement (CEGAR)** — Edmund M. Clarke, Orna Grumberg, Somesh Jha, Yuan Lu, and Helmut Veith, 2000, “Counterexample-Guided Abstraction Refinement,” *CAV*. DOI: 10.1007/10722167_15. **Unverified.**
   Matters here because the obstruction-driven loop — abstract, find a spurious collision, refine using the counterexample — is exactly CEGAR’s shape. Aleph’s contribution, if any, would be the specific $N$, $q$, and permitted operations for Lean declarations, not the loop itself.

3. **Partition refinement / DFA minimisation** — John E. Hopcroft, 1971, “An $n\log n$ Algorithm for Minimizing States in a Finite Automaton,” in *The Theory of Machines and Computations*. DOI: 10.1007/978-3-642-02097-1_8. **Unverified.**
   Matters here because refining a partition until blocks are stable under the permitted operations is the classical form of “add the distinction the operations can see.” The append obstruction in §D.5 is of this kind: a representation stable before append need not be stable after append.

4. **Behavioural equivalence / bisimulation** — Robin Milner, 1989, *Communication and Concurrency*, Prentice Hall; no DOI supplied. **Unverified.**
   Matters here because two objects that $N$ identifies but that behave differently under permitted operations are not behaviourally equivalent. This gives a criterion for “new operation” versus “wrong representation”: if the distinction is visible only through an operation outside the permitted set, it is not yet an obstruction for that system.

5. **Descent / factorisation through a quotient** — standard category-theoretic descent, e.g. Saunders Mac Lane, 1971, *Categories for Work­ing Mathematician*, Springer; no DOI supplied. **Unverified.**
   Matters here because the packet’s `Descends`, `Adequate`, `quotientStep`, and `adequate_iff_quotient` in `0.2.3.1.1.TransformationDescent.lean` are about when a map factors through $p$, and when the induced map is an endomorphism of `Image p`. Replacing `Descends` by `adequate_iff_quotient` changes the statement; descent language must not be used to blur total, realised-image, and quotient decoders.

6. **Anti-unification** — Gordon D. Plotkin, 1970, “A Note on Inductive Generalization,” *Machine Intelligence 5*. No DOI supplied. **Unverified.**
   Matters here because `anti_unify` in `generalize.py` produces a least general generalisation for a pair of terms. That is a candidate generator $G[\sigma]$, not a proof that the resulting law pattern satisfies a normal-form contract, and not evidence for $T_i=F[\theta_i]$ as distinct from $P_i=G[\sigma_i]$.

The established mathematics already covers: abstraction and precision loss (abstract interpretation), counterexample-driven refinement (CEGAR), stability under operations (partition refinement / bisimulation), and factorisation through quotients (descent). Anything beyond that — in particular, that an Aleph obstruction witness yields a *new* parameter, operation, or invariant in a minimal way — is conjecture until proved for the specific $N$, $q$, and operation set.

## D.3 Comparison against Aleph

**Keep.**

- `pack_records` / `unpack_records` / `verify_archive` in `production.py`: shared-DAG storage compression with exact record reconstruction as the stated check. The packet’s fresh synthetic check (same archive bytes twice, unpack reproduces the input, missing/demo input exits 2) is a check of this function on one synthetic declaration only; it does not confirm the reported 49.85% on 172 declarations.
- `verification_report`: the separation of `byte_integrity`, `record_reconstruction`, `kernel_replay`, and `mathematical_equivalence`, with `digest_only` refusing to count as `full_verification`, and `independent_process` distinguished from `independent_implementation`. This is exactly the discipline an obstruction layer needs.
- `resume_reuse_decision`, `budget_exhausted`, `classify_shards`, `package_ownership`: engineering repairs. `budget_exhausted` is a 6-hour runtime budget from run start, with no calendar deadline; `package_ownership` honestly returns empty package when no lakefile is found, rather than writing “Aleph.”
- `canon_module` / `module_components` / `dependency_fingerprint` in `inventory.py`: module identity that keeps `A.«B.C»` distinct from `A.B.C`, and an invalidation fingerprint that is not a completeness bit.
- `DeclRecord`, `exact_key`, `type_key` in `ir.py`: de Bruijn trees with binder names erased from trees and kept in binder lists. This erasure is a concrete $N$ whose collisions can be studied.

**Missing.**

- No obstruction registry: nothing in the listed interfaces takes a pair $(x,y)$ with $N(x)=N(y)$ and $q(x)\ne q(y)$, records which $q$ distinguishes them, which decoder kind fails, and under which permitted operation the failure is witnessed.
- No decoder-kind tagging in reports. The packet separates total decoders, realised-image decoders, quotient decoders, and conditional decoders; `search` setting `verified_pairs` to 0 is consistent with this, but a report that says only “packed” or “digest matches” does not say which decoder was even attempted.
- No bound on enumeration. `bucket_pairs` takes `max_pairs_per_bucket`, but at line 631 a bucket walks `itertools.combinations` of its records; the cap bounds emission, not the loop. An obstruction search over buckets inherits this cost.

**Would duplicate existing functions.**

- A new “normalise and compare” routine would duplicate `exact_key` / `type_key` unless it states a different $N$ and a different $q$.
- A new “generalise a pair” routine would duplicate `anti_unify` in `generalize.py`.
- A new “same bytes” check would duplicate digest comparison in `classify_shards` and must not be presented as reconstruction or equivalence.
- A new “resume if state looks complete” routine would duplicate `_save_state` / `resume_reuse_decision` discipline: invalid JSON or missing `checkpoint: complete` must not resume.

## D.4 Mathematics

**Definitions.** Fix a carrier $X$, a representation map $N:X\to Y$, a protected distinction $q:X\to Q$, and a set $\mathcal{O}$ of permitted operations on $X$ (with corresponding operations on $Y$ where claimed).

- *Obstruction witness:* a pair $x,y\in X$ with $N(x)=N(y)$ and $q(x)\ne q(y)$.
- *Total decoder:* $D:Y\to X$ defined on all of $Y$ with $D(N(x))=x$ for all $x\in X$.
- *Realised-image decoder:* $D$ defined only on $\mathrm{Image}(N)\subseteq Y$, with $D(N(x))=x$ for all $x$.
- *Quotient decoder:* in the packet’s setting, a map on `Image p` such as `quotientStep`, an endomorphism of `Image p`, arising when `Descends` holds for $p$ and $p\circ t$. It is not a total decoder on $Y$, and it is not the same statement as `Descends` itself.
- *Conditional decoder:* $D$ defined only under a predicate $C(x)$, reconstructing $x$ when $C(x)$ holds.
- *Refinement:* $N'(x)=(N(x),r(x))$ for some $r:X\to R$. $N'$ separates the witness pair iff $r(x)\ne r(y)$.
- *Stability:* $N'$ is stable under $\mathcal{O}$ if, for every operation $op\in\mathcal{O}$ and every $x,y$ with $N'(x)=N'(y)$, the results are again identified by $N'$ whenever the operation is claimed to descend to $Y$.

**Theorem (proved here).** If $N(x)=N(y)$ and $x\ne y$, then no total decoder and no realised-image decoder reconstructs both $x$ and $y$.

*Proof.* Suppose $D$ is defined at least on $\mathrm{Image}(N)$ and $D(N(x))=x$, $D(N(y))=y$. Since $N(x)=N(y)$, $D(N(x))=D(N(y))$, so $x=y$, contradiction. ∎

This is the whole content of “$N$ erases a distinction a decoder needs.” It says nothing about whether $q$ is a new parameter, operation, or invariant.

**Classification criterion (conjectural as a general method, definitional as stated).** Given a witness $(x,y)$:

1. If $q$ is definable from $x$ alone and stable under $\mathcal{O}$, and $N'(x)=(N(x),q(x))$ is stable under $\mathcal{O}$, then $q$ is a candidate *new parameter* of the representation.
2. If $x$ and $y$ are identified by $N$ but distinguished by some $op\in\mathcal{O}$ — i.e. $N(op(x))\ne N(op(y))$ or $q(op(x))\ne q(op(y))$ in a way that matters — then the failure is an *operational* obstruction: $N$ does not descend under $op$. This is the append pattern of §D.5.
3. If $q$ is preserved by all of $\mathcal{O}$ and is not definable from $N(x)$, $q$ is a candidate *new invariant*.
4. If the distinction depends on structure outside the carrier or outside $\mathcal{O}$ — e.g. identifying two different carriers — then the correct conclusion is that $N$ (or the identification) was the wrong representation, not that a parameter was discovered.

Finite examples do not give general minimality: a refinement separating finitely many witnesses need not be the coarsest stable refinement, and need not be stable under operations not yet tested.

**Common description of local difference, residual, and lift (Experiment C, on paper).** The packet describes the Primitive Difference Normal Form (`nf.derivation.pdnf`, `theory_status: established`, `contract_status: draft`, `verification_status: executable`) as excluding an asserted difference that carries no witness or no consequence. A common schema that does not erase orientation or carrier is:

- *Local difference:* a pair $(a,b)$ in a stated carrier $X$, with orientation retained: $a-b$ and $b-a$ are different data unless a stated symmetry identifies them.
- *Residual:* what remains after a stated generator is applied, $x = G[\sigma]$ with residual $r$ such that $x$ is recoverable from $(G,\sigma,r)$ — or a proof that it is not.
- *Lift:* a map from the quotient/image back to $X$, which exists only under the decoder kind stated (total, realised-image, quotient, or conditional).

What is shared: each notion is a statement about a map between stated carriers, with a stated reconstruction obligation. What cannot be erased: the carrier (cf. `FiniteCochain` vs `CyclePeriod` in §D.6), the orientation of a difference, and the decoder kind. The integer-triangle material is used here only as the notes describe it; no formula from it was executed in this response.

**Formulas not executed.** The theorem above is proved, not executed. No Lean file was recompiled, no corpus was read, and no Rust checker was run in this call. Statements about `BqnfValidator::evaluate` returning `Unsupported` for MAX and MIN are the architectural review’s reading, as the packet states.

## D.5 Positive example

**Append obstruction forcing a refinement.** The packet cites `0.8.1.0.8.PartitionAppendObstruction.lean`, containing the append obstruction and `no_partition_append_decoder`, and the compression-experiments note’s refusal to treat this as a reason to delete `combine_normalizeColumn` (and refusal of the converse).

Read through §D.4: let $N$ be the normalisation that `combine_normalizeColumn` computes, let $\mathcal{O}$ include append, and let $q$ be the behaviour of a partition under append. The obstruction says there are partitions $x,y$ with $N(x)=N(y)$ whose appends are not identified by $N$ — equivalently, no decoder on the $N$-image can predict the appended normal form. By the theorem in §D.4, this is not a defect in the decoder; it is a proof that $N$ is not stable under append.

The useful output is a refinement obligation: $N'(x)=(N(x),r(x))$ where $r$ records whatever append-relevant state $N$ erased, chosen so that $N'$ is stable under append. Whether $r$ is a new parameter, a new operation, or evidence that $N$ was the wrong representation depends on whether $r$ is definable and stable — which is a further mathematical question about that specific $r$, not settled by the existence of the witness. This is the positive pattern: the failed compression produces a precise, checkable refinement problem instead of a vague claim of “incompressibility.”

A second, smaller positive pattern in the packet: `WeightProfile.lean` states `SameProfile` by cross-multiplication, without division. That preserves the ratio distinction $q$ while erasing the common scale — a deliberate, stated erasure. The packet is explicit that this file does **not** state a gcd-1 primitive representative and is **not** an IRNF instance, even though IRNF’s protected skeleton lists carrier, primitive weights, total mass, and gcd factor. The lesson is the same: a name match (`WeightProfile` ≈ IRNF) is not contract satisfaction, and the erased structure (arbitrary positive scalar multiples, floating-point approximations) must be stated, not assumed away.

## D.6 Negative example

**Identifying `FiniteCochain` with `CyclePeriod.C1`.** The packet states that `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`, that it does not mention `FiniteCochain`, and that identifying those carriers is refused by the compression-experiments note.

The failing assumption is carrier identity: that because two constructions both involve finite sums/periods, they live in the same carrier $X$ and may share an $N$. Under §D.4’s criterion (case 4), a “witness” produced by identifying `FiniteCochain` with `CyclePeriod` is not an obstruction inside one system; it is a type error between systems. Treating it as a discovered parameter would manufacture mathematics from a misidentification.

Related negative pattern from the packet: empty source versus a total decoder is a separate witness from `empty_source_no_factors`. Conflating them assumes that “no factors” and “no source” are the same distinction. They are not, and the conflation would erase exactly the orientation/carrier information §D.4 requires keeping.

## D.7 Bounded experiment

**Status:** proposed on paper. Not run. No execution is claimed.

**Inputs.** A small, fixed set of `DeclRecord`s from existing test fixtures (e.g. the fixtures used by `tests/test_ball_production.py` and `tests/test_production_defects.py` at the pinned revision), plus the append-obstruction declarations named in the packet as a mathematical input, not as corpus data. No Math files; no estate re-run.

**Algorithm.**

1. Fix $N$ explicitly as one of `exact_key` or `type_key` from `ir.py` (state which; do not use both interchangeably).
2. Fix $q$ explicitly, e.g. “kernel-replayable definitional equality to a stated target” or, for the append case, “behaviour under append as stated in `no_partition_append_decoder`.”
3. Enumerate candidate pairs with `bucket_pairs`, but with an *enumeration* bound added in the experiment harness: stop after a stated number of `combinations` examined, not merely after a stated number emitted. Record both numbers.
4. For each pair with $N(x)=N(y)$, evaluate $q$; record witnesses $(x,y,q(x),q(y))$ with decoder kind attempted (total / realised-image / quotient / conditional).
5. For each witness, test stability: apply the permitted operation (append, in the mathematical case) and record whether $N$ descends.

**Expected outputs.** A table of witnesses classified by §D.4 cases 1–4, with `verified_pairs` remaining 0 unless `verification_report` returns `full_verification` with all four checks true. Digest-only results are reported as `digest_only`, never as equivalence.

**How to check.** Re-run `unpack_records` on any packed archive and compare canonical records; require `record_reconstruction`, `kernel_replay`, and `mathematical_equivalence` all true before using the word “verified.” Cross-check witness classification against the Lean statements cited (`no_partition_append_decoder`, `Descends` vs `adequate_iff_quotient`) by reading, not by name-matching.

**Success.** At least one witness is classified with a stated $q$, stated $\mathcal{O}$, and a refinement $N'$ that is stable under $\mathcal{O}$ on the tested finite set — reported as finite evidence only, with minimality explicitly not claimed.

**Failure.** No witnesses found within the bound; or $q$ is undecidable/unavailable for the fixtures; or enumeration cost exceeds the bound before any witness is examined. Any of these is a reportable negative result about the experiment, not about the corpus.

**Resource bound.** Fixed fixture set; stated cap on combinations examined (not just emitted); 6-hour `budget_exhausted` budget from run start if run under `production.py`; no calendar deadline assumed. If the bucket enumeration bound is hit, the experiment stops and reports the bound hit — it does not silently continue.

## D.8 Recommendations

- **Continue existing implementation** — `pack_records`/`unpack_records` round-trip discipline and `verification_report`’s four-way separation of byte integrity, reconstruction, kernel replay, and mathematical equivalence. This separation is what makes obstruction witnesses meaningful.
- **Repair existing implementation** — bound the `itertools.combinations` enumeration in `bucket_pairs` (line 631), not only emission via `max_pairs_per_bucket`. Until then, any bucket-scale claim is unsupported.
- **Prototype an alternative** — an obstruction-witness registry layered on existing interfaces: input $(N,q,\mathcal{O})$, output classified witnesses with decoder kind. It must call `exact_key`/`type_key` and `anti_unify`, not reimplement them.
- **Investigate a mathematical obstruction** — the append obstruction: characterise the coarsest refinement of the `combine_normalizeColumn` normalisation stable under append, and state whether the added state is a parameter, an operation, or an invariant under §D.4’s criterion. Do not delete `combine_normalizeColumn` on the basis of the obstruction, per the packet’s refusal.
- **Defer pending evidence** — any claim that the 45,527 declarations admit a generating system $B=(G,\Theta,C,R)$ with positive cost delta, that C0 subtree sharing evidences C4 shared laws, or that detected law patterns satisfy a normal-form contract. The packet marks all three conjectural.
- **Reject** — identifying `FiniteCochain` with `CyclePeriod.C1` on the basis of `finSum_eq_period`; treating `WeightProfile.lean` as an IRNF instance; treating digest agreement, independent-process reruns, or Ball round-trip as mathematical equivalence; and treating the reported 49.85% four-module figure as confirmed by the one-synthetic-declaration check.

## D.9 Claim classification

| Claim | Label | Basis |
|---|---|---|
| No total or realised-image decoder reconstructs both members of a pair with $N(x)=N(y)$, $x\ne y$ | **PROVED** | Proof given in §D.4. |
| $N(x)=N(y)$ with $q(x)\ne q(y)$ is an obstruction witness, not a successful compression | **PROVED** (definitional, given the definitions in §D.4) | Follows from the theorem; the terminology is stipulated, not measured. |
| The append obstruction forces a refinement stable under append, rather than deletion of `combine_normalizeColumn` | **SUPPORTED** | Packet’s statement of `no_partition_append_decoder` and the note’s refusal; not re-proved here. |
| `FiniteCochain` and `CyclePeriod.C1` must not be identified via `finSum_eq_period` | **SUPPORTED** | Packet’s statement that `finSum_eq_period` does not mention `FiniteCochain` and identification is refused. |
| `WeightProfile.lean`’s `SameProfile` is not an IRNF instance and states no gcd-1 representative | **SUPPORTED** | Packet’s explicit statement; file not re-read here. |
| `bucket_pairs`’ cap bounds emission, not the `combinations` enumeration at line 631 | **SUPPORTED** | Packet’s citation of the architectural review; code not re-executed here. |
| Ball round-trip on one synthetic declaration; digest-only refusal | **CHECKED** — by the packet’s reported fresh check, **not** by this response | This response performed no execution. The packet reports the check; it does not confirm 49.85%. |
| Reported baseline figures (939/544/237/158 modules; 45,527 declarations; ~1.48 GB; 0 verified equivalences; 49.85% on 172 declarations) | **MEASURED** — by the PR 1390 baseline as preserved in the packet, **not** re-measured here | This response made no measurement. |
| A given Aleph witness yields a new parameter / operation / invariant (rather than a wrong representation) | **CONJECTURED** in general; **UNRESOLVED** for any specific Aleph pair | Criterion stated in §D.4; no specific instance proved here. |
| Minimality of any refinement from finite witnesses | **REFUTED** as a general inference | Finite separation does not imply coarsest stable refinement; stated in §D.4. |
| Corpus-scale claims about the 190,773 Math files; generating system for the 45,527 declarations; C0 sharing as evidence for C4 | **UNRESOLVED** | Packet marks these conjectural / out of scope. |

**Non-claims.** This response does not claim: that any experiment in §D.7 was run; that the 49.85% figure was confirmed; that any Lean declaration was re-proved; that any Rust checker was executed; that `Descends` and `adequate_iff_quotient` are interchangeable; that a total decoder is a quotient decoder; that independent process implies independent implementation; or that finite obstruction witnesses give general minimality. Agreement with the assignment prompt is not evidence for any of the above.