## D.1 Executive conclusion

The strongest open claim—that the mathematics in these files can be expressed by a substantially smaller set of generators, laws, and normal forms rather than only by a smaller encoding of Lean terms—is unsubstantiated. The existing Aleph approach should be **continued as engineering**, **modified as research**, and the specific inference from the 49.85% Ball storage figure to C4 or to a generating system `B` should be **abandoned**.

The 49.85% figure (567,793 raw bytes → 284,716 packed bytes for 172 declarations) is a syntactic DAG/string-table packing produced by `pack_records` and verified only by `unpack_records` round-trip. `search` sets `verified_pairs` to 0. A packed archive can round-trip records and still have no mathematical equivalence. Therefore storage reduction is not discovery, and `pack_records` is not a compression of mathematical content.

The confusions the packet warns about are present in the current narrative: equivalence is treated as identity (`N(x)=N(y)` is taken to mean the declarations are the same), classification is treated as reconstruction (`classify_shards` and `package_ownership` are administrative, not mathematical), storage reduction is treated as discovery, a finite synthetic check is treated as an unrestricted theorem, and a local digest is treated as a global authorization (`digest_only` is not `full_verification`).

Recommendation in one sentence: keep the packing and operational repairs, stop using `pack_records` output as evidence for mathematical compression, and separate the syntactic pipeline from any claim about generators, laws, or normal forms.

## D.2 Established research

Each item below is marked **unverified** because I did not open the reference in this call.

1. **Willsey et al., “egg: Fast and Extensible Equality Saturation,” PLDI 2021.** arXiv:2004.03382 (unverified).  
   Matters here: e-graphs share subterm structure and saturate equalities, but saturation is not compression, does not produce normal-form contracts, and gives no cost delta. It is a starting point for C4-like sharing, not evidence for it.

2. **Kutsia, Levy, Villaret, “Higher-Order Anti-Unification.”** (unverified)  
   Matters here: `anti_unify` in `generalize.py` computes syntactic generalizations. Anti-unification does not decide mathematical equivalence and does not produce laws or normal forms.

3. **Ellis et al., “DreamCoder: Bootstrapping and Generalizing Domain-Specific Languages” / library learning.** (unverified)  
   Matters here: library learning compresses by inventing abstractions under an explicit cost model. Aleph has no measured cost delta and no abstraction-invention loop, so it has not demonstrated the claimed generator system `B = (G, Theta, C, R)`.

4. **Rissanen, “Modeling by Shortest Data Description,” Automatica 1978.** (unverified)  
   Matters here: minimum description length requires `size(B) + size(residuals) < size(data)`. Aleph reports packed bytes but not the size of a generator plus substitutions, so it has not verified the positive cost delta condition.

5. **Yang et al., “LeanDojo: Theorem Proving with Retrieval and Interfaces.”** arXiv:2306.15576 (unverified).  
   Matters here: shows Lean corpus extraction is feasible, but does not establish that Lean proofs admit a smaller generative representation.

6. **Paige & Tarjan, “Three Partition Refinement Algorithms,” SIAM J. Comput. 1987.** DOI 10.1137/0216022 (unverified).  
   Matters here: partition refinement can find behavioral equivalences, but equivalence of elaborated dependent-type terms is not decidable by the operations in `production.py` (see D.4).

## D.3 Comparison against Aleph

**Keep (engineering sound):**
- `canon_module`, `module_components`, `dependency_fingerprint` in `inventory.py`: package identity and invalidation fingerprinting.
- `DeclRecord`, `exact_key`, `type_key` in `ir.py`: structural record with de Bruijn trees and binder lists.
- `bucket_pairs` in `detect.py`: candidate-pair emission, provided the documentation states the cap bounds emission, not the combinations loop.
- `anti_unify` in `generalize.py`: syntactic generalization over type/body trees.
- `pack_records`, `unpack_records` in `production.py`: archival packing with raw/packed/dictionary bytes.
- `budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards` in `production.py`: operational controls.

**Missing:**
- No total decoder `Decode(B, i)` mapping a generator system back to declaration `i`.
- No cost-delta measurement: `size(B) + sum |theta_i| + sum |residuals|` vs `sum |P_i|`.
- No normal-form contract evaluator: `BqnfValidator::evaluate` returns `Unsupported` for MAX/MIN; IRNF verification status is `absent`; PDNF is `draft`/`executable` only.
- No kernel replay implementation; `mathematical_equivalence` is always false in `search` (`verified_pairs = 0`).
- No independent implementation; `independent_process` is not `independent_implementation`.
- No carrier-distinction check: `finSum_eq_period` vs `FiniteCochain` is refused by the note but not enforced in `detect.py` or `generalize.py`.

**Duplicate (do not build a second copy):**
- `pack_records` duplicates generic DAG + string-table compression; it is not novel mathematical compression.
- `bucket_pairs` duplicates pairwise candidate generation; the `max_pairs_per_bucket` cap does not bound the `itertools.combinations` loop (per `ALEPH_IR_004_ARCHITECTURAL_REVIEW.md`).
- `verification_report` duplicates the digest-only vs full-verification distinction without implementing kernel replay or independent implementation.

## D.4 Mathematics

**Definitions (unexecuted).**  
Let declarations be terms in a dependently typed lambda calculus with de Bruijn variables, as stored in `DeclRecord`. A generating system is `B = (G, Theta, C, R)` where `G` is a generator, `Theta = (theta_i)` typed substitutions, `C` is a cost function, and `R` residuals. The compression claim is:

`Decode(B, i)` equivalent to declaration `i`, with positive cost delta  
`size(B) + Σ_i size(theta_i) + Σ_i size(R_i) < Σ_i size(P_i)`.

A normal form `N` is sound for a predicate `q` only if  
`N(x) = N(y) ⇒ q(x) = q(y)`.

**Counterexample (proof given; formula unexecuted).**  
From `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean`, `SameProfile` is stated by cross-multiplication without division:

`SameProfile((a,b), (c,d)) ⇔ a·d = b·c`.

Let `N` erase scalar multiples (equivalently, take the cross-multiplication equivalence class). Take `x = (2,4)` and `y = (1,2)`.

- `2·2 = 4·1`, so `SameProfile(x, y)` holds and `N(x) = N(y)`.
- Let `q` be total mass: `q(x) = 2+4 = 6`, `q(y) = 1+2 = 3`. Also `gcd(x) = 2`, `gcd(y) = 1`.

Therefore `N(x) = N(y)` while `q(x) ≠ q(y)`. The pair `(x, y)` is an obstruction witness, not a successful compression. This matches distinction 3 in the packet: `N` erases a distinction `q` still needs. Because `WeightProfile.lean` does not state a gcd-1 primitive representative, it is not an IRNF instance; a name match on `SameProfile` is not contract satisfaction.

**Undecidability (proof sketch given; unexecuted).**  
For elaborated Lean terms in a dependent type theory with general recursion, deciding mathematical equivalence (kernel replay) is undecidable: encode the halting problem into a type equality by making a type depend on whether a Turing machine halts. Consequently `verification_report` cannot return `mathematical_equivalence = true` by a decidable local procedure for all inputs. The packet’s `verified_pairs = 0` is consistent with this limit, not evidence that no equivalences exist.

## D.5 Positive example

Use declarations named in the packet. `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean` states `Descends`, `Adequate`, `quotientStep`, and `adequate_iff_quotient`. `Descends` is `Factors` of `p` and `p ∘ t`; `quotientStep` is an endomorphism of `Image p`.

This is a positive example because a law-like relationship is already stated in the corpus: a generator could map instances of `Descends` to `quotientStep` plus a residual proving `Adequate`. The task is detection and verification of that stated law, not invention of a new one. `anti_unify` could generalize the shared shape of `Descends` records, and a verifier could check the `adequate_iff_quotient` side condition. This fits the packet’s distinction 1 (`P_i = G[sigma_i]`: proof-term compression, if every `P_i` reconstructs) and is distinct from distinction 2 (many theorems as instances of one law).

## D.6 Negative example

Counterexample: `finSum_eq_period` (from `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean`) equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`. It does not mention `FiniteCochain`.

If `bucket_pairs` groups `finSum_eq_period` with a `FiniteCochain` declaration because their de Bruijn type trees share structure (e.g., pi types over naturals and a summation), `anti_unify` may emit a generator `G` and substitution `theta` such that `G[theta]` syntactically resembles both. But `Decode` cannot reconstruct the `FiniteCochain` theorem because the carrier distinction is erased.

**Assumption that fails:** “Structural IR equivalence (shared expression structure after binder-name erasure) implies Equivalence IR equivalence.” This is the Structural-to-Equivalence inference. It fails because `finSum_eq_period` is about `CyclePeriod.C1`, not `FiniteCochain`. The pair is an obstruction witness, not successful compression.

Related: `no_partition_append_decoder` from `fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean` is an obstruction witness; using it to delete `combine_normalizeColumn` is refused by the note, and the converse is also refused. Compressing it away destroys a distinction a protected question still needs.

## D.7 Bounded experiment

**Inputs:** the 172-declaration Ball archive (or a synthetic subset of 20 declarations including `SameProfile` and `Descends`).

**Algorithm:**
1. Load `DeclRecord`s; compute raw bytes via `pack_records`.
2. Run `bucket_pairs` with `max_pairs_per_bucket = 100` (cap bounds emission only).
3. For each emitted pair, run `anti_unify` on type trees and body trees.
4. For each anti-unification result, compute candidate generator size and substitution size; compute cost delta  
   `raw_bytes − (packed_bytes + generator_size + Σ substitution_sizes)`.
5. For the top 5 candidates by cost delta, run `unpack_records` and check record reconstruction. Attempt kernel replay if available; otherwise record `mathematical_equivalence = false`.

**Expected outputs:** storage reduction may be near 50%, but cost delta is expected to be ≤ 0 because generator + substitution overhead exceeds DAG sharing for 172 records. `verified_pairs` expected to remain 0.

**How to check:** success requires both `cost_delta > 0` and at least one `mathematical_equivalence = true`. Failure is either condition false.

**Resource bound:** `budget_exhausted` with `DEFAULT_RUNTIME_BUDGET_S` (6 hours from run start); pair enumeration capped at 10,000; memory bounded (e.g., 8 GB). I did not run this experiment.

## D.8 Recommendations

- **continue existing implementation:** `pack_records`/`unpack_records` as archival packing; `budget_exhausted`, `resume_reuse_decision`, `classify_shards`, `package_ownership` as operational repairs.
- **repair existing implementation:** `verification_report` must implement kernel replay and independent implementation before `full_verification` is set true; `bucket_pairs` documentation must state the cap bounds emission, not the combinations loop; `package_ownership` must log an empty package as honest absence, not treat it as Aleph.
- **prototype an alternative:** e-graph equality saturation over `DeclRecord` type trees, separate from `production.py`, to test C4 and measure cost delta including generator size.
- **investigate a mathematical obstruction:** the gap between `SameProfile` cross-multiplication and IRNF’s gcd-1 primitive representative; the `no_partition_append_decoder` obstruction; whether `finSum_eq_period` and `FiniteCochain` can be safely identified.
- **defer pending evidence:** the C4 claim; the existence of generating system `B` for 45,527 declarations; any claim about the 190,773 Math files.
- **reject:** the inference that 49.85% Ball storage reduction is C4 or mathematical compression; the inference that `digest_only` is full verification; the inference that the `bucket_pairs` cap bounds the combinations loop.

## D.9 Claim classification

**PROVED (proof given in this response):**
- Cross-multiplication counterexample: `SameProfile((2,4),(1,2))` holds, `N(2,4) = N(1,2)` under scalar-erasing normal form, but total mass differs (6 vs 3) and gcd differs (2 vs 1). Therefore `N(x)=N(y)` does not imply `q(x)=q(y)`.
- Undecidability of general mathematical equivalence for elaborated dependent-type terms (proof sketch in D.4).

**CHECKED:** none. I performed no execution in this call.

**MEASURED:** none. I made no measurement in this call.

**SUPPORTED:** the packet’s operational repairs (`budget_exhausted`, `resume_reuse_decision`, `classify_shards`, `package_ownership`) are supported by the document text as engineering repairs, not as theorems.

**CONJECTURED:** existence of a generating system `B = (G, Theta, C, R)` with `Decode(B, i)` equivalent to declaration `i` and positive cost delta for the 45,527 declarations; C0 subtree sharing as evidence for C4; positive cost delta in any Ball-scale experiment.

**UNRESOLVED:** whether PDNF, IRNF, or BQNF contracts are satisfiable at corpus scale; whether `anti_unify` yields laws rather than syntactic generalizations; whether the 190,773 Math files contain a smaller generating system.

**REFUTED:**
- Storage reduction = discovery: refuted by the D.4 counterexample and by `verified_pairs = 0`.
- Digest agreement = reconstruction / full verification: refuted by the packet’s own `verification_report` logic (`digest_only` is byte integrity without the other three checks).
- `bucket_pairs` cap bounds the combinations loop: refuted by `ALEPH_IR_004_ARCHITECTURAL_REVIEW.md` in the packet.
- The 49.85% Ball figure is C4: refuted; it is storage of 172 records, not mathematical compression.

**Non-claims:** `verified_pairs = 0` is not evidence that no mathematical equivalences exist; LeanDojo and `egg` are not adopted by this packet; the 49.85% figure is not re-confirmed by this review.