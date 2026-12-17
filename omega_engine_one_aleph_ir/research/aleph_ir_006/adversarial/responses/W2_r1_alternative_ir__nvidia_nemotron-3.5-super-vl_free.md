## D.1 Executive conclusion

Continue the existing Aleph implementation as a structured record and packing pipeline (C0 storage), and do **not** treat it as a complete mathematical-discovery IR. Ultra’s “prototype an alternative IR” is a **different commitment** from Muse’s “keep the views separate on paper”: Ultra proposes building a separate artifact that keeps operations and laws separate from proof-assistant presentation, whereas Muse proposes retaining `DeclRecord`, `canon_module`, dependency fingerprints, and Ball round-trip as C0 storage while maintaining Equivalence, Generative, and Obstruction as research distinctions, not an authorized redesign. Flint’s “continue the current form” already satisfies Muse’s continuation part (faithful `DeclRecord` capture, `canon_module`, dependency fingerprints, Ball round-trip) but does **not** by itself implement Muse’s separation of views, and it does **not** satisfy Ultra’s prototype commitment at all. The commitment that would be hard to reverse is authorizing a second IR / redesign: it would duplicate `DeclRecord`, `pack_records`/`unpack_records`, `canon_module`, `module_components`, `dependency_fingerprint`, and `anti_unify`, fork the pipeline, and create two owners of the same record semantics. No redesign is authorized.

## D.2 Established research

All references below are named in the packet as external starting points; none was opened in this call, so every citation is **unverified**.

- Equality saturation and e-graphs — Tate et al., “Equality Saturation: A New Approach to Optimization,” PLDI 2009; Willsey et al., “egg: Fast and Extensible Equality Saturation,” PLDI 2021. DOI/arXiv: unverified. Why it matters: e-graphs motivate structural sharing and congruence-based packing, which resemble `pack_records` DAG construction and `bucket_pairs` candidate enumeration, but the packet adopts neither.
- Typed anti-unification — Plotkin, 1970; Reynolds, 1969. DOI/arXiv: unverified. Why it matters: `generalize.anti_unify` is the existing anti-unification point in the pipeline; a new IR would duplicate this function rather than replace it.
- Minimum description length — Rissanen, 1978. DOI/arXiv: unverified. Why it matters: the conjectured generating system `B = (G, Theta, C, R)` with positive cost delta is an MDL-style claim; it is not established by the measurements in the packet.
- LeanDojo — named in the packet as a name to investigate. DOI/arXiv: unverified. Why it matters: it is an external starting point for Lean proof corpora, not adopted here; Math ingestion is out of scope for this campaign.

## D.3 Comparison against Aleph

**Keep** (existing functions to preserve):
- `DeclRecord`, `exact_key`, `type_key` in `ir.py` — the structured record and de Bruijn tree representation.
- `canon_module`, `module_components`, `dependency_fingerprint` in `inventory.py` — module identity and invalidation fingerprint.
- `bucket_pairs` in `detect.py` — candidate-pair emission, with the understanding that `max_pairs_per_bucket` caps emission, not the `itertools.combinations` loop.
- `anti_unify` in `generalize.py` — the existing typed anti-unification entry point.
- `pack_records`, `unpack_records`, `verify_archive` in `production.py` — Ball normal form round-trip (`AlephIR.BallNormalForm`).
- `budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards` in `production.py` — runtime budget, resume gating, verification reporting, package ownership, and shard classification.
- `ball.py` and entry `fm/aleph_ir/ballc.py` calling `aleph_ir.ball.main`.

**Missing** (not present or not established at this revision):
- First-class Equivalence IR, Generative IR, and Obstruction IR modules; the six views exist as research distinctions, not as software components.
- Normal-form contract enforcement for PDNF (`nf.derivation.pdnf`), IRNF (`nf.derivation.irnf`), or BQNF (`nf.change.bqnf`); `omega_engine_normal_forms/` is not present at this revision, only `omega_engine_normal_forms/`.
- Kernel replay and mathematical-equivalence checks; `search` sets `verified_pairs` to 0, and digest-only is explicitly not full verification.
- Independent implementation; an independent OS process running the same verifier is not an independent verifier.
- Evidence for C4 (shared laws and normal forms) or for a generating system `B` over the 45,527 declarations.

**Would duplicate an existing function** (do not build):
- A second IR structure or record type would duplicate `DeclRecord` and `pack_records`/`unpack_records`.
- A new module fingerprint or invalidation digest would duplicate `canon_module` / `dependency_fingerprint`.
- A new anti-unifier would duplicate `anti_unify`.
- A new pair enumerator with a cap would duplicate `bucket_pairs`.

## D.4 Mathematics

No code was executed in this call; every formula below is **not executed**.

Definitions (not executed):
- Let `erase(t)` remove binder names from a term tree while retaining de Bruijn indices, sorts, constants, application, lambda, pi, let, nat, string, and projection.
- Let `N(t) = hash(erase(t))` be the structural normal form after binder-name erasure.
- Let `q(t)` be a binder-name-sensitive query, e.g. “the outermost binder is named `x`.”

Formula not executed (obstruction witness):
```
N(λx.x) = N(λy.y)      but      q(λx.x) ≠ q(λy.y)
```
This is the pattern `N(x) = N(y)` while `q(x) ≠ q(y)`: `N` erases a distinction `q` still needs, so the pair is an obstruction witness, not a successful compression.

Theorem statement not executed (losslessness at record level only):
```
For all canonical record lists rs,
  unpack_records(pack_records(rs)) = rs
```
This would establish Ball round-trip record reconstruction. It does **not** establish mathematical equivalence, kernel replay, or any normal-form contract.

Counterexample not executed (carrier mismatch):
- `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1` and does not mention `FiniteCochain`. Identifying those carriers is refused by the compression-experiments note. The failed assumption is: equal normal form implies the same carrier.

Counterexample not executed (decoder confusion):
- `Descends` is `Factors` of `p` and `p ∘ t`; `quotientStep` is an endomorphism of `Image p`. A total decoder is not a quotient decoder. The failed assumption is: `Descends` implies `adequate_iff_quotient`; the packet states that is a different statement.

Executed formula: none. No execution was performed in this call.

## D.5 Positive example

Use `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean`: `SameProfile` is stated by cross-multiplication without division, so pairs `(a,b)` and `(c,d)` denote the same profile when `a*d = c*b`. This is a decidable structural equality on profiles and is a positive candidate for sharing one DAG node inside `pack_records`. It is **not** an IRNF instance: the packet notes that `WeightProfile.lean` does not state a gcd-1 primitive representative, and a name match is not contract satisfaction.

## D.6 Negative example

Obstruction: binder erasure. `N(λx.x) = N(λy.y)` after `DeclRecord` tree construction erases binder names, while a query `q` that inspects binder lists distinguishes them. The assumption that fails is: structural equality after binder-name erasure is sufficient for equivalence. That pair is an obstruction witness, not a successful compression, and it must not be fed to `pack_records` as if it were a law instance `T_i = F[theta_i]`.

## D.7 Bounded experiment

**Inputs:** a synthetic list of 50 `DeclRecord` fixtures in one detect bucket; `max_pairs_per_bucket = 10`; `budget_s = 300`.

**Algorithm:**
1. Call `bucket_pairs` on the bucket and assert the number of emitted pairs is ≤ 10.
2. For each emitted pair, call `anti_unify` on the two type/body trees.
3. Call `pack_records` on the records, then `unpack_records` on the packed archive, and compare canonical records for equality.
4. Call `verification_report` with `byte_integrity = true` and the other three checks false; assert `full_verification == false` and `verified_pairs == 0`.

**Expected outputs:** pair count ≤ 10; round-trip reconstruction exact; digest-only report with `full_verification` false; no exception.

**How to check:** exit code 0; byte equality between input and unpacked records; `resume_reuse_decision` rejects a state file lacking `checkpoint: complete`.

**Success:** round-trip exact and emission cap respected within the resource bound.

**Failure:** exception, record mismatch, more than 10 pairs emitted, or `verified_pairs != 0`.

**Resource bound:** wall-clock ≤ 300 s (enforced by `budget_exhausted(started_at, now, budget_s=300)`); memory ≤ 2 GiB. This experiment was **not** run; do not claim execution.

## D.8 Recommendations

- **continue existing implementation:** `DeclRecord` capture, `canon_module`, `dependency_fingerprint`, and Ball `pack_records`/`unpack_records` round-trip as C0 storage (Flint and Muse’s shared position).
- **repair existing implementation:** document that `bucket_pairs`’s cap bounds emission, not the combinations loop; keep `verified_pairs = 0` honest; keep Equivalence, Generative, and Obstruction views separate in documentation/module boundaries without merging them into Structural IR.
- **prototype an alternative:** **reject / do not authorize.** Ultra’s proposal would duplicate `DeclRecord`, `pack_records`, `canon_module`, `dependency_fingerprint`, and `anti_unify`, and is the hard-to-reverse commitment.
- **investigate a mathematical obstruction:** IRNF lacks a gcd-1 primitive representative in `WeightProfile.lean`; BQNF’s `BqnfValidator::evaluate` returns `Unsupported` for MAX and MIN; `Descends` vs `adequate_iff_quotient` is a different statement.
- **defer pending evidence:** generating system `B` over 45,527 declarations; corpus-scale claims about 190,773 Math files; the 49.85% storage-reduction figure (not re-run here).
- **reject:** treating Aleph as a complete mathematical-discovery IR; classifying the proof-term-compression / law-discovery conflation as PROVED.

## D.9 Claim classification

- Ultra’s claim that the conflation of proof-term compression with law discovery is PROVED from the six views plus `detect → generalize → pack_records`: **CONJECTURED** (the packet presents the views as research distinctions and the three claims as things to keep apart; no proof is given here).
- Flint’s “continue the current form” satisfies the existing C0 storage role: **SUPPORTED** by the packet’s stated limits and recorded responses.
- Muse’s “keep the views separate on paper” is a research discipline, not a software change: **SUPPORTED** as a distinction, **UNRESOLVED** as an enforced module boundary.
- Ball archive round-trip on one synthetic declaration reproduced the input record: **CONJECTURED** (reported in the packet, not executed in this call).
- 49.85% storage reduction on the four-module Ball account: **UNRESOLVED** for this campaign (PR 1390 baseline, not re-run).
- `verified_pairs = 0` in the production payload: **UNRESOLVED** (reported, not re-measured).
- Shard digest mismatches = 0: **UNRESOLVED** (reported baseline).
- Digest agreement is not reconstruction, kernel replay, or mathematical equivalence: **non-claim** (stated limit in the packet).
- An independent OS process running the same verifier is not an independent implementation: **non-claim** (stated limit).
- Package identity is whatever the lakefile says; absent lakefile leaves the package empty: **non-claim** (stated behavior of `package_ownership`).