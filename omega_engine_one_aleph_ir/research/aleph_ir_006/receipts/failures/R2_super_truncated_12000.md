## D.1 Executive conclusion

Central conclusion: the Aleph pipeline currently demonstrates storage compression, not generative mathematical compression. `pack_records`/`unpack_records` round-trip canonical records (packet-reported 49.85% storage reduction on the four-module Ball account), and `search` sets `verified_pairs` to 0, so a packed archive can round-trip records while proving no mathematical equivalence. No function in the tree constructs a generator system `B = (G, Theta, C, R)` with a `Decode(B, i)` obligation, and no cost account including generators, substitutions, adapters, certificates, and residuals exists. Generative compression for Aleph is therefore conjectural.

The existing implementation should be **continued** for its actual scope (storage round-trip, runtime budget, resume digest gating, verification-report hygiene) and **experimentally challenged** in one particular respect: the leap from `pack_records` byte reduction or `bucket_pairs` candidate emission to a theorem-family generator. That leap must not be treated as evidence. A separate generative-IR stage, distinct from `detect.py` pair enumeration, should be prototyped with an explicit reconstruction obligation and cost account before any corpus-scale claim is made. Do not abandon the pipeline; do not claim minimality.

## D.2 Established research

All references below are marked **unverified**: I did not open them in this session, and the packet adopts none of them.

- G. D. Plotkin, “A Note on Inductive Generalization,” *Machine Intelligence* 5, 1970. Basis for typed anti-unification; relevant to `generalize.py`/`anti_unify` and to constructing substitutions `theta_i`. Unverified.
- M. Willsey et al., “egg: Fast and Extensible Equality Saturation,” PLDI 2021 (arXiv identifier not verified). E-graphs/equality saturation as a starting point for shared expression structure and normal-form candidates; not adopted by the packet. Unverified.
- J. Rissanen, “Modeling by Shortest Data Description,” *Automatica* 14(5), 1978. Minimum-description-length framing for `Cost(L) - Cost(B)`; the packet’s cost delta is in this family but is not instantiated. Unverified.
- L. de Moura et al., “The Lean Theorem Prover,” CADE 2015. Kernel IR and definitional-equality checking; relevant to the `kernel_replay` leg of `verification_report` and to what “equivalent” could mean for `Decode(B, i)`. Unverified.
- K. Ellis et al., “DreamCoder: Growing Generalizable, Interpretable Knowledge…” (library learning, circa 2021; identifier not verified). A generating-system analogy for `B = (G, Theta, C, R)`; not adopted by the packet. Unverified.

Why it matters here: these are external starting points only. The packet’s own interfaces (`anti_unify`, `pack_records`, `verification_report`) do not implement any of them, and citing them is not a commitment.

## D.3 Comparison against Aleph

**Keep (do not duplicate):**
- `pack_records` / `unpack_records` in `production.py`: shared DAG, string table, literal encoding, smallest encoding that unpacks to the same canonical records; records raw/packed/dictionary bytes. This is the storage-compression spine.
- `verify_archive`, `budget_exhausted`, `resume_reuse_decision`, `verification_report` in `production.py`: engineering guards. `verification_report` correctly separates `digest_only` (byte integrity) from `full_verification` (all four checks) and states `independent_process` is not `independent_implementation`.
- `bucket_pairs` in `detect.py` with `max_pairs_per_bucket`: emission cap; the architectural review records it bounds emission, not the `itertools.combinations` loop at line 631.
- `anti_unify` in `generalize.py`: the only existing generalization primitive; a candidate source for `G` and `theta_i`.
- `canon_module`, `module_components`, `dependency_fingerprint` in `inventory.py`: package identity and invalidation fingerprint; `closure_status` is completeness, not a digest bit.
- `package_ownership`, `classify_shards` in `production.py`: shard admission; absent lakefile leaves package empty; missing JSONL or `artifact_digest` mismatch is refused.

**Missing:**
- No constructor for `B = (G, Theta, C, R)` and no `Decode(B, i)` function.
- No reconstruction obligation checker tying a decoded record back to a `DeclRecord` (`ir.py`) under a stated equivalence.
- No cost function: `Cost(L)`, `Cost(B)` including generators, substitutions, adapters, certificates, residuals, and `Cost delta`.
- No bound contract evaluator for `omega_engine_normal_forms/` contracts (`nf.derivation.pdnf`, `nf.derivation.irnf`, `nf.change.bqnf`); `irnf` has `verification_status: absent` and no bound local evaluator; `bqnf` is `theory_status: proposed`.
- No obstruction-witness record in Python tied to `no_partition_append_decoder` or to `N(x) = N(y)` while `q(x) != q(y)`.
- No Equivalence IR view separate from Structural IR; the six views are research distinctions, not an authorized split.

**Would duplicate an existing function (do not write):**
- A second `itertools.combinations` bucket loop in `detect.py` would duplicate `bucket_pairs` and violate the review’s cap-vs-enumeration distinction.
- A second Python IR under `src/aleph/ir/` would duplicate the existing Rust check crate at `code/rust/checks/normal_forms/`.
- Treating `dependency_fingerprint` agreement as completeness would duplicate the existing `closure_status` field and the packet’s warning that digest agreement is not reconstruction.
- Making `verify --digest-only` imply `full_verification` would duplicate the documented distinction in `verification_report`.

## D.4 Mathematics

Nothing below is executed; the Lean declaration is present in the tree but not re-proved by me, and the generator/cost account is unexecuted.

**Definitions (unexecuted).** Let a corpus be `L = {L_1, ..., L_n}`, each `L_i` a `DeclRecord`. A candidate generator system is `B = (G, Theta, C, R)` where `G` is a generator, `Theta = {theta_i}` typed substitutions, `C` adapters, and `R` residuals. `Decode(B, i)` must be equivalent to `L_i`. I take equivalence to mean **kernel-checked definitional equality after elaboration** (the Kernel IR view), or, for proof terms, `P_i = G[sigma_i]` with every `P_i` reconstructing. This is distinct from `N(x) = N(y)` erasure: equivalence must preserve every distinction `q` still needs.

`Cost(L) = sum_i size(L_i)`. `Cost(B) = |G| + sum_i |theta_i| + |C| + |R| + |certificates|`. `Cost delta = Cost(L) - Cost(B)` must be positive; fewer visible declarations is not compression.

**SameProfile (from `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean`, present at the revision, not re-proved here).** Stated by cross-multiplication, without division:

`SameProfile (a, b) (c, d) := a * d = b * c`.

The compression note says this file does **not** state a gcd-1 primitive representative and is **not** an IRNF instance; a name match is not contract satisfaction.

**Counterexample to an overly coarse abstraction (arithmetic shown, unexecuted against Lean).** Profiles `x = (2, 4)` and `y = (3, 6)`:
- `SameProfile x y` holds because `2 * 6 = 12 = 4 * 3`.
- Total mass `q(x) = 6`, `q(y) = 9`, so `q(x) != q(y)`.
- `gcd(2,4) = 2`, `gcd(3,6) = 3`, so the gcd factor differs.

A normal form that keeps only the ratio (primitive `(1, 2)`) and erases total mass and gcd factor satisfies `N(x) = N(y)` while `q(x) != q(y)`. That pair is an obstruction witness, not a successful compression: `Decode` cannot recover the original declaration if the declaration’s meaning includes total mass or gcd factor. This is the `N(x) = N(y)` while `q(x) != q(y)` case from the packet.

## D.5 Positive example

Concrete, unexecuted, using `WeightProfile.lean` / `SameProfile` and the `nf.derivation.irnf` contract skeleton (carrier, primitive weights, total mass, gcd factor).

Declarations:
- `w_1`: weights `(2, 4)`, total mass `6`, gcd factor `2`.
- `w_2`: weights `(3, 6)`, total mass `9`, gcd factor `3`.

Generator `G`: primitive profile `p = (1, 2)` (gcd-1), carrier `Nat`.  
Typed substitutions: `theta_1 = (k = 2)`, `theta_2 = (k = 3)`.  
Adapter `C`: total mass `= k * (1 + 2) = 3k`; gcd factor `= k`; no division.  
Residuals `R_i`: empty (scalar and totals are derived from `k`).

Reconstruction: `Decode(B, 1) = 2 · (1, 2) = (2, 4)`; `Decode(B, 2) = 3 · (1, 2) = (3, 6)`. Checked by definitional equality of the decoded weights against the record, and by `SameProfile` cross-multiplication as a weaker check. Preserved: ratio shape `1:2`. Residual: scalar `k` (from which total mass and gcd factor are derived by `C`).

Cost account (unexecuted): for `n` profiles all scalar multiples of `(1, 2)`, raw storage is `2n` numbers. `B` stores `G` (2 numbers) plus `n` scalars plus adapter code; total mass and gcd factor are derived, not stored. Positive cost delta requires `n` large enough to amortize `|G| + |C| + certificates`; not claimed minimal, and not verified for any `n`.

## D.6 Negative example

Counterexample: the assumption that **a name match or cross-multiplication equivalence implies IRNF contract satisfaction** fails.

`WeightProfile.lean` states `SameProfile` by cross-multiplication. The compression note says it is not an IRNF instance because it lacks a gcd-1 primitive representative. Using `(2, 4)` and `(3, 6)`: `SameProfile` holds, but total mass (`6` vs `9`) and gcd factor (`2` vs `3`) differ. A generator built on `SameProfile` alone and claimed to satisfy `nf.derivation.irnf` would erase exactly the fields the IRNF protected skeleton requires (carrier, primitive weights, total mass, gcd factor). `Decode` would produce a ratio-equivalent but not declaration-equivalent record.

Assumption that fails: “detected law pattern satisfies a normal-form contract.” Equivalently, `N(x) = N(y)` (ratio normalization) while `q(x) != q(y)` (total mass/gcd) makes the pair an obstruction witness, not successful compression. Related packet obstruction: `no_partition_append_decoder` is not a reason to delete `combine_normalizeColumn`, and the converse is also refused.

## D.7 Bounded experiment

Not run. Inputs: the four-module Ball fixture (172 declarations) or a synthetic subset of `SameProfile`-shaped `DeclRecord`s; `omega_engine_normal_forms/index.yaml` contract list; `ballc.py` entry calling `aleph_ir.ball.main`.

Algorithm (unexecuted):
1. Load `DeclRecord`s via `ir.py`; bucket by `type_key`/`exact_key` using `detect.py` `bucket_pairs` with `max_pairs_per_bucket = 100`.
2. For each candidate pair, run `anti_unify` (unexecuted in this campaign) to obtain a candidate `G` and substitutions `theta_i`.
3. Build adapter `C` and residuals `R` for the SameProfile/IRNF shape; compute `Decode(B, i)` and compare to `L_i` via `unpack_records` canonical-record equality (and, if Lean is available, kernel replay).
4. Compute `Cost delta = Cost(L) - Cost(B)` with `Cost(B)` including `|G|`, `sum |theta_i|`, `|C|`, `|R|`, certificates.
5. Check the candidate against the `irnf` contract in `omega_engine_normal_forms/index.yaml` (expect `verification_status: absent`, so contract satisfaction cannot be confirmed).

Expected outputs: a candidate `B`, reconstruction pass/fail per `i`, cost delta, contract status (unconfirmed).

How to check: round-trip through `pack_records`/`unpack_records`; `verification_report` with `full_verification` requiring all four checks; `digest_only` must not be mistaken for mathematical equivalence. Success: cost delta > 0, exact reconstruction for every `i`, and contract obligations discharged. Failure: cost delta <= 0, any reconstruction mismatch, or an undischarged contract (expected for `irnf`/`bqnf` given `verification_status: absent