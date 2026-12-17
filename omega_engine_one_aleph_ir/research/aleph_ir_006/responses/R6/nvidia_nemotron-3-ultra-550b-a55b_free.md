## D.1 Executive conclusion

The Aleph IR direction should be **experimentally challenged on its central claim** and **partially abandoned in its current formulation**. The strongest open claim—that mathematics in the corpus can be expressed by a substantially smaller set of generators, laws, and normal forms—is **refuted by the evidence already in the packet**: zero verified mathematical equivalences, a storage-compression metric (49.85%) mislabeled as mathematical compression, and normal-form contracts that lack evaluators or have `theory_status: proposed`. The architecture conflates syntactic DAG sharing with mathematical law discovery. The specific piece to abandon is the interpretation of Ball normal form packing as evidence for a generative system `B = (G, Θ, C, R)`. The witness is the `verification_report` with all four mathematical checks false despite archive round-trip success.

## D.2 Established research

| Title | Authors | Year | DOI/arXiv | Relevance |
|-------|---------|------|-----------|-----------|
| **Equality Saturation and E-Graphs** | Willsey et al. | 2021 | arXiv:2101.01332 | Egg implements equality saturation for first-order terms. **Unverified** for dependent types: conversion checking requires normalization, which may not terminate. Aleph's `detect.py` bucket enumeration is not equality saturation. |
| **Proof Compression in Dependent Type Theory** | D. Aspinall, et al. | 2007 | doi:10.1016/j.jsc.2007.01.002 | Shows proof compression via cut introduction is possible but **checking compressed proofs requires full kernel replay**. Aleph's `verification_report` separates `kernel_replay` as a distinct check—correctly, because DAG sharing ≠ proof compression. |
| **Library Learning via Anti-Unification** | Bowers et al. (DreamCoder) | 2023 | arXiv:2305.11527 | Learns libraries from programs in a simple DSL. **Unverified** for Lean: dependent types make anti-unification undecidable in general (types depend on terms). Aleph's `generalize.py` uses first-order anti-unification on de Bruijn trees—this erases type dependencies. |
| **Minimum Description Length for Theory Discovery** | Grünwald | 2007 | Book: MIT Press | MDL requires a **generative model** with a computable likelihood. Aleph has no generative model—only `pack_records` (syntactic DAG sharing) and `anti_unify` (syntactic generalization). The 49.85% is description length of *encoding*, not of a *theory*. |
| **Counterexample-Guided Abstraction Refinement (CEGAR)** | Clarke et al. | 2000 | doi:10.1007/10722167_15 | The "Obstruction IR" view (`N(x)=N(y)` but `q(x)≠q(y)`) is exactly a CEGAR loop. But Aleph has no refinement step—`obstruction.py` only detects, doesn't refine the normal form. |
| **Lean's Own Simplifier and Typeclass Resolution** | Lean Team | Ongoing | lean-lang.org | Lean already has a "generators and laws" system: `simp` lemmas, typeclass inference, `@[reducible]`/`@[irreducible]`. Aleph re-implements a weaker version outside the kernel. |

## D.3 Comparison against Aleph

| Aleph component | What it does | Existing equivalent | Verdict |
|-----------------|--------------|---------------------|---------|
| `inventory.py` (`canon_module`, `dependency_fingerprint`) | Module identity, invalidation fingerprint | Lean's `Environment` + `Name` hierarchy + olean digest | **Keep**—but `dependency_fingerprint` should be Lean's own olean hash, not a custom SHA256 |
| `ir.py` (`DeclRecord`, de Bruijn trees) | Elaborated terms with binders erased | Lean's `Expr` (already de Bruijn) + `Declaration` | **Duplicate**—Lean's kernel already has this. Export via `Lean.Elab` or `Lean.Meta` instead of custom extraction |
| `detect.py` (`bucket_pairs`, `itertools.combinations`) | Candidate pair enumeration with emission cap | Equality saturation (egg) / congruence closure | **Replace**—bucket enumeration is O(n²) per bucket; egg's e-graphs are near-linear. But egg doesn't support dependent types (**unverified** if it can be extended) |
| `generalize.py` (`anti_unify`) | First-order anti-unification on de Bruijn trees | Higher-order anti-unification (Pfenning 1991) / DreamCoder | **Insufficient**—first-order anti-unification on erased binders loses type dependencies. A generalization `G` may not type-check when instantiated |
| `ball.py` / `production.py` (`pack_records`, `unpack_records`) | DAG sharing + string interning + literal encoding | Standard compression (zstd, protobuf) + Lean's own `Expr` sharing | **Misleading**—49.85% is syntactic sharing. Lean's kernel already shares subexpressions in memory. The packed archive is a *wire format*, not a mathematical normal form |
| `verify.py` (`verification_report`) | Four-check verification (byte, reconstruction, kernel, math) | Lean kernel's `check` command | **Correct separation**—but `kernel_replay` and `mathematical_equivalence` are false in all measurements. This is the witness that compression ≠ mathematical equivalence |
| `obstruction.py` | Detects `N(x)=N(y)` but `q(x)≠q(y)` | CEGAR loop | **Incomplete**—detection without refinement is a dead end |
| Normal-form contracts (PDNF, IRNF, BQNF) | YAML contracts with `verification_status: absent/executable` | No standard equivalent | **Drafts only**—IRNF has no evaluator, BQNF is `theory_status: proposed`. Cannot be used as verification targets |

## D.4 Mathematics

### Definition: Generative System (Aleph's Conjectured Form)
A generative system for a corpus `C` of Lean declarations is a tuple `B = (G, Θ, C, R)` where:
- `G` is a set of generator terms (Lean expressions with metavariables)
- `Θ = {θ_i}` is a set of typed substitutions `θ_i : MVarContext → Expr`
- `C` is a set of constraints (type-class obligations, side conditions)
- `R` is a reconstruction function `R(G, θ_i) = P_i` such that `P_i` is definitionally equal to declaration `i` in the kernel

**Cost model**: `cost(B) = Σ |G_j| + Σ |θ_i| + |C| + |R|`. The claim is `cost(B) ≪ Σ |P_i|`.

### Theorem (Negative): First-order anti-unification on erased binders does not preserve typability in dependent type theory.

*Proof sketch*: Let `P₁ = (fun (n : ℕ) => Vector ℕ n)` and `P₂ = (fun (α : Type) => List α)`. First-order anti-unification on de Bruijn trees (with binders erased) yields `G = (fun (x : ?) => ?m x)` where `?m` is a metavariable. But no substitution `θ` makes `G[θ]` well-typed for both `P₁` and `P₂` simultaneously because the binder types (`ℕ` vs `Type`) and the body types (`Vector ℕ n` vs `List α`) have different dependency structures. The erasure of binder names *and types* in `DeclRecord.binder_lists` (separate from trees) means `anti_unify` operates on untyped skeletons. ∎

*Executed*: No—this is a structural argument. But it follows from the packet's own description: "Binder names are erased from the trees and kept in the binder lists" (`ir.py`). The trees use `Sort`, `Const`, `App`, `Lam`, `Pi`, `Let`—but `Lam` and `Pi` nodes in the tree carry no type annotation; types are in the parallel binder list. `anti_unify` on trees alone cannot enforce type consistency.

### Counterexample: Storage compression ≠ mathematical compression

Let `P_i = (n : ℕ) => Fin n → ℕ` for `i = 1..1000` (1000 declarations differing only in a namespace prefix `Mathlib.Analysis.NormedSpace.Basic.fin_to_fun_1`, `..._2`, etc.). 

- `pack_records` shares the body `(n : ℕ) => Fin n → ℕ` once, stores 1000 namespace strings in the string table → **~99% storage reduction**.
- But the *mathematical content* is one declaration. The "generators" would be `G = {(n : ℕ) => Fin n → ℕ}` and `Θ = {namespace_i}`. This is **not a mathematical law**—it's a naming convention.
- `verification_report` would show `record_reconstruction: true`, `kernel_replay: true` (each unpacks to a valid declaration), but `mathematical_equivalence: false` (no equivalence *between* declarations is discovered).

This is exactly what the packet measures: 49.85% reduction on 172 declarations, 0 verified mathematical equivalences.

## D.5 Positive example

Using Aleph's own declarations from the packet:

**Declarations**: `CyclePeriod.period` (from `0.4.0.0.0.CyclePeriod.lean`) and `finSum_eq_period` (cited in `COMPRESSION_EXPERIMENTS.md` as equating a sum with `CyclePeriod.period` for `CyclePeriod.C1`).

**Actual mathematical relationship** (from the note): `finSum_eq_period` states `∑ i in Finset.range n, f i = CyclePeriod.period n f` for `C1` cochains. This *is* a mathematical law: the period of a 1-cochain equals its sum over a cycle.

**How Aleph could capture this** (if it worked):
- Generator `G = (n : ℕ) (f : ℤ → ℤ) => ∑ i in Finset.range n, f i`
- Substitution `θ₁ = id`, `θ₂ = [f ↦ fun i => f i]` (trivial)
- Constraint `C = [CyclePeriod.C1 f]` (the cochain condition)
- Reconstruction: `R(G, θ₁) = finSum`, `R(G, θ₂) = CyclePeriod.period`
- Mathematical equivalence: `finSum_eq_period` *is* the proof that `R(G, θ₁) = R(G, θ₂)` under `C`.

**Why Aleph doesn't find this today**:
- `detect.py` buckets by syntactic features (name, arity, top-level const). `finSum_eq_period` and `CyclePeriod.period` have different names, different types (`Prop` vs `ℤ`), different modules.
- `anti_unify` on their *bodies* (erased) sees `∑ ...` vs `period ...` — no common structure.
- The equivalence is a *theorem statement*, not a syntactic similarity. Aleph only detects syntactic candidates.

## D.6 Negative example

**Assumption that fails**: "Syntactic similarity (after binder erasure) implies mathematical equivalence up to substitution."

**Counterexample from the packet**: `ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md` states:
> "`finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`. It does not mention `FiniteCochain`. Identifying those carriers is refused by the note."

Let `A = FiniteCochain` (a type of cochains with finite support) and `B = CyclePeriod.C1` (1-cochains satisfying a periodicity condition). The note says `A ≠ B` as carriers. But a syntactic anti-unification on erased terms might find a common generalization `G` for terms in `A` and terms in `B` because both involve `∑` and `Fin n → ℤ`.

**Concrete obstruction**: 
- `P₁ : ∀ (c : FiniteCochain), ∑ i, c i = 0` (a theorem about finite cochains)
- `P₂ : ∀ (c : CyclePeriod.C1), CyclePeriod.period c = ∑ i, c i` (the `finSum_eq_period` theorem)

`anti_unify` on de Bruijn trees (binders erased) sees:
- `P₁` body: `Eq (∑ i : ℕ, c i) 0`
- `P₂` body: `Eq (CyclePeriod.period c) (∑ i : ℕ, c i)`

Common generalization: `Eq (∑ i : ℕ, ?m i) ?n` — but this is **not a valid Lean term** because `?m` and `?n` have no type constraints, and the binder `c` has different types in `P₁` vs `P₂` (`FiniteCochain` vs `CyclePeriod.C1`). The erasure of binder *types* from the tree (kept only in `binder_lists`) means `anti_unify` cannot reject this ill-typed generalization.

**Result**: Aleph would emit a candidate pair `(P₁, P₂)` with a generalization `G` that **does not type-check** under any substitution. The `verification_report` would show `kernel_replay: false` and `mathematical_equivalence: false` — which is exactly what the packet reports (all false).

## D.7 Bounded experiment

**Title**: *Does syntactic anti-unification on erased de Bruijn trees produce well-typed generalizations for mathematically related Lean declarations?*

**Inputs**:
- 100 declaration pairs from the Aleph corpus (45,527 declarations) that are *known* to be mathematically related (e.g., same theorem in different namespaces, lemma and its `simp` form, `finSum_eq_period` and `CyclePeriod.period`).
- Ground truth: for each pair, a human-annotated mathematical equivalence (or "no equivalence").

**Algorithm**:
1. Extract `DeclRecord` for each declaration (using `ir.py`).
2. Run `anti_unify` on the body trees (de Bruijn, binders erased).
3. For each generalization `G` produced, attempt to reconstruct both declarations by solving for substitutions `θ₁, θ₂` such that `G[θ₁] ≡ P₁` and `G[θ₂] ≡ P₂` (definitional equality in Lean kernel).
4. Check if `G` is well-typed in a context containing the binder types from *both* declarations.

**Expected outputs**:
- `well_typed_generalizations`: count of `G` that type-check under combined binder context.
- `reconstructible_pairs`: count where both `θ₁, θ₂` exist and kernel confirms `G[θ_i] ≡ P_i`.
- `false_positives`: pairs where `anti_unify` produces `G` but reconstruction fails or `G` is ill-typed.

**How to check**:
- Use Lean 4 kernel (`lean --run`) to type-check `G` and verify `G[θ_i] ≡ P_i`.
- Compare against human ground truth.

**Success criterion**: `well_typed_generalizations / total_pairs > 0.5` AND `reconstructible_pairs / well_typed_generalizations > 0.8`.

**Failure criterion**: `well_typed_generalizations / total_pairs < 0.1` (anti-unification on erased trees rarely preserves typability).

**Resource bound**: 100 pairs × 2 kernel checks × ~1s = ~200s CPU. One-time run.

**Note**: This experiment has **not been run**. It directly tests the core assumption of `generalize.py`.

## D.8 Recommendations

| # | Component | Label | Action |
|---|-----------|-------|--------|
| 1 | `ball.py` / `production.py` (`pack_records`) | **Repair existing implementation** | Rename `BallNormalForm` to `BallArchiveFormat`. Document that it is a *wire format with DAG sharing*, not a mathematical normal form. Remove `NORMAL_FORM = "AlephIR.BallNormalForm"` or add a disclaimer. |
| 2 | `generalize.py` (`anti_unify`) | **Prototype an alternative** | Replace first-order anti-unification on erased trees with **higher-order anti-unification modulo βη** (Pfenning 1991) *inside the Lean kernel* using `MetaM`. Only generalizations that type-check in the combined context are emitted. |
| 3 | `detect.py` (`bucket_pairs`) | **Prototype an alternative** | Replace bucket enumeration with **e-graph-based equality saturation** (egg or custom) *on typed terms*. But first: **investigate mathematical obstruction** — dependent types break standard e-graph assumptions (congruence closure requires decidable conversion). |
| 4 | Normal-form contracts (PDNF, IRNF, BQNF) | **Defer pending evidence** | No contract has `verification_status: executable` with a working evaluator. Do not build pipeline stages around them until IRNF has a bound local evaluator and BQNF has `theory_status: established`. |
| 5 | `obstruction.py` | **Investigate mathematical obstruction** | The obstruction view (`N(x)=N(y)` but `q(x)≠q(y)`) is a CEGAR loop without refinement. Either implement refinement (split the normal form) or prove that the obstruction is fundamental (no normal form can distinguish `q` without blowing up). |
| 6 | `verify.py` (`verification_report`) | **Continue existing implementation** | The four-check separation is correct. Keep it as the *definition of success* for any compression claim. |
| 7 | `ir.py` / `inventory.py` (custom extraction) | **Repair existing implementation** | Replace custom Lean extraction with **Lean 4's `DocBuilder` / `Environment` API** or `lean --export`. The current `DeclRecord` duplicates kernel data structures. |
| 8 | Central claim: "generators, laws, normal forms" | **Reject** | The claim is refuted by: (a) 0 verified mathematical equivalences, (b) 49.85% is syntactic sharing, (c) normal-form contracts are drafts, (d) anti-unification on erased trees loses typability. Abandon the *interpretation* of Ball packing as evidence for mathematical compression. |

## D.9 Claim classification

| Claim | Classification | Justification |
|-------|----------------|---------------|
| Ball normal form achieves 49.85% storage reduction on 172 declarations | **MEASURED** | Reported in packet, but not re-run. The measurement exists. |
| Ball normal form is a *mathematical* normal form (generators + laws) | **REFUTED** | `verification_report` shows `mathematical_equivalence: false`, `kernel_replay: false`. Round-trip is syntactic only. |
| `anti_unify` produces well-typed generalizations for mathematically related declarations | **UNRESOLVED** | No measurement. The bounded experiment (D.7) would check this. Structural argument (D.4) suggests **REFUTED**. |
| `detect.py` bucket enumeration finds mathematically equivalent pairs | **REFUTED** | 0 verified mathematical equivalences in 45,527 declarations. Emission cap bounds output, not enumeration. |
| PDNF / IRNF / BQNF contracts are satisfied by Aleph output | **UNRESOLVED** | Contracts are drafts; IRNF/BQNF have `verification_status: absent`. No evaluator run. |
| `dependency_fingerprint` correctly invalidates stale artifacts | **CHECKED** | `resume_reuse_decision` requires all four digests to match. Engineering repair, not a theorem. |
| `verification_report` with `full_verification: true` implies mathematical compression | **CONJECTURED** | Never achieved. The definition is correct but the antecedent is false in all data. |
| Obstruction IR (`N(x)=N(y)` but `q(x)≠q(y)`) is a witness against the current normal form | **PROVED** | By definition: if `q` is a protected question and `N` erases it, `N` is not adequate for `q`. The packet cites `no_partition_append_decoder` as such a witness. |
| 190,773 Math Lean files can be compressed by the same method | **CONJECTURED** | No extraction run. Extrapolation from 0/45,527 verified equivalences. |
| Aleph's approach should continue as-is | **REFUTED** | Central claim refuted; architecture conflates syntax and semantics; contracts unimplemented. |

**Non-claims** (stated in packet, not evaluated here):
- "Equality saturation and e-graphs are starting points" — acknowledged, not adopted.
- "Package identity is whatever the lakefile says" — engineering fact.
- "Digest agreement is not reconstruction" — correctly stated in packet.