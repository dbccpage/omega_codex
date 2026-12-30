import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Types

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv

variable {K K' L : Lin} [Sited K] [Sited K'] [Sited L]

variable (K) in
structure HasGeneric : Prop where
  complement {ι : Type} [Finite ι] (X : K.Sub ι) : ∃ C, IsCompl X C
  basis {ι : Type} [Finite ι] {X' X : K.Sub ι} : X' ≤ X → rk X - rk X' = 1 →
    ∃ Ψ : K.Sub (ι ⊕ Unit), Ψ.map .fst = X ∧ Ψ.comap .inl = X' ∧ Ψ.map .snd = ⊤ ∧ Ψ.comap .inr = ⊥

structure Imitation (j : SitedFieldEmbedding K L) (d : SitedFieldEmbedding K K') (R : Set Site) extends PartialRankEmbedding (On Rᶜ : Class L) K' where
  countable : R.Countable
  map_perm {ι : Type} [Finite ι] {X : L.Sub ι} {g : Perm Site} : On Rᶜ X → (∀ s ∈ R, g s = s) → toFun (perm g X) = perm g (toFun X)
  const {ι : Type} [Finite ι] {X : K.Sub ι} : On Rᶜ X → toFun (j X) = d X

instance {j : SitedFieldEmbedding K L} {d : SitedFieldEmbedding K K'} {R} : CoeFun (Imitation j d R) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → K'.Sub ι :=
  ⟨fun φ => @PHom.toFun _ _ _ φ.toPHom⟩

theorem Imitation.on {j : SitedFieldEmbedding K L} {d : SitedFieldEmbedding K K'} {R S} (e : Imitation j d R) {ι : Type} [Finite ι] {X : L.Sub ι} (x : On Rᶜ X) (o : On S X) :
    On (R ∪ S) (e X) :=
  let ⟨T, l, c, o⟩ := On.exists_countable o
  ⟨R ∪ T, Set.union_subset_union_right _ l, e.countable.union c, fun g f => by
    rw [← e.map_perm x fun s m => f s (.inl m), On.fixed o fun s m => f s (.inr m)]⟩

class FlatTheory : Prop where
  rich {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] {Ω : Lin} [Tensor Ω] (Λ : SitedUltraproduct 𝒰 K Ω) [Λ.Termwise] :
    (∀ i, Rich (K i)) → Rich Ω
  generic {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] {Ω : Lin} [Tensor Ω]
    (Λ : SitedUltraproduct 𝒰 K Ω) [Λ.Termwise] : (∀ i, Rich (K i)) → HasGeneric Ω
  refl (K : Lin) [Tensor K] : FlatExt (.id K)
  of_comp {K L N : Lin} [Tensor K] [Sited L] [Sited N] {j : SitedFieldEmbedding K L} (σ : SitedFieldEmbedding L N) : FlatExt (σ.comp j) → FlatExt j
  trans {K L N : Lin} [Tensor K] [Sited L] [Sited N] {j : SitedFieldEmbedding K L} {σ : SitedFieldEmbedding L N} : FlatExt j → FlatExt σ → FlatExt (σ.comp j)
  ultra {I : Type} {𝒰 : Ultrafilter I} {K Ω : Lin} [Tensor K] {N : I → Lin} [∀ i, Sited (N i)] [Sited Ω] (Λ : SitedUltraproduct 𝒰 N Ω) [Λ.Termwise]
    {j : ∀ i, SitedFieldEmbedding K (N i)} : (∀ i, FlatExt (j i)) → FlatExt (Λ.into j)
  hides {K L N : Lin} [Tensor K] [Sited L] [Sited N] {j : SitedFieldEmbedding K L} {R : Set Site} {i : SitedFieldEmbedding L N} {b : Emb L N} :
    FlatExt j → R.Countable → Hides R i b → FlatExt (i.comp j)
  subquot {K N : Lin} [Tensor K] [Complete K] [Sited N] {j : SitedFieldEmbedding K N} {α : Type} [Finite α] (S : Subquot N α) (hb : On ∅ S.bot) (ht : On ∅ S.top) :
    Rich K → FlatExt j → letI := subquotSited S hb ht
      ∃ i : SitedFieldEmbedding K S.lin, FlatExt i ∧ ∀ {ι : Type} [Finite ι] (X : K.Sub ι), i X = S.lax (j X)
  free {K N : Lin} [Tensor K] [Sited N] {j : SitedFieldEmbedding K N} {ι : Type} [Finite ι] (X : K.Sub ι) : FlatExt j → Free (j X)
  family {K N : Lin} [Tensor K] [Sited N] {j : SitedFieldEmbedding K N} {V : ℕ → Type} (B : Family V N) : FlatExt j → Flat j B
  flat_iff {K N : Lin} [Tensor K] [Sited N] {j : SitedFieldEmbedding K N} {V : ℕ → Type} {B : Family V N} {S : Set Site} :
    S.Countable → (∀ n a, On S (B n a)) → (Flat j B ↔ typeOver j B ∈ closure (matrixTypes V K S))
  congr {K N N' : Lin} [Tensor K] [Sited N] [Sited N'] {j : SitedFieldEmbedding K N} {j' : SitedFieldEmbedding K N'} {V : ℕ → Type} {B : Family V N} {B' : Family V N'} :
    Flat j B → typeOver j B = typeOver j' B' → Flat j' B'
  generated {K L N : Lin} [Tensor K] [Complete K] [Sited L] [Sited N] {j : SitedFieldEmbedding K L} (σ : SitedFieldEmbedding L N) {V : ℕ → Type} {B : Family V N} :
    Flat (σ.comp j) B → (∀ n (X : L.Sub (Fin n)), ((σ.comp j).range ⊔ B.field) (σ X)) → FlatExt j
  galois {K L : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] {j : SitedFieldEmbedding K L} : Rich K → j.range.IsGalois → FlatExt j
  imitation {K L : Lin} [Tensor K] [Sited L] {j : SitedFieldEmbedding K L} {R : Set Site} : FlatExt j → R.Countable → R.Infinite →
    ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (K' : Lin) (_ : Tensor K') (_ : Complete K')
      (Λ : SitedUltraproduct 𝒰 (fun _ => K) K') (_ : Λ.Termwise), Nonempty (Imitation j Λ.diagonal R)
  flatExt_of_imitation {K K' L : Lin} [Tensor K] [Sited K'] [Sited L] {j : SitedFieldEmbedding K L} {d : SitedFieldEmbedding K K'} {R : Set Site} : Imitation j d R → FlatExt d → FlatExt j
  amalgam {K L Ω : Lin} [Tensor K] [Tensor L] [Tensor Ω] [Complete Ω] {j : SitedFieldEmbedding K L} (σ : SitedFieldEmbedding K Ω) : FlatExt j →
    ∃ (E : Extension Ω) (τ : SitedFieldEmbedding L E.Ω), τ.comp j = E.j.comp σ ∧ (Rich Ω → FlatExt E.j)

end GaussianFoundations.Nullstellensatz
