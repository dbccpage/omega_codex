import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Types

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv

variable {K L N Ω : Lin} [Sited N] {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop}

structure IsModule [Sited K] (i : SitedFieldEmbedding K N) (𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop) : Prop extends IsCommutative ∅ @𝒜 where
  packings : (⊤ : SubField K).HasPackings
  scalar {ι : Type} [Finite ι] (X : K.Sub ι) : 𝒜 (i X)

def membersOf {J : Type*} {L : J → Lin} [∀ a, Sited (L a)] (α : ∀ a, SitedFieldEmbedding (L a) N) {ι : Type} [Finite ι] (A : N.Sub ι) : Prop := ∃ a X, α a X = A

theorem isCommutative_membersOf {J : Type*} {L : J → Lin} [∀ a, Tensor (L a)] (α : ∀ a, SitedFieldEmbedding (L a) N)
    (h : ∀ a b, a ≠ b → ∀ (ι κ : Type) [Finite ι] [Finite κ] (S) (X : (L a).Sub ι) (Y : (L b).Sub κ), On S X → On Sᶜ Y →
      rk ((α a X).tens (α b Y)) = rk X * rk Y) : IsCommutative ∅ (membersOf α) where
  perm_mem := by rintro ι _ _ g ⟨a, X, rfl⟩ -; exact ⟨a, perm g X, by simp⟩
  sparse := by
    rintro ι _ _ ⟨a, X, rfl⟩
    exact Sparse.of_field Set.countable_empty ((α a).toPartialRankEmbedding _) (A := X) (by simp) fun g _ => (α a).map_perm g X
  rk_tens := by
    rintro ι κ _ _ _ _ S ⟨a, X, rfl⟩ ⟨b, Y, rfl⟩ x y
    simp only [Set.empty_union, SitedFieldEmbedding.on_iff] at x y
    obtain rfl | n := eq_or_ne a b
    · simpa [Lin.Sub.tens] using ((α a).rk_eq _).trans (Tensor.rk_tens x y)
    · simpa using h a b n ι κ S X Y x y

theorem exists_fEmb_of_point [Sited L] [Sited Ω] {φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι} (h : Realises ∅ @𝒜 @φ) (α : SitedFieldEmbedding L N)
    (m : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), 𝒜 (α X)) : ∃ τ : SitedFieldEmbedding L Ω, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ X = φ (α X) :=
  (h.exists_fEmb Set.countable_empty (α.toPartialRankEmbedding _) (fun _ => m _) fun _ _ => α.map_perm _ _).imp fun _ e _ _ X => e (X := X) (by simp)

class Spectral where
  spec {K N : Lin} [Tensor K] [Sited N] [Complete N] {V : ℕ → Type} (i : SitedFieldEmbedding K N) (B : Family V N) : Label N (TermValueList V)
  on_empty {K N : Lin} [Tensor K] [Sited N] [Complete N] {V : ℕ → Type} {i : SitedFieldEmbedding K N} {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop}
    {B : Family V N} : IsModule i @𝒜 → (∀ n a, 𝒜 (B n a)) → (spec i B).In (On ∅)
  mem {K N : Lin} [Tensor K] [Sited N] [Complete N] {V : ℕ → Type} {i : SitedFieldEmbedding K N} {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop}
    {B : Family V N} {F : SubField N} : IsModule i @𝒜 → (∀ n a, 𝒜 (B n a)) → (∀ (ι : Type) [Finite ι] (X : K.Sub ι), F (i X)) →
      (∀ n a, F (B n a)) → (spec i B).In F.toClass
  image {K N N' : Lin} [Tensor K] [Sited N] [Complete N] [Sited N'] [Complete N'] {V : ℕ → Type} {i : SitedFieldEmbedding K N}
    {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop} {𝒜' : ∀ {ι : Type} [Finite ι], N'.Sub ι → Prop} {B : Family V N} (σ : SitedFieldEmbedding N N') :
    IsModule i @𝒜 → (∀ n a, 𝒜 (B n a)) → IsModule (σ.comp i) @𝒜' → (∀ n a, 𝒜' (σ (B n a))) →
      (spec i B).image σ.toEmb = spec (σ.comp i) fun n a => σ (B n a)
  tight {K N : Lin} [Tensor K] [Sited N] [Complete N] {V : ℕ → Type} {i : SitedFieldEmbedding K N} {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop}
    {B : Family V N} : IsModule i @𝒜 → (∀ n a, 𝒜 (B n a)) → ∀ W, Tight @𝒜 (spec i B W)
  inv {K N : Lin} [Tensor K] [Sited N] [Complete N] {V : ℕ → Type} {i : SitedFieldEmbedding K N} {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop}
    {B : Family V N} {X : N.Sub Unit} : IsModule i @𝒜 → (∀ n a, 𝒜 (B n a)) → Tight @𝒜 X → (spec i B).Inv X
  le {K N : Lin} [Tensor K] [Sited N] [Complete N] {V V' : ℕ → Type} {i : SitedFieldEmbedding K N} {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop}
    {B : Family V N} {B' : Family V' N} {W W'} : IsModule i @𝒜 → (∀ n a, 𝒜 (B n a)) → (∀ n a, 𝒜 (B' n a)) → MeasurableSet W → MeasurableSet W' →
      (∀ (Ω : Lin) [Tensor Ω] [Complete Ω] (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι), Realises ∅ @𝒜 @φ →
        Family.type (fun n a => φ (B n a)) ∈ W → Family.type (fun n a => φ (B' n a)) ∈ W') → spec i B W ≤ spec i B' W'
  rk_inf_le {K N : Lin} [Tensor K] [Sited N] [Complete N] {V : ℕ → Type} {i : SitedFieldEmbedding K N} {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop}
    {B : Family V N} {A A' : N.Sub Unit} {W} {ε : ℝ} : IsModule i @𝒜 → (∀ n a, 𝒜 (B n a)) → 𝒜 A → 𝒜 A' → MeasurableSet W →
      (∀ (Ω : Lin) [Tensor Ω] [Complete Ω] (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι), Realises ∅ @𝒜 @φ →
        Family.type (fun n a => φ (B n a)) ∈ W → rk (φ A ⊓ φ A') ≤ ε) → rk (A ⊓ A' ⊓ spec i B W) ≤ ε * rk (spec i B W)

theorem tight_of_member (h : IsCommutative ∅ @𝒜) {ι : Type} [Finite ι] {X : N.Sub ι} (x : 𝒜 X) : Tight @𝒜 X :=
  fun _ _ _ a ⟨_, o, o'⟩ => h.rk_tens a x (On.inr o) (On.inr o')

end GaussianFoundations.Nullstellensatz
