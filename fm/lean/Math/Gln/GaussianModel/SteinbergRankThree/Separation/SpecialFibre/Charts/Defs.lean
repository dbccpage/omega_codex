import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Statements

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

section
variable {L : Lin} [Tensor L] [ValuedField L] {κ N : Type} [Finite κ]

structure IsNorm (Λ : L.Mod κ) : Prop where
  spans : span Λ = ⊤
  bounded : Λ ≲ ball 0

def SeparatedByTest (G : N → N → Prop) (a b δ : ℝ) (X : N → L.Sub κ) : Prop := ∃ Λ, IsNorm Λ ∧ ∃ θ > b, ∀ i, (∃ j, G i j) →
  ∃ M ≥ Λ, ∃ Z, sub Z ⊓ twist a M ≤ Λ ∧ ∀ j, G i j → ∃ Z', sub Z' ⊓ Λ ≤ twist θ M ∧ exc (X j) Z' + δ ≤ rk (X i ⊓ Z)

def Parted (G : N → N → Prop) (a b e : ℝ) (O : N → L.Sub Unit) : Prop := ∃ Λ, IsNorm Λ ∧ ∃ θ > b, ∀ i, (∃ j, G i j) →
  ∃ M ≥ Λ, ∃ Z, sub Z ⊓ twist a M ≤ Λ ∧ exc (O i) Z ≤ e ∧ ∀ j, G i j → ∃ Z', sub Z' ⊓ Λ ≤ twist θ M ∧ exc (O j) Z' ≤ e

end

namespace Coords
variable [Datum] {K : Lin} [Tensor K] {ι J N : Type} [Fintype ι] [Finite J] {𝒞 : Coords K}

structure BezoutWitnessCost (𝒞 : Coords K) (ι : Type) [Fintype ι] where
  C : ℝ
  k : 𝒞.A → ℝ → ℝ
  V : 𝒞.A → ℝ → Set Addr
  Q (n) : Partition K (Fin (n + 1))
  pos : 0 < C
  cell (a) : ∀ η > 0, 0 < k a η ∧ IsOpen (V a η) ∧ 0 ∈ V a η
  uniform (n i) : rk (Q n i) = (n + 1 : ℝ)⁻¹
  bezout : 𝒞.Bezout ι C k V Q

def Gauge.EvenOn (Γ : 𝒞.Gauge ι J) (y : ι → CMPoint) (η : ℝ) {n : ℕ} (t v : Fin (n + 1) → Addr) : Prop :=
  ∀ j, ∃ α, ∀ u : ι → Addr, |(∑ p, rk ((Γ.letter j).val y (u · + t p) (v p))) / (n + 1) - α| ≤ η

def Gauge.Sampled (Γ : 𝒞.Gauge ι J) (P : Val K) (y : ι → CMPoint) (η : ℝ) (u : N → ι → Addr) (G : N → N → Prop) (a b δ : ℝ) : Prop :=
  ∃ (n : ℕ) (t v : Fin (n + 1) → Addr), Γ.EvenOn y η t v ∧
    SeparatedByTest G a b ((n + 1) * δ) fun i => pi fun p => pi fun j => P.emb ((Γ.letter j).val y (u i · + t p) (v p))

namespace BezoutWitnessCost
variable (𝒮 : 𝒞.BezoutWitnessCost ι) (P : Val K) (y : ι → CMPoint)

structure IsFactor (l : 𝒞.Letter ι) (S : Set Site) (α η : ℝ) (X : (ι → Addr) → K.Sub Unit) : Prop where
  isMean : l.IsMean 𝒮.Q y S X
  countable : S.Countable
  near (u) : |rk (X u) - α| ≤ η

def Seeded (l : J → 𝒞.Letter ι) (η : ℝ) (u : N → ι → Addr) (G : N → N → Prop) (a b d : ℝ) : Prop :=
  ∃ (F : Finset J) (X : J → (ι → Addr) → K.Sub Unit) (S : J → Set Site) (α : J → ℝ), (∀ j ∈ F, d ≤ α j ∧ 𝒮.IsFactor y (l j) (S j) (α j) η (X j)) ∧
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧ SeparatedByTest G a b d fun i => P.emb (F.inf (X · (u i)))

def Carries (T : Set Site) (c : Set Addr) (t κ β : ℝ) (u : N → ι → Addr) (O : N → K.Sub Unit) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (l : I → 𝒞.Letter ι) (X : I → (ι → Addr) → K.Sub Unit) (S : I → Set Site) (α η : I → ℝ),
    (∀ i, (l i).IsMean 𝒮.Q y (S i) (X i) ∧ S i ⊆ T ∧ 0 < α i ∧ 0 < η i ∧ ∀ u, α i + η i ≤ rk (X i u)) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    T.Countable ∧ ∑ i, 𝒮.k (l i).coord (η i) * (l i).degree / t ≤ κ ∧ ∏ i, α i = β ∧
    ∀ m, ∀ v ∈ Set.univ.pi fun _ : ι => c, ∃ u₀ : I → ι → Addr, (∀ i, (u m + v - u₀ i) (l i).side * (l i).isogeny.1 ∈ 𝒮.V (l i).coord (η i)) ∧
      ∀ Y, (∀ J : Finset I, t ≤ ∑ i ∈ J, Real.exp (l i).scale / 𝒮.k (l i).coord (η i) → Y ≤ J.sup fun i => X i (u₀ i)) → Y ≤ O m

def Simple (c : Set Addr) (κ a b : ℝ) (u : N → ι → Addr) (G : N → N → Prop) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∃ T β O, 𝒮.Carries y T c t κ β u O ∧ Parted G (a * t) (b * t) (ε * β) fun i => P.emb (O i)

def Sharp (c : Set Addr) (κ a b loss gain : ℝ) (u : N → ι → Addr) (G : N → N → Prop) : Prop :=
  ∀ᶠ t in atTop, ∃ T β O, 𝒮.Carries y T c t κ β u O ∧ (∀ i, rk (O i) ≤ Real.exp (loss * t) * β) ∧
    Parted G (a * t) (b * t) (Real.exp (-gain * t) * β) fun i => P.emb (O i)

end BezoutWitnessCost

def Charts.Thick (ch : 𝒞.Charts ι) : Prop := ∀ {J : Type} [Finite J] (a : J → 𝒞.A) (j₀ : J), ∀ δ > 0, ∃ η > 0, ∃ C > 0, ∃ V ∈ 𝓝 (0 : Addr),
  ∀ F : Finset Addr, ∃ ε > 0, ∀ (P y c κ) (Γ : 𝒞.Gauge ι J), Γ.Even y η → 0 ≤ κ → (∀ j, (Γ.letter j).coord = a j) →
    (∀ j ≠ j₀, ∀ v ∈ c, v * (Γ.letter j).isogeny.1.1 ∈ V + 𝒞.periods (a j)) → (∀ v ∈ c, v * (Γ.letter j₀).isogeny.1.1 ∈ ↑F + (V + 𝒞.periods (a j₀))) →
    (∀ i j, (Γ.letter i).degree ≤ κ * Real.exp (Γ.letter j).scale) → (∀ i, (Γ.letter i).degree ≤ ε * κ * Real.exp (Γ.letter j₀).scale) →
      ch.Sep P y c (C * κ) fun u s => (∃ Y, Continuous Y ∧ ∀ u' ∈ s, Γ.result P y Y u' + δ ≤ Γ.result P y Y u) ∧ ∀ w ∈ insert u s, ∀ f ∈ F,
        mean Γ.outer (fun t => mean Γ.inner fun v =>
          dist (P.red ((Γ.letter j₀).val y (w · + t) v)) (P.red ((Γ.letter j₀).val y (w · + t) (f + v)))) ≤ ε

end Coords
end SteinbergRankThree.Separation
