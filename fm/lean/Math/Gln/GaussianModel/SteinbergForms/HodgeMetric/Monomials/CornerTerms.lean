import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.Defs

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Frac
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {Γ P : Type} [Group Γ]

def InSpan (s p : ℝ) (𝔉 : Finset (Frac Y 𝒰 × Frac Y 𝒰)) (x : Frac Y 𝒰) : Prop := ∀ E : Filling.Divisor n, 0 ≤ E → both s ≤ deg E →
  ∃ b : Frac Y 𝒰 × Frac Y 𝒰 → Frac Y 𝒰, (∀ β, b β ∈ S Y 𝒰 E ∧ Above p (b β)) ∧ x = ∑ β ∈ 𝔉, β.1 * β.2 * b β

namespace Mapped
variable [n.AtLeastTwo] {G : DimGroup} [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} (φ : Mapped T v)
  {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} (h : v.IsForms 𝒰 𝒜)

structure IsPure (q : Frac Y 𝒰) (g : SL(n, ℚ_[ℓ])) (r : ℝ) (β : Frac Y 𝒰 × Frac Y 𝒰) : Prop where
  rational : β.1 ∈ φ.rational 𝒰
  narrow : β.2 ∈ S Y 𝒰 0
  split : ∃ m, ∃ u ∈ S Y 𝒰 0, q * β.1 = m * u ∧ u * β.2 = 1 ∧ m ⫫ (u, β.2) ∧ IsGauss m ∧ HasVal r (move T (fun _ => (1, g)) m)

structure Corner (g : SL(n, ℚ_[ℓ])) (η s : ℝ) (𝔑 𝔐 : Finset (Frac Y 𝒰 × Frac Y 𝒰)) where
  q : Frac Y 𝒰
  (first second : Finset (Frac Y 𝒰 × Frac Y 𝒰))
  unit : IsUnit q
  pure_first : ∀ β ∈ first, ∃ r ≥ 0, φ.IsPure q g r β ∧ (r < η → ∃ x, InSpan s 0 𝔑 x ∧ ∀ p, InSpan s p first (β.1 * β.2 - x))
  pure_second : ∀ β ∈ second, φ.IsPure q g 0 β
  first_le : ∀ β ∈ first, InSpan s 0 second (β.1 * β.2)
  second_le : ∀ β ∈ second, InSpan s 0 first (β.1 * β.2)
  le_first : ∀ β ∈ 𝔐, InSpan s 0 first (β.1 * β.2)

open Classical in
structure Cornered (f u : Frac Y 𝒰) : Prop where
  rational : f ∈ φ.rational 𝒰
  narrow : u ∈ S Y 𝒰 0
  unit : IsUnit f
  gauss : IsGauss (f⁻¹ * u)
  corners : ∃ g g', ∃ η > 0, ∀ s > 0, ∃ N, ∀ δ > 0, ∃ (L : 𝒜.Line) (𝔉 : Finset (Frac Y 𝒰 × Frac Y 𝒰)),
    𝔉.card ≤ N ∧ 𝒜.IsLine L ∧ (φ.data h).width L = both δ ∧ L ⫫ (f, u) ∧
    (∀ β ∈ 𝔉, β.1 ∈ φ.Hom 1 L ∧ β.2 ∈ S Y 𝒰 0 ∧ IsUnit β.1 ∧ IsUnit β.2 ∧ β ⫫ (f, u)) ∧ 𝔉.Nonempty ∧
      letI 𝔑 := 𝔉.image fun β => (f * β.1, β.2)
      letI 𝔐 := 𝔉.image fun β => (β.1, u * β.2)
      Nonempty (φ.Corner g (δ * η) (δ * s) 𝔑 𝔐) ∧ Nonempty (φ.Corner g' (δ * η) (δ * s) 𝔐 𝔑)

def Flat (Q : Subring (Frac Y 𝒰)) : Prop := ∀ f u, φ.Cornered h f u → Lies Y.sitesᶜ f → IsNarrow Q f

end Mapped
end SteinbergForms.Cover
