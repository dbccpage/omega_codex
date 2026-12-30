import Gln.GaussianModel.QuaternionForms.Statement.Discs

noncomputable section
namespace QuaternionForms
open Quaternion MeasureTheory
open scoped ENNReal

namespace Newton

abbrev SU2 := Metric.sphere (0 : ℍ) 1

variable (H : Subgroup SU2)

abbrev units : Subgroup ℍˣ := H.map (unitSphereToUnits ℍ)

abbrev Cone := ℍˣ ⧸ units H

abbrev Nor : Subgroup ℍˣ := Subgroup.normalizer (units H)

def potential [CompactSpace H] (a b : Cone H) : ℝ≥0∞ :=
  letI := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  ∫⁻ h : H, (‖(a.out : ℍ) - b.out * (h : ℍ)‖ₑ ^ 2)⁻¹ ∂Measure.haarMeasure ⊤

end Newton

open Newton in
def TheoremB : Prop :=
  ∀ (F D : Type) [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (S : Scaling F D) (Δ : DiscComparison.Disc S),
  ∃ (H : Subgroup SU2) (_ : CompactSpace H) (u : D →* Nor H ⧸ (units H).subgroupOf (Nor H)), Continuous u ∧
    ∀ (E : Type) [VField E] [VComplete E] (c : Const F →ᵣ 𝒪 E), ∃ a : Point c → Newton.Cone H, ∀ x : Point c, x.depth ≠ 0 → x.depth ≠ ∞ →
      x.depth = (‖((a x).out : ℍ)‖ₑ ^ 2)⁻¹ ∧ (∀ σ, a (S.move σ x) = ((a x).out * ((u σ).out : ℍˣ)⁻¹ : ℍˣ)) ∧
      ∀ y : Point c, y.depth ≠ 0 → y.depth ≠ ∞ →
        (Δ.green x y).restrict {σ | (S.move σ y).depth ≠ x.depth} =
          ((haar D).withDensity fun σ => potential H (a x) (a (S.move σ y))).restrict {σ | (S.move σ y).depth ≠ x.depth}

end QuaternionForms
