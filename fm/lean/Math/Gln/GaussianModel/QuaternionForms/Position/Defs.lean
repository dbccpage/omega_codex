import Gln.GaussianModel.QuaternionForms.Position.Density
import Gln.GaussianModel.QuaternionForms.Disc.Defs

noncomputable section
namespace QuaternionForms
open Set MeasureTheory Quaternion
open scoped ENNReal

variable {F E D ι : Type} [VField F] [VComplete F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}
  {c : Const F →ᵣ 𝒪 E}

variable (D) in
def unequal (a b : ℍ) : Set D := {σ | expo σ * ‖a‖ ^ 2 ≠ ‖b‖ ^ 2}

structure Shape.Rigid (Z : Shape D) : Prop where
  bot : Z.H = ⊥
  span : Submodule.span ℝ (Subtype.val '' (Z.image (inertia D) : Set S3)) = ⊤

namespace PreDisc
variable (Δ : PreDisc S) (Z : Shape D)

structure Places (x : ι → Point c) (a : ι → ℍ) : Prop where
  ne_zero (i) : a i ≠ 0
  depth (i) : (x i).depth = .ofReal (‖a i‖ ^ 2)⁻¹
  green (i j) : (Δ.green (x i) (x j)).restrict (unequal D (a i) (a j)) = (Z.measure (a i) (a j)).restrict (unequal D (a i) (a j))

def Obeys : Prop := ∀ ⦃E ι : Type⦄ [VField E] ⦃c : Const F →ᵣ 𝒪 E⦄ (x : ι → Point c), (∀ i, (x i).depth ≠ 0) → (∀ i, (x i).depth ≠ ⊤) →
  ∃ a, Δ.Places Z x a

def Fills : Prop := ∀ ⦃ι : Type⦄ (a : ι → ℍ), (∀ i, a i ≠ 0) →
  ∃ (E : Type) (_ : VField E) (_ : VComplete E) (c : Const F →ᵣ 𝒪 E) (x : ι → Point c), Δ.Places Z x a

end PreDisc
end QuaternionForms
