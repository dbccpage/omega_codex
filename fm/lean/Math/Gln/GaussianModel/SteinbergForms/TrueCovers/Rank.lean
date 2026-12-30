import Gln.GaussianModel.SteinbergForms.Statement.Algebra
import Gln.GaussianModel.SteinbergForms.Automorphic.Coefficient

noncomputable section
namespace SteinbergForms.Actual
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory SteinbergForms.Statement
open GaussianFoundations.Ideles (Place pnorm)

def translates {G : Type} [Group G] (φ : G → ℂ) : Submodule ℂ (G → ℂ) := .span ℂ (.range fun g h => φ (g * h))

def rank {G : Type} [Group G] (φ : G → ℂ) : ℕ := Module.finrank ℂ (translates φ)

structure Interpolates {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {F : Type} [Field F] [NumberField F]
    (Λ : Labels N F) (φ : Λ.group → ℂ) (a : Place F → ℂ) : Prop where
  coefficient : IsCoefficient φ
  value : ∀ᶠ 𝔭 in cofinite, (pnorm 𝔭).Prime → ∃ u, Λ.IsFrob 𝔭 u ∧ ∀ g, φ (g * u * g⁻¹) = a 𝔭

class RankAtLeast : Prop where
  out {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {n : ℕ} {F D : Type} [Field F] [NumberField F]
    [DivisionRing D] [Algebra F D] {Λ : Labels N F} {f : Eigenform n F D} {φ a} : Equipped L → IsAbsolute N → Admissible n F D → f.IsSteinberg → f.Ramanujan →
      Interpolates Λ φ a → (∀ᶠ v in cofinite, (pnorm v).Prime → ‖a v‖ = ‖∑ i, f.α v i‖) → ∀ S : Subgroup Λ.group, IsOpen (S : Set Λ.group) →
        n ^ 2 ≤ Module.finrank ℂ (Submodule.span ℂ (.range fun g (x : S) => φ (g * x)))
  zero {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {F : Type} [Field F] [NumberField F] {Λ : Labels N F} {φ} :
    Interpolates Λ φ 0 → φ = 0

class RankAtMost : Prop where
  out {L : Lin} [World L] [Integers.Large L] {n : ℕ} {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] {f : Eigenform n F D} :
    Equipped L → Admissible n F D → f.IsSteinberg → f.Ramanujan → Reaches L fun L' _ Θ => Equipped L' ∧
      ∃ (Z : GaussianFoundations.Flow) (N : Integers.Cover Θ Z) (Λ : Labels N F) (φ : _), IsAbsolute N ∧ Interpolates Λ φ (∑ i, f.α · i) ∧ rank φ ≤ n ^ 2

end SteinbergForms.Actual
