import Gln.GaussianModel.SteinbergForms.Statement.Rational
import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCovers

noncomputable section
namespace SteinbergForms.Actual
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory SteinbergForms.Statement

def IsStrong {G : Type} [Group G] {n : ℕ} (ρ : G → Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ M, (∀ g, Commute M (ρ (g ^ k)).1) → ∃ c : ℂ, M = c • 1

class HasCovers : Prop where
  out {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {n : ℕ} {F D : Type} [Field F] [NumberField F]
    [DivisionRing D] [Algebra F D] (Λ : Labels N F) {f : Eigenform n F D} : Equipped L → IsAbsolute N → Admissible n F D → f.IsSteinberg → f.Ramanujan →
      ∃ ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ, FiniteCoverTheory.Statement.HasEigenvalues Λ ρ f.satake ∧ IsStrong ρ

end SteinbergForms.Actual
