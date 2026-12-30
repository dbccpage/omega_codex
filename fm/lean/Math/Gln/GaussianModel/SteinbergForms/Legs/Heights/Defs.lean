import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.Defs
import Gln.GaussianModel.SteinbergForms.Legs.Heights.ReductionsAtInfinity

noncomputable section
namespace SteinbergForms.Legs.Problem
open Abelian Heights MvPowerSeries
open scoped Pointwise

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] (x : Problem V ι α)

def Leads (d : ι →₀ ℕ) (μ : MvPowerSeries ι Qbar →ₗ[Qbar] Qbar) : Prop :=
  ∃ c ≠ 0, ∀ f, x.Vanishes (Finsupp.weight x.weight d) f → μ f = c * coeff d ((Germ.ofMatrix x.frame).pull f)

structure Generators (s : Set (V → MvPowerSeries ι Qbar)) : Prop where
  finite : s.Finite
  span : Submodule.span Qbar s = x.A.Θ x.Λ x.H
  integral : ∀ F ∈ s, ∀ a, IsIntegral ℤ (constantCoeff (F a))

def HeightLe (p₀ : ℕ) (c : ℝ) : Prop :=
  ∃ s K C, x.Generators s ∧ ∀ n > 0, ∀ a (d : ι →₀ ℕ), Finsupp.weight x.weight d < x.order a * (n : ℕ) →
    ∃ μ, x.Leads d μ ∧ (∀ P : QPlace, p₀ < P.p → x.IsIntegralAt P n a μ) ∧
    ∀ F ∈ s ^ n, μ (F (x.site a)) ∈ fieldIntegers K ∧ ∀ e : Qbar →+* ℂ, ‖e (μ (F (x.site a)))‖ ≤ C * Real.exp (c * n)

end SteinbergForms.Legs.Problem
