import Gln.GaussianModel.RankTwo.Multipliers.Balls.Algebra
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Defs
import Gln.GaussianModel.MaassForms.Variety.Cut.Defs

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι) (K X : ∀ n, SubsystemClass (Ω n))

structure IsPart : Prop where
  isOver : ∀ᶠ n in 𝓕.𝒰, (X n).Over (𝓕.const n) (𝓕.field n)
  whole : 𝓕.Rational fun n => (X n).whole

def limShare : ℝ := 𝓕.lim fun n => (X n).share

structure IsIdeal : Prop extends IsPart 𝓕 X where
  share : limShare 𝓕 X = 1

def divisor : NS 𝓕 := (NS.cls 𝓕 fun n => (X n).whole) - limShare 𝓕 X • NS.cls 𝓕 fun n => (X n).sub

def localShare : NS 𝓕 := divisor 𝓕 K - divisor 𝓕 (K + X)

def Flat (P : ∀ n, Sys (Ω n)) (ξ η : NS 𝓕) : Prop := ∀ ⦃M Q : ∀ n, Sys (Ω n)⦄ ⦃σ : ℝ⦄, 𝓕.Over M → 𝓕.Rational Q → 0 < σ →
  (∀ᶠ n in 𝓕.𝒰, Cut.IsQuot (Q n) (P n * M n) ∧ σ * (P n * M n).rank ≤ (Q n).rank) → σ • ξ ≤ σ • NS.cls 𝓕 Q + η

end RankTwoForms.Hybrid
