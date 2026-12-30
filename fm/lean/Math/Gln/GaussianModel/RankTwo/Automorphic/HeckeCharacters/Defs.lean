import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.LogarithmicDerivative
import Gln.GaussianModel.RankTwo.Automorphic.Defs
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic.Abelian
open NumberField Real
variable {F : Type} [Field F] [NumberField F] (c : Place F → Circle)

def weight (x : ℝ) (𝔫 : Ideal (𝓞 F)) : ℂ := GaussianFoundations.HeckeCharacters₂.onIdeals c 𝔫 * bump (2 * (x - log 𝔫.absNorm))

def Cancels : Prop := ∀ σ > (1 / 4 : ℝ), ∃ (A : ℕ) (C : ℝ), ∀ (ψ : Hecke F) {R : ℝ} (x : ℝ), 2 ≤ R → Conductor.Within ψ R →
  ‖∑ 𝔫 ∈ ideals F (exp (x + 1)), weight c x 𝔫 * ψ.χ 𝔫‖ ≤ C * exp (x / 4 + σ * log ψ.𝔪.absNorm) * R ^ A

end Automorphic.Abelian
