import Gln.GaussianModel.RankTwo.Statement
import Gln.GaussianModel.Foundations.Statement.HeckeRiemannHypothesis

noncomputable section
namespace Automorphic.Known
open NumberField IsDedekindDomain Filter Topology Complex ComplexConjugate RankTwoForms.Statement
open GaussianFoundations.Statement (Hecke)
variable {F : Type} [Field F] [NumberField F]

def IsPrimitive (ψ : Hecke F) : Prop := ∀ φ : Hecke F, φ.𝔪 ∣ ψ.𝔪 → (∀ 𝔞, IsCoprime 𝔞 ψ.𝔪 → φ.χ 𝔞 = ψ.χ 𝔞) → φ.𝔪 = ψ.𝔪

def logTerm (f : Eigenform F) (m : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : {v // v ∉ S} × ℕ+ → ℂ := fun (v, k) =>
  (‖∑ i ∈ Finset.range (m + 1), (f.α v ^ i * f.β v ^ (m - i)) ^ (k : ℕ)‖ ^ 2 / (k : ℕ) : ℝ) * (v.1.asIdeal.absNorm : ℂ) ^ (-((k : ℕ) * s))

class RankinSelberg : Prop where
  out {F : Type} [Field F] [NumberField F] (f : Eigenform F) : ∀ᶠ S in atTop, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | 0 < s.re} ∧
    (∀ s : ℂ, s.re = 1 → AnalyticAt ℂ G s ∧ G s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → Summable (logTerm f 1 S s) ∧ G s = (s - 1) * exp (∑' x, logTerm f 1 S s x)

end Automorphic.Known
