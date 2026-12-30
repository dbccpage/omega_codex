import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.MumfordTateComplexity.PeriodStatements
set_option autoImplicit false
noncomputable section
namespace MumfordTateComplexity
open Matrix Complex

def C3n : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 1 R₀ ∧
  ∀ (d : ℕ) (η s : ℝ), 0 ≤ η → 0 < s → ∃ M : ℕ, 0 < M ∧
  2 * 2 ^ n * d * (Real.log (2 * M ^ n + 1) + η) + Real.log 3 < M ^ 2 / (90 * s) ∧
  (2 * M ^ n : ℝ) ≤ (d + η + s + 2) ^ c
def EffectivePeriodTheorem : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelEffective.Big R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' : ℕ) (ω : ι → ℤ) (W : Submodule ℝ (ι → ℝ)), IsNormalThetaFunction E J θ → Dom k θ η →
  0 < N' → (∀ a : ι → ℤ, N' • a ∈ L) → (∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) → ω ∈ L → ω ≠ 0 →
  Gal E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L) → IsLeast (Through J (zv ω)) W →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + nsq E J (zv ω) + 2) ^ c ∧
    ∀ w ∈ W, ∀ w' ∈ W, Dual E L w → Dual E L w' → ∃ z : ℤ, δ * om E w w' = z

end MumfordTateComplexity
