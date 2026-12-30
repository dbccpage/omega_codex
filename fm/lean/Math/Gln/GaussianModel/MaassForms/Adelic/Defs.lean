import Gln.GaussianModel.MaassForms.Adelic.CuspSpace
import Gln.GaussianModel.MaassForms.Adelic.CuspVolume

noncomputable section
namespace Maass.Adelic
open Filter Topology MeasureTheory Set InnerProductSpace
open scoped MatrixGroups RealInnerProductSpace
variable (ℓ : ℕ) [Fact ℓ.Prime]

class Decay : Prop where
  value_le {φ : G ℓ → ℝ} : Smooth φ → ∀ n : ℕ, ∃ C, ∀ v (g : G ℓ), |value φ v g| ≤ C * ‖v‖ / alt g ^ n
  isHilbertSchmidt {φ : G ℓ → ℝ} : Smooth φ → IsHilbertSchmidt₃ (op φ)

class Gap : Prop where
  gap : ∃ θ < 1, ∀ f f' : L2 ℓ, FromVertex false f → FromVertex true f' → ∫ x, f x = 0 → |⟪f, f'⟫| ≤ θ * ‖f‖ * ‖f'‖

class NullProfiles : Prop where
  null (ψ : Profile (𝔾 ℓ)) : ∀ ε > 0, ∃ χ ≥ ψ, Smooth χ ∧ OfLevel 1 χ ∧ χ.star = χ ∧ hs (op χ) ≤ ε

class Spectral : Prop extends Decay ℓ, Gap ℓ, NullProfiles ℓ

structure MeanSquareOne (a : ℕ → ℝ) : Prop where
  mean : ∃ C, ∀ s ∈ Ioc (1 : ℝ) 2, |∑' p : Nat.Primes, a p ^ 2 * (p : ℝ) ^ (-s) + Real.log (s - 1)| ≤ C
  share : ∃ c > 0, ∃ᶠ t : ℝ in atTop, ∃ s : Finset Nat.Primes,
    (∀ p ∈ s, Real.log p ∈ Ico t (t + 1) ∧ 1 / 2 ≤ |a p|) ∧ c ≤ ∑ p ∈ s, Real.log p / p

structure Form where
  M : ℕ
  not_dvd : ¬ℓ ∣ M
  a : ℕ → ℝ
  e : H ℓ
  norm_e : ‖e‖ = 1
  fixed : ∀ u ∈ U ℓ M, rep u e = e
  lipschitz : ∃ C, ∀ r : SL(2, ℝ), ‖rep (real r) e - e‖ ≤ C * ∑ i, ∑ j, |(r.1 - 1) i j|
  hecke {p} : p.Prime → ¬p ∣ M * ℓ → heckeOp ℓ M p e = (a p * √p) • e
  limit (c : ℝ) : ∀ ε > 0, ∃ ψ : Profile (𝔾 ℓ), Smooth ψ ∧ OfLevel M ψ ∧ ψ.star = ψ ∧ hs (op ψ - c • rankOne ℝ e e) ≤ ε
  rankin : (∃ C, ∀ p, p.Prime → |a p| ≤ C) → MeanSquareOne a

def PartialRH (a : ℕ → ℝ) : Prop := ∃ (d k N : ℕ) (σ : ℝ) (F : ℂ → ℂ), 0 < d ∧ DifferentiableOn ℂ F {s | 0 < s.re} ∧
  (∀ s, 0 < s.re → F s = 0 → s.re = 1 / 2) ∧ ∀ s : ℂ, σ < s.re →
    HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => (1 - a p * (p : ℂ) ^ (-s) + ((p : ℂ) ^ (-s)) ^ 2)⁻¹ ^ d) (F s / (s - 1) ^ k)

end Maass.Adelic
