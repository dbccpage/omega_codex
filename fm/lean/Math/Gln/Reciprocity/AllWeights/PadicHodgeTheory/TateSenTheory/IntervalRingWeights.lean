import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs
import Gln.PadicHodgeTheory.DeRham.SenTheory.SenPolynomial

noncomputable section

open Polynomial DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]

def Kills (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) (s : Finset ℤ) (k : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (γ : PadicAbsoluteGaloisGroup₃ p) (ψ : Matrix ι ι ℤ_[p]) (x : ι → Matrix d d (ExtendedRobbaInterval p)),
    (p : ℤ_[p]) ^ 2 ∣ (chi p γ : ℤ_[p]) - 1 → SmallM ψ → (∀ h, chi p h = 1 → ∀ a, DeRhamLocal.star ρ h (x a) - x a ∈ SenAux.tSub p d k) →
    (∀ a, DeRhamLocal.star ρ γ (x a) - ∑ b, (ψ a b : ℚ_[p]) • x b ∈ SenAux.tSub p d k) →
    ∀ a, ∑ b, (aeval ψ (∏ j ∈ s, (X - C ((chi p γ ^ j : ℤ_[p]ˣ) : ℤ_[p]))) a b : ℚ_[p]) • x b ∈ SenAux.tSub p d k

structure Bridge {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Setting p (PadicAbsoluteGaloisGroup₃ p) A) (j : A →+* ExtendedRobbaInterval p) : Prop where
  chi : ∀ g, S.χ g = chi p g
  act : ∀ g a, j (S.σ g a) = g • j a
  zp : ∀ c : ℤ_[p], j (algebraMap ℤ_[p] A c) = algebraMap ℚ_[p] (ExtendedRobbaInterval p) c
  bound : ∃ C : ℝ, ∀ a, ‖j a‖ ≤ C
  dense : ∀ (b : ExtendedRobbaInterval p) (k : ℕ), ∃ (m : ℕ) (a : A), tI p ^ k ∣ (p : ExtendedRobbaInterval p) ^ m * b - j a
  ker : ∀ (k : ℕ) (a : A), tI p ^ k ∣ j a ↔ a ∈ S.I ^ k

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
