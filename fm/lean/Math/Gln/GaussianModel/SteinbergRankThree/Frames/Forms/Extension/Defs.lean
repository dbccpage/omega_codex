import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Defs

noncomputable section

namespace SteinbergRankThree.Lam.Extension

open Maass Half Filter
open scoped NNReal

variable [Datum] {σ : Scale} {ι : Type}

structure Distant (S : Set (GL (Fin 3) ℚ_[ℓ])) : Prop where
  pairwise : S.Pairwise fun γ δ => ∀ z, graphSpread ≤ spread (γ • z) (δ • z)
  gap_eq : ∀ γ ∈ S, ∀ z, gap (γ • z) z = 1

def otherGap (S : Set (GL (Fin 3) ℚ_[ℓ])) (y z : Hs) : ℝ≥0 := ∏ᶠ γ ∈ S, gap (γ • y) z

@[irreducible] def extensionWidthCost (k : ℕ) : ℕ := (graphCostWidth + 12) * (k + 3 * (graphCostWidth + 12) + 6) + 1

def moved (k : ℕ) (S : Set (GL (Fin 3) ℚ_[ℓ])) (a : ι) (B : Finset ι) (t u : ℝ) (v : ι → ℝ) (i : σ) (z : ι → Hs) : ℝ≥0 :=
  canon (z a) ^ expo u i *
    ∏ b ∈ B, size (extensionWidthCost k * t) i * canon (z b) ^ expo (v b) i * (otherGap S (z a) (z b) / spread (z a) (z b) ^ k) ^ expo t i

variable [Fintype ι] [DecidableEq ι]

def starIdeal (𝕜 : Coef) (a : ι) (B : Finset ι) (n : ℕ) : Submodule 𝕜.int ((ι → Hs) → Cl) :=
  .span _ {f | IsFn 𝕜 f ∧ ∃ b ∈ B, a ≠ b ∧ taylorAlong n b (· a) f = 0}

def Extends (𝕜 : Coef) (a : ι) (B : Finset ι) (t : ℝ) (ρ τ : σ → (ι → Hs) → ℝ≥0) : Prop := ∀ R, ∀ᶠ i in σ.𝒰, ∀ ε > 0,
  Sec 𝕜 (region _ R) (ρ i) ≤ Sec 𝕜 (region _ R) (τ i) ⊔ starIdeal 𝕜 a B (expo t i) ⊔ Sec 𝕜 (region _ R) fun _ => ε

end SteinbergRankThree.Lam.Extension
