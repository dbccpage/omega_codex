import Gln.Reciprocity.FontaineMazur.Fibres.Defs
import Gln.Reciprocity.FontaineMazur.Primes.Density

noncomputable section

open Finset Real
open scoped BigOperators

namespace FontaineMazurTheory.Fibres

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) {W : Bundle Λ}

def meanPairing (p : ℕ) (δ : ℝ) (η w : K → RealFiltration W.Sub) : ℝ :=
  (𝔼 κ, ∑ g, pairing (δ • V p g) (η κ) (w (g⁻¹ * κ))) / (δ * log p)

def gain (b : ℝ) (z : Marking K W) (w : K → RealFiltration W.Sub) (y : ℝ) (p : ℕ) : ℝ :=
  meanPairing V p (b * exp y) (eta V b z (y + log p)) w

variable (W) in
def HasVariation (C : ℕ) (γ : ℝ) : Prop :=
  ∀ ⦃b M : ℝ⦄ ⦃z : Marking K W⦄ ⦃w : K → RealFiltration W.Sub⦄, 0 < b → γ ≤ M → HasSize b M z →
    (∀ κ, (w κ).IsBounded M) → (∀ κ, HtLE (w κ) (b * M)) → ∀ y ∈ Set.Icc (-log M) 0,
    ∃ g : ℝ, ∀ X ≥ M ^ C, ∑ p ∈ Primes.between X (exp 1 * X), log p / p * |gain V b z w y p - g| ≤ 1 / M

def energy (y : RealFiltration W.Sub) : ℝ := ‖y.translate 1‖ ^ 2 / 2

def primesIn (a c : ℝ) : Finset ℕ := (Ico ⌈exp a⌉₊ ⌈exp c⌉₊).filter Nat.Prime

theorem mem_primesIn {a c : ℝ} {p : ℕ} : p ∈ primesIn a c ↔ p.Prime ∧ a ≤ log p ∧ log p < c := by
  rw [primesIn, mem_filter, and_comm]
  refine and_congr_right fun hp => ?_
  have : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [mem_Ico, Nat.ceil_le, Nat.lt_ceil, le_log_iff_exp_le this, log_lt_iff_lt_exp this]

end FontaineMazurTheory.Fibres
