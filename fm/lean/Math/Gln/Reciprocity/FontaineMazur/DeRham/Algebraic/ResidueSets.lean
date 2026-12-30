import Gln.Reciprocity.FontaineMazur.Traces.Representation

noncomputable section

open Real Finset FontaineMazurTheory.Traces
open scoped Pointwise

namespace FontaineMazurTheory.DeRham.Algebraic

structure Doubling {G : Type} [AddCommGroup G] (κ : ℝ) (Ψ : Set G) : Prop where
  zero_mem : 0 ∈ Ψ
  exists_cover : ∃ F : Finset G, log #F ≤ κ ∧ Ψ - Ψ ⊆ F + Ψ

variable {ℓ n : ℕ}

structure IsSeed (κ : ℝ) (Ψ : Set (ZMod (ℓ ^ n))) : Prop extends Doubling κ Ψ where
  exists_level : ∃ k : ℕ, 2 * k ≤ n ∧ k * log ℓ ≤ log Ψ.ncard + κ ∧
    ∀ x ∈ Ψ, ∀ y ∈ Ψ, (ℓ : ZMod (ℓ ^ n)) ^ k ∣ x - y → x = y

def gain [Fact ℓ.Prime] (a : ℤ_[ℓ]) (Ψ Ξ : Set (ZMod (ℓ ^ n))) : ℝ :=
  log (Ξ + PadicInt.toZModPow n a • Ψ).ncard - log Ξ.ncard

structure IsStable (R : Rep) (C : ℕ) (Λ J : ℝ) (a : ℕ → ℤ_[R.ℓ]) (Ψ : Set (ZMod (R.ℓ ^ n))) : Prop where
  large : C + 2 ≤ Λ
  pow_le : Λ ^ C ≤ n
  div_le : n / Λ ≤ J
  isSeed : IsSeed (n / Λ ^ C) Ψ
  gain_le : ∀ p, R.Good p → p ≤ n ^ C → gain (a p) Ψ Ψ ≤ J

end FontaineMazurTheory.DeRham.Algebraic
