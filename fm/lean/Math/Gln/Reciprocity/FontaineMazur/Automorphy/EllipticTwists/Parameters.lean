import Mathlib

noncomputable section

open Polynomial

namespace FontaineMazurTheory.Automorphy.EllipticTwists

variable {k : Type} [CommRing k] (V : WeierstrassCurve k)

def frobeniusTrace : ℤ := Nat.card k - Nat.card {P : k × k // V.toAffine.Equation P.1 P.2}

def normalisedTrace : ℝ := frobeniusTrace V / √(Nat.card k)

def parameters : Multiset ℂ := (X ^ 2 - C (normalisedTrace V : ℂ) * X + 1 : ℂ[X]).roots

theorem exists_parameters : ∃ α β : ℂ, parameters V = {α, β} ∧ α + β = normalisedTrace V ∧ α * β = 1 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((normalisedTrace V : ℂ) ^ 2 - 4) two_pos
  obtain ⟨α, β, sum, prod⟩ : ∃ α β : ℂ, α + β = normalisedTrace V ∧ α * β = 1 :=
    ⟨(normalisedTrace V + d) / 2, (normalisedTrace V - d) / 2, by ring, by linear_combination -hd / 4⟩
  refine ⟨α, β, Eq.trans ?_ (roots_multiset_prod_X_sub_C _), sum, prod⟩
  rw [parameters, ← sum, ← C_1, ← prod]
  congr 1
  simp
  ring

theorem sum_parameters : (parameters V).sum = normalisedTrace V := by
  obtain ⟨α, β, e, sum, -⟩ := exists_parameters V
  simpa [e] using sum

theorem card_parameters : (parameters V).card = 2 := by
  obtain ⟨α, β, e, -⟩ := exists_parameters V
  simp [e]

end FontaineMazurTheory.Automorphy.EllipticTwists
