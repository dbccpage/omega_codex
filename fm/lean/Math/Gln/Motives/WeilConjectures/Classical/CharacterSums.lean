import Mathlib

open Finset
open scoped Classical

namespace Weil
variable {E R σ : Type*} [Field E] [Fintype E] [Fintype σ]

theorem sum_map_pow [Field R] {τ : MulChar E R} (hτ : Function.Injective τ) (u : ℕ) :
    ∑ x : E, τ x ^ u =
      if Fintype.card E - 1 ∣ u then (Fintype.card E : R) - if u ≠ 0 then 1 else 0 else 0 := by
  have trivial_iff : τ ^ u = 1 ↔ Fintype.card E - 1 ∣ u := by
    simp [← FiniteField.forall_pow_eq_one_iff, MulChar.ext_iff, τ.pow_apply_coe, Units.ext_iff,
      ← hτ.eq_iff]
  obtain rfl | hu := eq_or_ne u 0
  · simp
  simp_rw [← τ.pow_apply' hu, ← trivial_iff]
  split_ifs with eq_one
  · simp [eq_one, MulChar.sum_one_eq_card_units, Fintype.card_units, Fintype.card_pos]
  · exact MulChar.sum_eq_zero_of_ne_one eq_one

theorem sum_addChar_dotProduct [Field R] [DecidableEq σ] {e : AddChar E R} (he : e ≠ 1)
    (a : σ → E) : ∑ y, e (y ⬝ᵥ a) = if a = 0 then (Nat.card E : R) ^ Fintype.card σ else 0 := by
  convert (Fintype.prod_sum fun i z ↦ e (z * a i)).symm
  ·
    exact map_prod e.toMonoidHom ..
  ·
    simp [e.sum_mulShift _ (.of_ne_one he), prod_ite_zero, funext_iff]

theorem sum_norm_sq_fourier {e : AddChar E ℂ} (he : e ≠ 1) (u : (σ → E) → ℂ) :
    ∑ y, ‖∑ x, u x * e (y ⬝ᵥ x)‖ ^ 2 = Nat.card E ^ Fintype.card σ * ∑ x, ‖u x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast [← Complex.mul_conj']
  calc _ = ∑ y, ∑ x, ∑ x', u x * star (u x') * e (y ⬝ᵥ (x - x')) := by
        simp [sum_mul_sum, ← e.map_neg_eq_conj, mul_mul_mul_comm (u _) (e _), ← e.map_add_eq_mul,
          sub_eq_add_neg]
    _ = _ := by
        rw [← sum_comm_cycle]
        simp [← mul_sum, sum_addChar_dotProduct he, sub_eq_zero, mul_comm, -dotProduct_sub]

end Weil
