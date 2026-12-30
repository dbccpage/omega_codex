import Mathlib

open Finset
open scoped Matrix
namespace FontaineMazurTheory.Heights

theorem exists_chain {q : ℕ} (hq : 0 < q) (l : ℕ) : ∃ T : Matrix (Fin l) (Fin l) ℤ, T.det ≠ 0 ∧
    (∀ i, ∑ j, |T i j| ≤ q + 1) ∧ ∀ j, (q : ℤ) ^ l ∣ ∑ i : Fin l, q ^ i.1 * T i j := by
  refine ⟨.of fun i j => (if i = j then q else 0) - if i.1 = j.1 + 1 then 1 else 0, ?_, fun i => ?_, fun j => ?_⟩
  · rw [Matrix.det_of_lowerTriangular]
    · simp [hq.ne']
    · intro i j (lt : i < j)
      simp [lt.ne, show i.1 ≠ j.1 + 1 by omega]
  · refine (sum_le_sum fun j _ => abs_sub _ _).trans ?_
    have : #{j : Fin l | i.1 = j.1 + 1} ≤ 1 := card_le_one.2 fun a ha b hb => by simp at ha hb; omega
    simpa [sum_add_distrib, apply_ite abs] using this
  · simp only [Matrix.of_apply, mul_sub, sum_sub_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun i => (q : ℤ) ^ i * if i = j.1 + 1 then 1 else 0)]
    by_cases lt : j.1 + 1 < l
    · simp [lt, pow_succ]
    · simpa [lt, pow_succ] using pow_dvd_pow (q : ℤ) (not_lt.1 lt)

theorem exists_chains {ι : Type} [Fintype ι] [DecidableEq ι] {q len : ι → ℕ} (hq : ∀ i, 0 < q i) {P : ℕ} [NeZero P]
    (dvd : ∀ i, P ∣ q i ^ len i) :
    ∃ (T : Matrix (Σ i, Fin (len i)) (Σ i, Fin (len i)) ℤ) (R : Matrix ι (Σ i, Fin (len i)) ℤ)
      (ψ : (ι → ZMod P) → (Σ i, Fin (len i)) → ℤ), T.det ≠ 0 ∧ (∀ j k, T j k ≠ 0 → j.1 = k.1) ∧
      (∀ i k, R i k ≠ 0 → i = k.1) ∧ (∀ v z i, ((R *ᵥ (T *ᵥ v + ψ z)) i : ZMod P) = z i) ∧
      ∀ v z k (b : ℤ), 1 ≤ b → (∀ j, |v ⟨k.1, j⟩| ≤ b) → |(T *ᵥ v + ψ z) k| ≤ 3 * (q k.1 * b) := by
  choose T det small kills using fun i => exists_chain (hq i) (len i)
  have block (v) (i j) : (Matrix.blockDiagonal' T *ᵥ v) ⟨i, j⟩ = ∑ k, T i j k * v ⟨i, k⟩ := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single i fun i' ne => by
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ ne.symm]]
    simp
  have digits (i) (z : ZMod P) : ∃ B : Fin (len i) → Fin (q i), ∑ j, (B j).1 * q i ^ j.1 = z.val :=
    (finFunctionFinEquiv.surjective ⟨z.val, z.val_lt.trans_le (Nat.le_of_dvd (pow_pos (hq i) _) (dvd i))⟩).imp
      fun B e => congrArg Fin.val e
  choose B sum using digits
  refine ⟨.blockDiagonal' T, .of fun i k => if i = k.1 then q i ^ k.2.1 else 0, fun z k => (B k.1 (z k.1) k.2).1,
    fun zero => ?_, fun j k ne => by_contra fun h => ne (Matrix.blockDiagonal'_apply_ne _ _ _ h),
    fun i k ne => (ite_ne_right_iff.1 ne).1, fun v z i => ?_, fun v z ⟨i, j⟩ b hb le => ?_⟩
  · obtain ⟨v, ne, zero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 zero
    exact ne (funext fun ⟨i, j⟩ => congrFun (Matrix.eq_zero_of_mulVec_eq_zero (det i) (v := (v ⟨i, ·⟩))
      (funext fun j => (block v i j).symm.trans (congrFun zero _))) j)
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single i fun i' ne => by simp [ne.symm]]
    simp only [Matrix.of_apply, if_true, Pi.add_apply, block, mul_add, sum_add_distrib, Int.cast_add]
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2, zero_add]
    · simpa [mul_comm] using congrArg (Nat.cast : ℕ → ZMod P) (sum i (z i))
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine dvd_sum fun j _ => ?_
    rw [← sum_mul]
    exact (Dvd.dvd.trans (mod_cast dvd i) (kills i j)).mul_right _
  · have h₁ : |∑ k, T i j k * v ⟨i, k⟩| ≤ (q i + 1) * b := by
      grw [abs_sum_le_sum_abs, ← small i j, sum_mul]
      exact sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le k) (abs_nonneg _)
    have h₂ : ((B i (z i) j).1 : ℤ) ≤ q i := mod_cast (B i (z i) j).2.le
    have h₃ : (1 : ℤ) ≤ q i := mod_cast hq i
    rw [Pi.add_apply, block]
    refine (abs_add_le _ _).trans ?_
    rw [Nat.abs_cast]
    nlinarith

theorem exists_chain_length {p E r d : ℕ} {B : ℝ} (hp : 2 ≤ p) (hE : 0 < E) (hr : r ≤ E) (hB : d + 1 + r ≤ B) :
    ∃ e len : ℕ, p ^ e ≤ p * 2 ^ d ∧ E ≤ e * len ∧
      d * Real.log 2 ≤ Real.log p * ((E - r) / len + B ^ 2 / E) := by
  obtain ⟨e, pos, le, upper, lower⟩ : ∃ e, 0 < e ∧ e ≤ d + 1 ∧ p ^ e ≤ p * 2 ^ d ∧ 2 ^ d ≤ p ^ e :=
    ⟨Nat.log p (2 ^ d) + 1, by omega,
      Nat.succ_le_succ ((Nat.log_anti_left one_lt_two hp).trans (Nat.log_pow one_lt_two d).le),
      by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity)),
      (Nat.lt_pow_succ_log_self hp _).le⟩
  refine ⟨e, E / e + 1, upper, (Nat.lt_mul_div_succ _ pos).le, ?_⟩
  have h₁ : d * Real.log 2 ≤ Real.log p * e := by
    rw [mul_comm _ (e : ℝ), ← Real.log_pow, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (mod_cast lower)
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg p))
  have h₂ : (e : ℝ) ≤ d + 1 := mod_cast le
  have h₃ : (0 : ℝ) ≤ r := r.cast_nonneg
  have h₄ : (0 : ℝ) < e := mod_cast pos
  calc (e : ℝ) = (E - r) / (E / e + 1) + e * (e + r) / (E + e) := by field_simp; ring
    _ ≤ _ := add_le_add
      (div_le_div_of_nonneg_left (sub_nonneg.2 (mod_cast hr)) (by positivity)
        (by push_cast; linarith [Nat.cast_div_le (α := ℝ) (m := E) (n := e)]))
      (div_le_div₀ (sq_nonneg B) (by nlinarith) (mod_cast hE) (by linarith))

theorem exists_prime_above_exp {L : ℕ} (hL : 4 ≤ L) :
    ∃ p : ℕ, p.Prime ∧ L < p ∧ L ≤ p * Real.exp (-L) ∧ Real.log p ≤ L ^ 2 := by
  obtain ⟨p, prime, lower, upper⟩ := Nat.exists_prime_lt_and_le_two_mul (8 ^ L) (by positivity)
  refine ⟨p, prime, (Nat.lt_pow_self (by norm_num)).trans lower, ?_, ?_⟩
  · rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_one_pow]
    calc _ ≤ (2 : ℝ) ^ L * 4 ^ L := by
          gcongr
          exacts [mod_cast Nat.lt_two_pow_self.le, by linarith [Real.exp_one_lt_d9]]
      _ ≤ _ := by rw [← mul_pow]; exact_mod_cast lower.le
  · have : p ≤ 2 ^ (L ^ 2) := upper.trans (by
      rw [show 2 * 8 ^ L = 2 ^ (3 * L + 1) by rw [pow_succ', pow_mul]; rfl]
      exact Nat.pow_le_pow_right two_pos (by nlinarith))
    refine (Real.log_le_log (mod_cast prime.pos) (show (p : ℝ) ≤ 2 ^ (L ^ 2) from mod_cast this)).trans ?_
    rw [Real.log_pow, Nat.cast_pow]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

end FontaineMazurTheory.Heights
