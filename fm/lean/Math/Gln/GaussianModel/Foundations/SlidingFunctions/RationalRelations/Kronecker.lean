import Mathlib

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Relations
open Finset Real Filter
variable {A J I I' : Type} [Fintype A] [Fintype J] [Fintype I] [Fintype I']

def circleCharacter (x : UnitAddCircle) : ℂ := AddCircle.toCircle x

@[simp] theorem circleCharacter_zero : circleCharacter 0 = 1 := by simp [circleCharacter]
@[simp] theorem norm_circleCharacter (x) : ‖circleCharacter x‖ = 1 := by simp [circleCharacter]
theorem circleCharacter_add (x y) : circleCharacter (x + y) = circleCharacter x * circleCharacter y := by simp [circleCharacter, AddCircle.toCircle_add]
theorem wave_zsmul_eq_zpow (n : ℤ) (x) : circleCharacter (n • x) = circleCharacter x ^ n := by simp [circleCharacter, AddCircle.toCircle_zsmul]
theorem wave_ne_zero (x) : circleCharacter x ≠ 0 := by simp [circleCharacter]

theorem circleCharacter_sum (x : J → UnitAddCircle) : circleCharacter (∑ j, x j) = ∏ j, circleCharacter (x j) := by
  induction (univ : Finset J) using Finset.cons_induction <;> simp [circleCharacter_add, *]

theorem re_wave_le_one_sub (x) : (circleCharacter x).re ≤ 1 - 8 * ‖x‖ ^ 2 := by
  induction x using QuotientAddGroup.induction_on with | H x
  have e : (circleCharacter x).re = cos (2 * π * (x - round x)) := by
    rw [circleCharacter, AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← cos_sub_int_mul_two_pi _ (round x)]
    congr 1; ring
  rw [e, UnitAddCircle.norm_eq, sq_abs]
  refine (cos_le_one_sub_mul_cos_sq ?_).trans_eq (by field_simp; ring)
  rw [abs_mul, abs_of_pos two_pi_pos]
  nlinarith [abs_sub_round x, pi_pos]

def kernel (c : I → ℝ) (n : I → ℤ) (x : UnitAddCircle) : ℂ := ∑ i, c i * circleCharacter (n i • x)

theorem duality [DecidableEq A] [DecidableEq J] (c : I → ℝ) (n) (c' : I' → ℝ) (n') (v : A → J → UnitAddCircle) (t : J → UnitAddCircle) :
    ∑ m : J → I, ↑(∏ j, c (m j)) * (circleCharacter (-∑ j, n (m j) • t j) * ∏ a, kernel c' n' (∑ j, n (m j) • v a j)) =
      ∑ q : A → I', ↑(∏ a, c' (q a)) * ∏ j, kernel c n (∑ a, n' (q a) • v a j - t j) := by
  simp only [kernel, Fintype.prod_sum, prod_mul_distrib, ← circleCharacter_sum, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun q _ => sum_congr rfl fun m _ => ?_)
  have : ∑ j, n (m j) • (∑ a, n' (q a) • v a j - t j) = -∑ j, n (m j) • t j + ∑ a, n' (q a) • ∑ j, n (m j) • v a j := by
    simp only [smul_sub, sum_sub_distrib, smul_sum, smul_comm (n _), neg_add_eq_sub]
    rw [sum_comm]
  rw [this, circleCharacter_add]; push_cast; ring

theorem exists_peak (H : ℕ) : ∃ (c : Fin (2 * H + 1) → ℝ) (n : _ → ℤ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ (∀ i, |n i| ≤ H) ∧
    (∃ i, n i = 0 ∧ 1 ≤ (2 * H + 1) * c i) ∧ ∀ x, ‖kernel c n x‖ ≤ exp (-(4 * ‖x‖ ^ 2)) ^ H := by
  refine ⟨fun i => (2 * H).choose i / 4 ^ H, fun i => i.1 - H, fun i => by positivity, ?_, fun i => abs_le.2 (by simp only; omega),
    ⟨⟨H, by omega⟩, by simp, ?_⟩, fun x => ?_⟩
  · rw [← sum_div, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range, Nat.sum_range_choose, pow_mul]; simp
  · rw [← mul_div_assoc, one_le_div (by positivity)]; exact mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom H
  have z := wave_ne_zero x
  calc _ = ‖(circleCharacter x + 1) ^ (2 * H) / (4 * circleCharacter x) ^ H‖ := by
        rw [add_pow, sum_range, sum_div, kernel]
        congr 2 with i
        simp [wave_zsmul_eq_zpow, zpow_sub₀ z]; ring
    _ = (‖circleCharacter x + 1‖ ^ 2 / 4) ^ H := by simp [pow_mul, div_pow]
    _ ≤ _ := by
        gcongr
        rw [Complex.sq_norm, Complex.normSq_add]
        simp [← Complex.sq_norm]
        linarith [re_wave_le_one_sub x, add_one_le_exp (-(4 * ‖x‖ ^ 2))]

theorem exists_fejer {R : ℕ} (p : 0 < R) : ∃ (c : Fin R × Fin R → ℝ) (n : _ → ℤ) (φ : _ → ℝ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ (∀ i, |n i| ≤ R) ∧
    φ 0 = 1 ∧ ∀ x, kernel c n x = φ x ∧ 0 ≤ φ x ∧ φ x ≤ 1 ∧ φ x * R * ‖x‖ ≤ 1 := by
  have r : (0 : ℝ) < R := by positivity
  refine ⟨fun _ => (R ^ 2)⁻¹, fun i => i.1.1 - i.2.1, fun x => (‖∑ i ∈ range R, circleCharacter x ^ i‖ / R) ^ 2, fun _ => by positivity, by simp; field_simp,
    fun i => abs_le.2 (by simp only; omega), by simp [p.ne'], fun x => ?_⟩
  have le : ‖∑ i ∈ range R, circleCharacter x ^ i‖ / R ≤ 1 := (div_le_one r).2 ((norm_sum_le ..).trans (by simp))
  refine ⟨?_, by positivity, pow_le_one₀ (by positivity) le, ?_⟩
  · push_cast
    rw [div_pow, ← Complex.mul_conj', sum_range, map_sum, sum_mul_sum, kernel, ← mul_sum, div_eq_inv_mul]
    simp [Fintype.sum_prod_type, wave_zsmul_eq_zpow, zpow_sub₀ (wave_ne_zero x), ← Complex.inv_eq_conj, div_eq_mul_inv]
  have a : ‖∑ i ∈ range R, circleCharacter x ^ i‖ * ‖circleCharacter x - 1‖ ≤ 2 := by rw [← norm_mul, geom_sum_mul]; exact (norm_sub_le ..).trans (by norm_num)
  have b : 2 * ‖x‖ ≤ ‖circleCharacter x - 1‖ := le_of_sq_le_sq (by
    rw [Complex.sq_norm, Complex.normSq_sub]
    simp [← Complex.sq_norm]
    nlinarith [re_wave_le_one_sub x]) (norm_nonneg _)
  beta_reduce
  grw [pow_le_of_le_one (by positivity) le two_ne_zero, div_mul_cancel₀ _ r.ne']
  grw [← b] at a
  linarith

variable (A J) in
theorem kronecker : ∀ᶠ G : ℕ in atTop, ∀ (v : A → J → UnitAddCircle) (t : J → UnitAddCircle) (Q : ℕ), 0 < Q →
    (∀ m : J → ℤ, (∀ j, |m j| ≤ G ^ 3) → (∀ a, Q * ‖∑ j, m j • v a j‖ < 1) → ∑ j, m j • t j = 0) →
      ∃ q : A → ℤ, (∀ a, |q a| ≤ Q * (2 * G ^ (4 * Fintype.card J))) ∧ ∀ j, G * dist (∑ a, q a • v a j) (t j) ≤ 1 := by
  classical
  filter_upwards [eventually_ge_atTop 3, tendsto_natCast_atTop_atTop.eventually
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * Fintype.card J)).eventually_lt_const one_half_pos)] with G three big v t Q pos h
  obtain ⟨c, n, c0, c1, small, ⟨i, zero, peak⟩, decay⟩ := exists_peak (G ^ 3)
  obtain ⟨c', n', φ, c0', c1', small', one, f⟩ := exists_fejer (R := Q * (2 * G ^ (4 * Fintype.card J))) (by positivity)
  choose e φ0 φ1 φ2 using f
  push_cast at small small' φ2 peak
  by_contra! no
  set B : ℝ := G ^ (4 * Fintype.card J) with hB
  have B0 : 0 < B := by positivity
  let I := Fin (2 * G ^ 3 + 1)
  let a (m : J → I) : ℝ := (circleCharacter (-∑ j, n (m j) • t j)).re * ∏ a, φ (∑ j, n (m j) • v a j)
  have upper : ∑ m : J → I, (∏ j, c (m j)) * a m ≤ exp (-G) := by
    have d := congrArg Complex.re (duality c n c' n' v t)
    simp only [e, ← Complex.ofReal_prod, Complex.re_sum, Complex.re_ofReal_mul, Complex.re_mul_ofReal] at d
    refine d.trans_le ((sum_le_sum (g := fun q => (∏ a, c' (q a)) * exp (-G)) fun q _ => ?_).trans (by simp [← sum_mul, ← Fintype.prod_sum, c1']))
    obtain ⟨j, far⟩ := no (fun a => n' (q a)) fun _ => small' _
    refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ?_) (prod_nonneg fun _ _ => c0' _)
    rw [norm_prod, ← mul_prod_erase _ _ (mem_univ j)]
    refine (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (by simp) fun _ _ =>
      (decay _).trans (pow_le_one₀ (exp_pos _).le (by simp)))).trans ((decay _).trans ?_)
    rw [← exp_nat_mul, exp_le_exp, ← dist_eq_norm]
    push_cast
    nlinarith [one_le_pow₀ (n := 2) far.le, G.cast_nonneg (α := ℝ)]
  have lower (m) : 0 ≤ 2 * B * a m + 1 := by
    have p : 0 ≤ ∏ a, φ (∑ j, n (m j) • v a j) := prod_nonneg fun _ _ => φ0 _
    by_cases! near : ∀ a, Q * ‖∑ j, n (m j) • v a j‖ < 1
    · simp only [a, h _ (fun _ => small _) near, neg_zero, circleCharacter_zero, Complex.one_re]; positivity
    obtain ⟨b, far⟩ := near
    have : ∏ a, φ (∑ j, n (m j) • v a j) ≤ φ (∑ j, n (m j) • v b j) := by
      rw [← mul_prod_erase _ _ (mem_univ b)]
      exact mul_le_of_le_one_right (φ0 _) (prod_le_one₀ (fun _ _ => φ0 _) fun _ _ => φ1 _)
    have r := (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_circleCharacter (-∑ j, n (m j) • t j)).le)).1
    have : -φ (∑ j, n (m j) • v b j) ≤ a m := by simp only [a]; nlinarith only [this, r, p]
    nlinarith only [this, B0, φ2 (∑ j, n (m j) • v b j), mul_le_mul_of_nonneg_left far (mul_nonneg (φ0 (∑ j, n (m j) • v b j)) B0.le)]
  have s := single_le_sum (fun (m : J → I) _ => mul_nonneg (prod_nonneg (s := univ) fun j _ => c0 (m j)) (lower m)) (mem_univ fun _ => i)
  simp only [show a (fun _ => i) = 1 by simp [a, zero, one], mul_add, sum_add_distrib, mul_left_comm _ (2 * B), ← mul_sum, mul_one,
    ← Fintype.prod_sum, I, c1, prod_const, one_pow, card_univ] at s
  have : 1 ≤ B * c i ^ Fintype.card J := by
    rw [hB, pow_mul, ← mul_pow]
    refine one_le_pow₀ (peak.trans (mul_le_mul_of_nonneg_right ?_ (c0 _)))
    norm_cast
    nlinarith only [three, Nat.one_le_pow 3 G (by omega)]
  nlinarith only [this, s, upper, big, B0, pow_nonneg (c0 i) (Fintype.card J)]

end GaussianFoundations.SlidingFunctions.Relations
