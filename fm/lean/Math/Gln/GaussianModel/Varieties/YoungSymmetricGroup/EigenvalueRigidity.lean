import Gln.GaussianModel.Varieties.YoungSymmetricGroup.CycleProducts

noncomputable section

namespace GaussianVarieties.Young
open Finset Polynomial Complex Filter Topology

variable {ι : Type*} [Fintype ι] {w : ι → ℕ}

theorem exists_perm {x y : ι → ℂ} (d : ℂ → ℕ) (hx : ∀ i, x i ≠ 0 ∧ d (x i) = w i) (hy : ∀ i, y i ≠ 0 ∧ d (y i) = w i)
    (h : ∀ k ≤ 2 * Fintype.card ι, power w x (k + 1) = power w y (k + 1)) : ∃ π : Equiv.Perm ι, ∀ i, y (π i) = x i := by
  refine ⟨_, Equiv.ofFiberEquiv_map fun z => Fintype.equivOfCardEq ?_⟩
  obtain rfl | z0 := eq_or_ne z 0
  · simp [hx, hy]
  let S := univ.image x ∪ univ.image y
  let P := Lagrange.nodal (S.erase z) id
  have deg : P.natDegree < 2 * Fintype.card ι + 1 := by
    grw [Lagrange.natDegree_nodal, card_erase_le, card_union_le, card_image_le, card_image_le, card_univ]; omega
  have (x : ι → ℂ) (m : ∀ i, x i ∈ S) (e : ∀ i, d (x i) = w i) :
      Fintype.card {i // x i = z} * ((-1) ^ d z * z * P.eval z) = ∑ k ∈ range (2 * Fintype.card ι + 1), P.coeff k * power w x (k + 1) := calc
    _ = ∑ i, (-1) ^ w i * x i * P.eval (x i) := by
      rw [Fintype.card_subtype, ← sum_boole, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      exacts [by simp [← e, h], by simp [show P.eval (x i) = 0 from Lagrange.eval_nodal_at_node (v := id) (mem_erase.2 ⟨h, m i⟩)]]
    _ = _ := by simp only [eval_eq_sum_range' deg, power, mul_sum]; rw [sum_comm]; congr! 2; ring
  refine Nat.cast_injective (mul_right_cancel₀ ?_ (((this x (by simp [S]) (hx · |>.2)).trans ?_).trans (this y (by simp [S]) (hy · |>.2)).symm))
  exacts [by simp [z0, P, Lagrange.eval_nodal, prod_eq_zero_iff, sub_eq_zero], sum_congr rfl fun k m => by rw [h k (mem_range_succ_iff.1 m)]]

theorem eq_exp_div {z u v : ℂ} {a b : ℕ} (c : a.Coprime b) (a0 : a ≠ 0) (hu : z ^ a = exp u) (hv : z ^ b = exp v) (lu : ‖b * u‖ ≤ 1 / 4)
    (lv : ‖a * v‖ ≤ 1 / 4) : z = exp (u / a) := by
  have inv {u : ℂ} (l : ‖u‖ ≤ 1 / 4) : log (exp u) = u := by
    have := abs_le.1 ((abs_im_le_norm u).trans l)
    apply log_exp <;> linarith [Real.two_le_pi]
  have e : b * u = a * v := by rw [← inv lu, ← inv lv, exp_nat_mul, exp_nat_mul, ← hu, ← hv, pow_right_comm]
  rw [← div_eq_one_iff_eq (exp_ne_zero _), ← pow_eq_one_iff_of_coprime c]
  simp [div_pow, hu, hv, ← exp_nat_mul, ← mul_div_assoc, e, a0]

variable (w) in
def Near (x : ι → ℂ) (N : ℕ → ℂ) (n : ℕ) (ε : ℝ) (j : ℕ) : Prop :=
  ∃ u : ι → ℂ, (∀ i, ‖u i‖ ≤ ε) ∧ ∀ k > 0, k ≤ n → N (j * k) = power w (fun i => x i ^ j * exp (u i)) k

variable (w) in
theorem exists_expand : ∃ n, ∃ ε > 0, ∀ (x : ι → ℂ) (N : ℕ → ℂ), ∀ ρ ≥ 3, (∀ i, ‖x i‖ = ρ ^ w i) →
    (∀ j > 0, Near w x N n ε j) → ∀ j > 0, N j = power w x j := by
  classical
  obtain ⟨S, prime, card⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq (Fintype.card (Equiv.Perm ι) + 1)
  obtain ⟨L, L0, le⟩ := S.bddAbove.exists_ge 1
  refine ⟨L * (2 * Fintype.card ι + 1), 1 / 4 / L, by positivity, fun x N ρ ρ3 hx H => ?_⟩
  have ρ0 : 0 < ρ := by positivity
  have x0 (i) : x i ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; positivity)
  have deg {j : ℕ} (j0 : 0 < j) {u : ℂ} (l : ‖u‖ ≤ 1 / 4) (i) : x i ^ j * exp u ≠ 0 ∧ ⌊Real.log ‖x i ^ j * exp u‖ / (j * ρ.log) + 1 / 2⌋₊ = w i := by
    have : 1 ≤ j * ρ.log := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 j0) ((Real.le_log_iff_exp_le ρ0).2 (Real.exp_one_lt_three.le.trans ρ3))
    have b := abs_le.1 (show |u.re / (j * ρ.log)| ≤ 1 / 4 by grw [abs_div, ← le_abs_self (j * ρ.log), ← this, div_one, abs_re_le_norm, l])
    rw [norm_mul, norm_pow, hx, norm_exp, Real.log_mul (by positivity) (by positivity), Real.log_exp, pow_right_comm, Real.log_pow, Real.log_pow, add_div,
      mul_div_cancel_right₀ _ (by positivity)]
    exact ⟨by simp [x0], Nat.floor_eq_on_Ico _ _ ⟨by linarith, by linarith⟩⟩
  have half {ε : ℝ} (l : ε ≤ 1 / 4 / L) (H : ∀ j > 0, Near w x N (L * (2 * Fintype.card ι + 1)) ε j) (j) (j0 : j > 0) :
      Near w x N (L * (2 * Fintype.card ι + 1)) (ε / 2) j := by
    have small {a} (m : a ∈ S) {u : ℂ} (h : ‖u‖ ≤ ε) : ‖a * u‖ ≤ 1 / 4 := by
      grw [norm_mul, Complex.norm_natCast, le a m, h, l, mul_div_cancel₀ _ (by positivity)]
    obtain ⟨u, lu, hu⟩ := H j j0
    have pos (a : S) := Nat.mul_pos j0 (prime a.2).pos
    choose v lv hv using fun a => H _ (pos a)
    have (a : S) : ∃ π : Equiv.Perm ι, ∀ i, w (π i) = w i ∧ (x (π i) ^ j * exp (u (π i)) / x i ^ j) ^ a.1 = exp (v a i) := by
      have A i := deg (pos a) (u := v a i) (by grw [lv, l, div_le_self (by norm_num) (Nat.one_le_cast.2 L0)]) i
      have B i := deg (pos a) (small a.2 (lu i)) i
      refine (exists_perm (fun z => ⌊Real.log ‖z‖ / ((j * a : ℕ) * ρ.log) + 1 / 2⌋₊) A B fun k l => ?_).imp fun π h i =>
        ⟨by rw [← (B _).2, h, (A _).2], by simp [div_pow, mul_pow, ← pow_mul, ← exp_nat_mul, h, x0]⟩
      rw [← hv a _ k.succ_pos (by nlinarith), mul_assoc, hu _ (Nat.mul_pos (prime a.2).pos k.succ_pos) (Nat.mul_le_mul (le _ a.2) (by omega))]
      simp only [power, pow_mul, exp_nat_mul, mul_pow]
    choose π hw h using this
    obtain ⟨a, b, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt π (by simp [card])
    have (i : ι) := eq_exp_div ((Nat.coprime_primes (prime a.2) (prime b.2)).2 (by simpa)) (prime a.2).ne_zero (h a i) (e ▸ h b i) (small b.2 (lv ..)) (small a.2 (lv ..))
    refine ⟨fun i => v a i / a.1, fun i => ?_, fun k k0 l => (hu k k0 l).trans ((Equiv.sum_comp (π a) _).symm.trans ?_)⟩
    · grw [norm_div, Complex.norm_natCast, ← (prime a.2).two_le, lv]; rfl
    · simp [power, hw, ← this, mul_div_cancel₀, x0]
  have all (t : ℕ) : ∀ j > 0, Near w x N (L * (2 * Fintype.card ι + 1)) (1 / 4 / L / 2 ^ t) j := by
    induction t with
    | zero => simpa using H
    | succ t h => rw [pow_succ, ← div_div]; exact half (div_le_self (by positivity) (one_le_pow₀ one_le_two)) h
  intro j j0
  choose u l h using fun t => all t j j0
  have t : Tendsto u atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => squeeze_zero_norm (l · i) ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop _)
  have c : Continuous fun u : ι → ℂ => power w (fun i => x i ^ j * exp (u i)) 1 := by unfold power; fun_prop
  simpa [power] using ((c.tendsto _).comp t).congr fun t => (h t 1 one_pos (by nlinarith)).symm

end GaussianVarieties.Young
