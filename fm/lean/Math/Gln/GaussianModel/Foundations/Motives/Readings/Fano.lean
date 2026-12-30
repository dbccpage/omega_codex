import Gln.GaussianModel.Foundations.Motives.Readings.Basic

noncomputable section
namespace GaussianFoundations.Motives
open Set Function MeasureTheory Real
variable {I A α β B : Type} [Fintype A] [Nontrivial A] [MeasurableSpace A] [MeasurableSingletonClass A] {k : (I → A) → α} {ε : ℝ}

theorem Finitary.unif_pos (h : Finitary k) (x) : 0 < unif.real {y | k y = k x} := by
  obtain ⟨T, d⟩ := h
  exact lt_of_lt_of_le (by rw [(Reads.digits T).fibre x]; positivity) (measureReal_mono (s₁ := {y : I → A | T.restrict y = T.restrict x})
    fun _ e => d (restrict_eq_iff_eqOn.1 e))

theorem condEntropy_le [Fintype B] {a : (I → A) → B} (h : Finitary a) (h' : Finitary k) {w : B → ℝ} (p : ∀ b, 0 < w b) :
    condEntropy a k ≤ (∑ b, w b - 1 - ∫ x, log (w (a x)) ∂unif) / log (Fintype.card A) := by
  let r (v : B × α) := unif.real {y | k y = v.2} / unif.real {y | (a y, k y) = v}
  have f := h.pair h'
  have i (F : B × α → ℝ) := (f.map F).integrable
  have : ∫ x, w (a x) * r (a x, k x) ∂unif ≤ ∑ b, w b := by
    rw [f.integral_eq (s := .univ ×ˢ h'.finite_range.toFinset) (by simp) fun v => w v.1 * r v, Finset.sum_product]
    refine Finset.sum_le_sum fun b _ => .trans (Finset.sum_le_sum (g := fun c => w b * unif.real {y | k y = c}) fun c _ => ?_) ?_
    · rw [mul_left_comm, mul_div_left_comm]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by simp) (div_self_le_one _)) (p b).le
    · rw [← Finset.mul_sum, h'.sum_unif (by simp), mul_one]
  simp only [condEntropy, logb, integral_div]; gcongr
  refine (integral_mono (g := fun x => w (a x) * r (a x, k x) - 1 - log (w (a x))) (by simpa [r] using i (log ∘ r))
    (i fun v => w v.1 * r v - 1 - log (w v.1)) fun x => ?_).trans ?_
  · have q : 0 < r (a x, k x) := div_pos (h'.unif_pos x) (f.unif_pos x)
    have := log_le_sub_one_of_pos (mul_pos (p (a x)) q)
    rw [log_mul (p _).ne' q.ne'] at this; simp only [r, Prod.mk.injEq] at this ⊢; linarith
  · rw [integral_sub (i fun v => w v.1 * r v - 1) (i fun v => log (w v.1)), integral_sub (i fun v => w v.1 * r v) (by simp)]; simpa

theorem condEntropy_le_of_rare [Finite B] {a a' : (I → A) → B} {n : ℕ} (h : Finitary fun x => (k x, a x)) (h' : Finitary fun x => (k x, a' x))
    (c : Nat.card B ≤ Fintype.card A ^ n) (p : 0 < ε) (l : unif.real {x | a x ≠ a' x} ≤ ε) :
    √(condEntropy (fun x => (k x, a x)) fun x => (k x, a' x)) ≤ √(n + 6) * ε ^ (3⁻¹ : ℝ) := by
  classical
  wlog o : ε ≤ 1 generalizing ε
  · exact (this one_pos measureReal_le_one le_rfl).trans (by gcongr; linarith)
  have := Fintype.ofFinite B
  obtain ⟨t, q, rfl⟩ : ∃ t > 0, t ^ 3 = ε := ⟨ε ^ ((3 : ℕ)⁻¹ : ℝ), by positivity, rpow_inv_natCast_pow p.le three_ne_zero⟩
  rw [pow_le_one_iff_of_nonneg q.le three_ne_zero] at o
  set N := (Fintype.card A : ℝ)
  have two : 2 / 3 ≤ log N := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (Nat.ofNat_le_cast.2 Fintype.one_lt_card))
  have G := condEntropy_le ((h.pair h').map fun v => if v.1.2 = v.2.2 then none else some v.1.2) h'
    (w := fun b => b.elim 1 fun _ => t ^ 3 / N ^ n) (by rintro (_ | _) <;> simp only [Option.elim] <;> positivity)
  rw [integral_congr_ae (g := {x | a x ≠ a' x}.indicator fun _ => log (t ^ 3 / N ^ n)) (.of_forall fun x => by
    by_cases e : a x = a' x <;> simp [e]), integral_indicator_const _ ((h.pair h').map fun v => v.1.2 ≠ v.2.2).measurableSet] at G
  rw [show (t ^ 3) ^ (3⁻¹ : ℝ) = t from pow_rpow_inv_natCast q.le three_ne_zero, sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
  refine le_trans (le_of_eq ?_) (G.trans ?_)
  · simp only [condEntropy]; congr! 7; grind
  have s : Fintype.card B * (t ^ 3 / N ^ n) ≤ t ^ 3 := by
    rw [mul_div_left_comm]; exact mul_le_of_le_one_right p.le (div_le_one_of_le₀ (by rw [← Nat.card_eq_fintype_card]; simp only [N]; exact_mod_cast c) (by positivity))
  have u : t * -log t ≤ 1 - t := by simpa [mul_sub, q.ne'] using mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.2 q)) q.le
  have v : 0 ≤ n * log N := by positivity
  have := mul_le_mul_of_nonneg_right l (by linarith [log_nonpos q.le o] : 0 ≤ n * log N - 3 * log t)
  rw [div_le_iff₀ (by linarith), log_div p.ne' (by positivity)]; simp [-one_div] at this ⊢
  nlinarith [mul_le_mul_of_nonneg_left u (sq_nonneg t), mul_le_mul_of_nonneg_left two (sq_nonneg t), mul_le_mul_of_nonneg_left o (mul_nonneg v (sq_nonneg t))]

variable {L : Lin} [World L] {ℓ m m' n : ℕ} [Fact (1 < ℓ)] (R : Readings L ℓ I) [Finite B] {k : (I → Fin ℓ) → α} {a a' : (I → Fin ℓ) → B}

theorem Readings.d2_pair_le_of_rare (h : Reads (fun x => (k x, a x)) m) (h' : Reads (fun x => (k x, a' x)) m') (c : Nat.card B ≤ ℓ ^ n)
    (l : unif.real {x | a x ≠ a' x} ≤ ε) : (R.flag fun x => (k x, a x)).d2 (R.flag fun x => (k x, a' x)) ≤ 2 * √(n + 6) * ε ^ (3⁻¹ : ℝ) := by
  have C : Continuous fun ε : ℝ => 2 * √(n + 6) * ε ^ (3⁻¹ : ℝ) := by fun_prop (disch := simp)
  refine ge_of_tendsto (C.continuousWithinAt (s := Ioi ε)) (eventually_mem_nhdsWithin.mono fun δ (e : ε < δ) => ?_)
  have p := (measureReal_nonneg.trans l).trans_lt e
  grw [R.d2_flag_le h h', condEntropy_le_of_rare (n := n) h.finitary h'.finitary (by simpa) p (l.trans e.le),
    condEntropy_le_of_rare (n := n) h'.finitary h.finitary (by simpa) p (by simpa only [ne_comm] using l.trans e.le)]
  linarith

theorem Readings.d2_le_of_rare (h : Reads a m) (h' : Reads a' m') (c : Nat.card B ≤ ℓ ^ n) (l : unif.real {x | a x ≠ a' x} ≤ ε) :
    (R.flag a).d2 (R.flag a') ≤ 2 * √(n + 6) * ε ^ (3⁻¹ : ℝ) := by
  convert R.d2_pair_le_of_rare (k := fun _ => ()) (h.congr (by simp)) (h'.congr (by simp)) c l using 2 <;> exact R.flag_congr (by simp)

end GaussianFoundations.Motives
