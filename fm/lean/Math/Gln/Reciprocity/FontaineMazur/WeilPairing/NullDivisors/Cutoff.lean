import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Basic
import Gln.Reciprocity.FontaineMazur.WeilPairing.ExplicitFormula

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {D N : ℝ → ℝ}

theorem abs_integral_le_of_tail {f : ℝ → ℝ} {a C R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hf : ∀ u, |f u| ≤ C * exp (-(a * |u|))) (zero : ∀ u, |u| < R → f u = 0) :
    |∫ u, f u| ≤ 4 * C / a * exp (-(a * R)) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hf 0)
  have int := integrable_exp_neg_abs.comp_mul_left' ha.ne'
  have val := Measure.integral_comp_mul_left (fun u => exp (-|u|)) a
  simp only [abs_mul, abs_inv, abs_of_pos ha, integral_exp_neg_abs] at int val
  refine (norm_integral_le_of_norm_le (f := f) (((int.comp_sub_right R).add (int.comp_add_right R)).const_mul
    (C * exp (-(a * R)))) (.of_forall fun u => ?_)).trans ?_
  · simp only [Pi.add_apply]
    rcases lt_or_ge |u| R with hu | hu
    · rw [zero u hu, norm_zero]; positivity
    rw [mul_assoc]
    refine (hf u).trans (mul_le_mul_of_nonneg_left ?_ hC)
    obtain h | h : |u| = R + |u - R| ∨ |u| = R + |u + R| := by clear * - hu hR; grind
    all_goals rw [h, mul_add, neg_add, exp_add]; gcongr _ * ?_; simp [exp_nonneg]
  · rw [integral_const_mul, integral_add' (int.comp_sub_right R) (int.comp_add_right R),
      integral_sub_right_eq_self (fun u => exp (-(a * |u|))), integral_add_right_eq_self (fun u => exp (-(a * |u|))),
      val, smul_eq_mul]
    exact le_of_eq (by ring)

theorem Regular.exists_deg_cutoff (hD : Regular D) : ∃ C > 0, ∀ n : ℕ,
    |deg D - deg (cutoff n D)| ≤ C * exp (-n / 2) ∧ |wt D - wt (cutoff n D)| ≤ C * exp (-n / 2) := by
  obtain ⟨C, hC⟩ := id hD
  have C0 := hC.nonneg
  refine ⟨32 * C + 1, by positivity, fun n => ?_⟩
  have key {T} (hT : RegularBy (C + 3 * C) T) (zero : ∀ u : ℝ, |u| < n → T u = 0) :
      |deg T| ≤ (32 * C + 1) * exp (-n / 2) := by
    refine (abs_integral_le_of_tail one_half_pos n.cast_nonneg (fun u => (hT.abs_le u).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [neg_le_abs u])) hT.nonneg)) zero).trans ?_
    gcongr ?_ * exp ?_ <;> linarith
  rw [← deg_sub hD (hD.cutoff n), ← wt_sub hD (hD.cutoff n), ← deg_reflect]
  exact ⟨key (hC.sub (hC.cutoff n)) fun u hu => by simp [cutoff_of_abs_le hu.le],
    key (hC.sub (hC.cutoff n)).reflect fun u hu => by simp [reflect, cutoff_of_abs_le ((abs_neg u).trans_le hu.le)]⟩

theorem IsNull.exists_norm_hat_cutoff_le (hN : IsNull N) (hs : IsSmooth N) :
    ∃ C > 0, ∀ n : ℕ, ∀ᵐ t ∂zeros, ‖hat (cutoff n N) t‖ ≤ C * exp (-n) * (1 + |t|) ^ (-2 : ℝ) := by
  obtain ⟨A, A0, hA⟩ := hs.exists_le_envelope 2
  obtain ⟨B, B0, hB⟩ := hs.exists_cutoff_le_envelope 2
  refine ⟨20 * (A + B), by positivity, fun n => (isNull_iff.1 hN).2.mono fun t ht => ?_⟩
  have hc := (hs.isTest_cutoff n).isSmooth
  have eq (u) : deriv (deriv (N - cutoff n N)) u = iteratedDeriv 2 N u - iteratedDeriv 2 (cutoff n N) u := by
    rw [← iteratedDeriv_sub (contDiff_infty.1 hs.1 2).contDiffAt (contDiff_infty.1 hc.1 2).contDiffAt]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have h1 := (hs.sub hc).norm_hat_le_deriv t
  have h2 := abs_integral_le_of_tail (f := fun v => exp (v / 2) * |deriv (deriv (N - cutoff n N)) v|) (C := A + B)
    one_pos n.cast_nonneg (fun u => by
      grw [abs_mul, abs_exp, abs_abs, eq, abs_sub, hA 2 le_rfl, hB n 2 le_rfl, one_mul, ← exp_half_mul_envelope]
      linarith) fun u hu => by
      have : cutoff n N =ᶠ[𝓝 u] N := ((continuous_abs.tendsto u).eventually_le_const hu).mono fun _ => cutoff_of_abs_le
      simp [eq, this.iteratedDeriv_eq]
  rw [hat_sub hN.1 hc.regular, ht, zero_sub, norm_neg] at h1
  rw [one_mul] at h2
  rw [rpow_neg (by positivity), rpow_two, le_mul_inv_iff₀ (by positivity)]
  linarith [le_of_abs_le h2]

theorem IsNull.exists_Q_cutoff_le (hN : IsNull N) (hs : IsSmooth N) :
    ∃ C > 0, ∀ n : ℕ, Q (cutoff n N) ≤ C * exp (-2 * n) := by
  obtain ⟨C, -, hC⟩ := hN.exists_norm_hat_cutoff_le hs
  refine ⟨C ^ 2 * (∫ t, (1 + |t|) ^ (-4 : ℝ) ∂zeros) / 2 + 1, by positivity, fun n => ?_⟩
  have h := integral_mono_ae (hN.1.cutoff n).integrable_norm_hat_sq
    ((integrable_zeros (a := 4) (by norm_num)).const_mul (C ^ 2 * exp (-2 * n))) <| (hC n).mono fun t ht => by
      refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq ?_
      rw [mul_pow, mul_pow, ← exp_nat_mul, ← rpow_mul_natCast (by positivity)]
      norm_num
  rw [integral_const_mul] at h
  unfold Q; linarith [exp_pos (-2 * n)]

theorem IsNull.exists_abs_zeroTerm_cutoff_le (hN : IsNull N) (hs : IsSmooth N) :
    ∃ C > 0, ∀ (n : ℕ) u, |zeroTerm (cutoff n N) u| ≤ C * exp (u / 2 - n) := by
  obtain ⟨C, pos, hC⟩ := hN.exists_norm_hat_cutoff_le hs
  refine ⟨C * (∫ t, (1 + |t|) ^ (-2 : ℝ) ∂zeros) + 1, by positivity, fun n u => ?_⟩
  rw [zeroTerm, ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_zeros one_lt_two).const_mul (C * exp (u / 2 - n)))
    ((hC n).mono fun t ht => (Complex.abs_re_le_norm _).trans ?_)).trans ?_
  · grw [norm_mul, ht, Complex.norm_exp, show ((1 / 2 - t * Complex.I) * u).re = u / 2 by simp [div_eq_inv_mul],
      sub_eq_add_neg, exp_add]
    linarith
  · rw [integral_const_mul]; linarith [exp_pos (u / 2 - n)]

theorem IsNull.eventually_abs_pairing_cutoff_le (hN : IsNull N) (hs : IsSmooth N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u, |pairing (cutoff n N) u - (exp u * deg (cutoff n N) + wt (cutoff n N))| ≤
      ε * exp (u / 2) := by
  obtain ⟨C, -, hC⟩ := hN.exists_abs_zeroTerm_cutoff_le hs
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((tendsto_exp_neg_atTop_nhds_zero.const_mul C).eventually_le_const (u := ε) (by simpa))] with n hn u
  grw [(hs.isTest_cutoff n).isSmooth.pairing_eq, sub_sub_cancel_left, abs_neg, hC, ← hn, sub_eq_add_neg, exp_add]
  linarith

end FontaineMazurTheory.Weil
