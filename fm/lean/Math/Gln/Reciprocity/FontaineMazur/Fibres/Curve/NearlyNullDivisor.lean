import Gln.Reciprocity.FontaineMazur.Fibres.Curve.Divisors
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Completion

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Fibres

open Weil

theorem exists_on_window {w θ₀ : ℝ} (hw : 0 < w) (w_le : w ≤ 1) (pos : 0 < θ₀) (x : ℝ) :
    ∃ N, (∀ θ ∈ Icc θ₀ w, NearlyNull θ 1 N) ∧ (∀ u, N u ≠ 0 → x - 2 * w ≤ u) ∧
      ∀ u ∈ Icc (x - w) (x + w), 1 ≤ 4 * w * N u := by
  set g := (4 * w)⁻¹ • plateau w (x - 2 * w) (x + w) with hg
  have test : IsTest g := (isTest_plateau hw _ _).smul _
  have g0 : 0 ≤ g := smul_nonneg (by positivity) (plateau_nonneg hw (by linarith))
  have deg_g : deg g = 3 / 4 := by rw [deg_smul, deg_plateau hw (by linarith)]; field_simp; ring
  obtain ⟨r, smooth_r, r0, zero, deg_r, r_le, null⟩ := test.exists_high_completion (ε := 1 / 4) (by norm_num) x
  have smooth := test.isSmooth.add smooth_r
  have nonneg := add_nonneg g0 r0
  obtain ⟨A, posA, hA⟩ := null.exists_abs_zeroTerm_cutoff_le smooth
  have lim : Tendsto (fun m : ℕ => (2 * A * exp (-m)) ^ 2 / θ₀) atTop (𝓝 0) := by
    simpa using (((tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * A)).pow 2).div_const θ₀
  obtain ⟨m, above, small, Q_le⟩ := ((eventually_le_cutoff test.hasCompactSupport (le_add_of_nonneg_right r0)).and
    ((lim.eventually_le_const one_pos).and
      (smooth.regular.converges_cutoff.tendsto_Q.eventually_le_const (u := 1 / 4) (by norm_num [null.Q_eq])))).exists
  have test' := smooth.isTest_cutoff m
  have below := cutoff_le nonneg m
  have low := deg_mono test.regular test'.regular above
  have high := deg_mono test'.regular smooth.regular below
  rw [deg_add test.regular smooth_r.regular] at high
  have one : 1 ≤ (deg (cutoff m (g + r)))⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  have two : (deg (cutoff m (g + r)))⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
  set a := (deg (cutoff m (g + r)))⁻¹
  have a0 : 0 < a := by linarith
  refine ⟨a • cutoff m (g + r), fun θ hθ => ⟨pos.trans_le hθ.1, test'.smul a, smul_nonneg a0.le (g0.trans above), ?_,
    fun u => ?_, fun u => ?_, ?_⟩, fun u ne => ?_, fun u hu => ?_⟩
  · rw [deg_smul]; exact inv_mul_cancel₀ (inv_pos.1 a0).ne'
  · have := pos.trans_le hθ.1
    have le : cutoff m (g + r) u ≤ (4 * w)⁻¹ + 1 / 4 :=
      (below u).trans (add_le_add (mul_le_of_le_one_right (by positivity) (plateau_le_one ..)) (r_le u))
    grw [Pi.smul_apply, smul_eq_mul, le, two, hθ.2]
    field_simp; linarith
  · calc _ ≤ 2 * A * exp (-m) * exp (u / 2) := by
          grw [zeroTerm_smul, (le_abs_self _).trans (hA m u), two, sub_eq_add_neg, exp_add]
          exact le_of_eq (by ring)
      _ ≤ _ := by grw [mul_exp_half_le pos, small, hθ.1]
  · grw [Q_smul, Q_le, two]; norm_num
  · refine le_of_not_ge fun le => right_ne_zero_of_mul ne (cutoff_of_eq_zero ?_)
    simp [hg, zero u (by linarith), plateau_of_le hw (by linarith : x - 2 * w ≤ x + w) le]
  · have := above u
    rw [hg, Pi.smul_apply, plateau_eq_one hw (by linarith [hu.1]) hu.2, smul_eq_mul, mul_one] at this
    grw [Pi.smul_apply, smul_eq_mul, ← this, ← one]
    exact le_of_eq (by field_simp)

end FontaineMazurTheory.Fibres
