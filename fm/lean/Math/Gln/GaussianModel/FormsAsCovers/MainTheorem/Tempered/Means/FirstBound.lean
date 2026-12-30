import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs

namespace FormsAsCovers.Summit.Tempered.Mean

open Infinity Matrix MeasureTheory Finset
open Tail (xi spread wedgeNorm)

variable {k : ℕ} {l t B : ℝ}

theorem unip_apply (w : Fin (k + 1) → ℂ) (i j) : unip w i j = (if i = j then 1 else 0) + if i = 0 then (Fin.cons 0 w : Fin _ → ℂ) j else 0 := by
  simp [unip, Matrix.one_apply, vecMulVec_apply, Pi.single_apply]

theorem unip_add (v w : Fin (k + 1) → ℂ) : unip (v + w) = unip v * unip w := by
  have : (Fin.cons 0 (v + w) : Fin _ → ℂ) = Fin.cons 0 v + Fin.cons 0 w := funext (Fin.cases (by simp) (by simp))
  simp [unip, add_mul, mul_add, vecMulVec_mul_vecMulVec, this, vecMulVec_add, add_assoc]

@[simp] theorem unip_zero : unip (0 : Fin (k + 1) → ℂ) = 1 := by ext i j; cases j using Fin.cases <;> simp [unip_apply, Matrix.one_apply]

@[simp] theorem det_unip (w : Fin (k + 1) → ℂ) : (unip w).det = 1 := by
  rw [unip, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp

theorem xi_le (o : 0 ≤ t) (one : 1 ≤ l) {w : Fin (k + 1) → ℂ} (big : l ≤ B) (le : ‖w‖ ≤ B) :
    xi t (of.symm (unip w * pair l (l : ℂ)⁻¹), 0, 0) * (∏ j, (1 + ‖w j‖)) ^ 2 ≤ (B + B) ^ t * (2 * l * 4 ^ k) ^ 2 := by
  have pl : 0 < l := by linarith
  have ne : (l : ℂ) ≠ 0 := mod_cast pl.ne'
  have inv : (unip w * pair l (l : ℂ)⁻¹)⁻¹ = pair (l : ℂ)⁻¹ l * unip (-w) := inv_eq_left_inv <| by
    rw [mul_assoc, ← mul_assoc (unip _), ← unip_add]; simp [pair, funext_iff, Fin.forall_fin_succ, ne]
  obtain ⟨G, H, eG, eH, e⟩ : ∃ G H : Fin (k + 2) → Fin (k + 2) → ℂ, (∀ i j, G i j = (unip w * pair (k := k) l (l : ℂ)⁻¹) i j) ∧
      (∀ i j, H j i = (pair (k := k) (l : ℂ)⁻¹ l * unip (-w)) i j) ∧
      xi t (of.symm (unip w * pair l (l : ℂ)⁻¹), 0, 0) = (‖G‖ + ‖H‖) ^ t * (‖H‖⁻¹ * (‖G‖⁻¹ + (wedgeNorm H)⁻¹) ^ k) ^ 2 :=
    ⟨Tail.mat false (of.symm (unip w * pair l (l : ℂ)⁻¹), 0, 0), Tail.mat true (of.symm (unip w * pair l (l : ℂ)⁻¹), 0, 0), fun _ _ => rfl, fun i j => by rw [Tail.mat, Newton.invEntryCoef_apply, ← inv]; rfl, rfl⟩
  simp only [pair, mul_diagonal, diagonal_mul, unip_apply] at eG eH
  have entry (G : Fin (k + 2) → Fin (k + 2) → ℂ) i j : ‖G i j‖ ≤ ‖G‖ := (norm_le_pi_norm _ j).trans (norm_le_pi_norm G i)
  have minor i j a b : ‖H i a * H j b - H i b * H j a‖ ≤ wedgeNorm H :=
    have x (F : Fin (k + 2) → Fin (k + 2) → Fin (k + 2) → Fin (k + 2) → ℂ) : ‖F i j a b‖ ≤ ‖F‖ := (entry (F i j) a b).trans ((norm_le_pi_norm (F i) j).trans (norm_le_pi_norm F i))
    x fun i j a b => H i a * H j b - H i b * H j a
  have pB := one.trans big; have low := inv_le_one_of_one_le₀ one
  replace le j := (norm_le_pi_norm w j).trans le
  have le' j : l⁻¹ * ‖w j‖ ≤ B := by grw [low, one_mul, le]
  have up : ‖G‖ ≤ B ∧ ‖H‖ ≤ B := by
    simp [pi_norm_le_iff_of_nonneg (zero_le_one.trans pB), Fin.forall_fin_succ (n := k + 1), Fin.forall_fin_succ (n := k), eG, eH, abs_of_pos pl, big, le, le', mul_comm _ l⁻¹,
      low.trans pB, zero_le_one.trans pB, apply_ite norm, apply_ite (· ≤ B), pB, (Fin.succ_ne_zero _).symm, (Fin.succ_succ_ne_one _).symm, Fin.succ_succ_ne_one]
  have half {a x c : ℝ} (p : 0 < c) (u : c⁻¹ ≤ a) (v : c⁻¹ * x ≤ a) : a⁻¹ * (1 + x) ≤ 2 * c := by
    rw [inv_mul_le_iff₀ ((inv_pos.2 p).trans_le u)]; linarith [(inv_le_iff_one_le_mul₀ p).1 u, (inv_mul_le_iff₀ p).1 v]
  have first : ‖H‖⁻¹ * (1 + ‖w 0‖) ≤ 2 * l := half pl (by simpa [eH, abs_of_pos pl] using entry H 0 0) (by simpa [eH, abs_of_pos pl] using entry H 1 0)
  have rest (j : Fin k) : (‖G‖⁻¹ + (wedgeNorm H)⁻¹) * (1 + ‖w j.succ‖) ≤ 4 := by
    have a := half (a := ‖G‖) (x := ‖w j.succ‖) one_pos (by simpa [eG] using entry G j.succ.succ j.succ.succ)
      (by simpa [eG, (Fin.succ_ne_zero _).symm] using entry G 0 j.succ.succ)
    have b := half (a := wedgeNorm H) (x := ‖w j.succ‖) one_pos (by simpa [eH, ne] using minor 0 1 0 1)
      (by simpa [eH, (Fin.succ_ne_zero _).symm, (Fin.succ_succ_ne_one _).symm, mul_right_comm _ _ |l|, pl.ne'] using minor j.succ.succ 1 0 1)
    linarith
  have : 0 ≤ wedgeNorm H := norm_nonneg _
  calc _ = (‖G‖ + ‖H‖) ^ t * (‖H‖⁻¹ * (1 + ‖w 0‖) * ∏ j : Fin k, (‖G‖⁻¹ + (wedgeNorm H)⁻¹) * (1 + ‖w j.succ‖)) ^ 2 := by
        rw [e, Fin.prod_univ_succ, prod_mul_distrib, Fin.prod_const]; ring
    _ ≤ _ := by rw [← Fin.prod_const k (4 : ℝ)]; gcongr (?_ + ?_) ^ t * (?_ * ∏ j, ?_) ^ 2; exacts [up.1, up.2, rest _]

theorem exists_first (k : ℕ) (o : 0 ≤ t) {s r : ℝ} (lt : t < s) (one : 1 ≤ r) : ∃ C, ∀ {R l A : ℝ} {f : (Fin (k + 1) → ℂ) → ℂ}, 1 ≤ l → l ≤ R → 0 ≤ A →
    (∀ w, f w ≠ 0 → ‖w‖ ≤ r ∧ ‖f w‖ ≤ A * xi t (of.symm (unip (R • w) * pair l (l : ℂ)⁻¹), 0, 0)) → ‖∫ w, f w‖ ≤ A * C * (R ^ s * l ^ 2 / R ^ (2 * (k + 1))) := by
  obtain ⟨ε, pε, rfl⟩ : ∃ ε > 0, s = t + (k + 1 : ℕ) * ε := ⟨(s - t) / (k + 1 : ℕ), div_pos (by linarith) (by positivity), by field_simp; ring⟩
  obtain ⟨I, pI, int⟩ := Tail.integral_spread (k + 1) (lt_add_of_pos_right 2 pε)
  refine ⟨(2 * r) ^ t * (2 * 4 ^ k) ^ 2 * ((2 * r) ^ (k + 1)) ^ ε * I, fun {R l A f} pl big pA h => ?_⟩
  have pR := pl.trans big
  obtain ⟨c, pc, ec⟩ : ∃ c ≥ 0, c = A * ((2 * r * R) ^ t * (2 * l * 4 ^ k) ^ 2 * ((2 * r * R) ^ (k + 1)) ^ ε) := ⟨_, by positivity, rfl⟩
  have key w : ‖f w‖ ≤ c * (spread (2 + ε) (((R : ℂ) • 1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) *ᵥ w + 0))⁻¹ := by
    rw [le_mul_inv_iff₀ (Tail.spread_pos ..), smul_mulVec, one_mulVec, add_zero, Complex.coe_smul]
    obtain z | z := eq_or_ne (f w) 0
    · simpa [z]
    have le : ‖R • w‖ ≤ r * R := by grw [norm_smul, (h w z).1, Real.norm_of_nonneg (by linarith), mul_comm]
    have x := xi_le o pl (by nlinarith) le
    have y : ∏ j, (1 + ‖(R • w) j‖) ≤ (2 * r * R) ^ (k + 1) := by
      rw [← Fin.prod_const]; gcongr with j; nlinarith [norm_le_pi_norm (R • w) j]
    grw [spread, (h w z).2, Real.rpow_add (by positivity), Real.rpow_two, mul_assoc, ← mul_assoc (xi ..), x, y, ec, ← two_mul, ← mul_assoc 2 r]
  refine (norm_integral_le_lintegral_norm f).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ((lintegral_mono fun w => ENNReal.ofReal_le_ofReal (key w)).trans ?_))
  simp only [ENNReal.ofReal_mul pc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, int _ _ (by rw [det_smul]; simp; linarith), ← ENNReal.ofReal_mul pc]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [det_smul, det_one, mul_one, norm_pow, Complex.norm_of_nonneg (by linarith), Fintype.card_fin, ec, mul_pow (2 * r) R, Real.mul_rpow (y := R), Real.mul_rpow (y := R ^ _),
    Real.rpow_add, Real.rpow_natCast_mul]
  · ring
  all_goals positivity

end FormsAsCovers.Summit.Tempered.Mean
