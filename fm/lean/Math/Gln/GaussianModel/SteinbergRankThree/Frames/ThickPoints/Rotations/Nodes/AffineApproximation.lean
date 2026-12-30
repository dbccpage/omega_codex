import Gln.GaussianModel.SteinbergRankThree.Lamination.Space

namespace SteinbergRankThree.Rotations
open Half Filter Topology
open scoped NNReal

variable [Datum]

private theorem nnnorm_form_le {R : ℕ} {w : Hs} (h : w ∈ region Hs R) (a) : ‖w.form a‖₊ ≤ ‖a‖₊ * ℓ ^ R := by
  rw [Hs.form_apply]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => (nnnorm_smul (a i) (w.vec i)).trans_le (mul_le_mul' (nnnorm_le_pi_nnnorm a i) ?_)
  fin_cases i
  exacts [h.1 0, h.1 1, by simpa using one_le_pow₀ one_lt_ell.le]

theorem exists_unit_affine (A : Fin 2 → Fin 3 → ℚ_[ℓ]) (R : ℕ) {ε : ℝ≥0} (h : 0 < ε) :
    ∃ δ : Dˣ, ∀ w ∈ region Hs R, ∀ k, ‖coord (unitMat δ • w) k - w.form (A k)‖₊ ≤ ε := by
  have p := ell_pos
  obtain ⟨t, pos, l⟩ := exists_between (lt_min one_pos (show 0 < ε / (1 + ‖A‖₊ * ℓ ^ R) by positivity))
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at l
  let m : M3 ℚ_[ℓ] := .of ![A 0, A 1, ![0, 0, 1]]
  have c (i) : ContinuousAt (fun m : M3 ℚ_[ℓ] => m i) m := (continuous_apply i).continuousAt
  obtain ⟨δ, o, near⟩ := denseRange_matL.mem_nhds (((c 2).eventually_ne (y := 0) fun e => by simpa [m] using congrFun e 2).and <|
    eventually_all.2 fun i => (c i).eventually (Metric.closedBall_mem_nhds _ (NNReal.coe_pos.2 (div_pos pos (pow_pos p R)))))
  refine ⟨.mk0 δ (by rintro rfl; exact o (by rw [map_zero]; rfl)), fun w r k => ?_⟩
  have b (i) : ‖w.form (matL δ i) - w.form (m i)‖₊ ≤ t := by
    grw [← map_sub, nnnorm_form_le r, ← le_div_iff₀ (pow_pos p R), ← nndist_eq_nnnorm]; exact dist_le_coe.1 (near i)
  have f : ‖w.form (matL δ 2) - 1‖₊ ≤ t := by convert b 2 using 3; simp [m, Hs.form_apply, Fin.sum_univ_three]
  have g : ‖w.form (matL δ k.castSucc) - w.form (A k)‖₊ ≤ t := by convert b k.castSucc using 4; fin_cases k <;> rfl
  have n : ‖w.form (matL δ 2)‖₊ = 1 := by
    have s := f.trans_lt l.1
    rw [← sub_add_cancel (w.form _) 1, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm] <;> rw [nnnorm_one]
    exacts [max_eq_right s.le, s.ne]
  rw [Hs.coord_eq, Hs.vec_smul]
  change ‖(w.form (matL δ 2))⁻¹ * w.form (matL δ k.castSucc) - _‖₊ ≤ ε
  generalize w.form (matL δ 2) = x at f n ⊢
  generalize w.form (matL δ k.castSucc) = y at g ⊢
  have z : x ≠ 0 := by rintro rfl; simp at n
  rw [show x⁻¹ * y - w.form (A k) = x⁻¹ * (y - w.form (A k) - (x - 1) * w.form (A k)) by field_simp; ring]
  grw [nnnorm_mul, nnnorm_inv, n, nnnorm_sub_le, g, nnnorm_mul, f, nnnorm_form_le r, nnnorm_le_pi_nnnorm A k, ← l.2.le]
  simp [mul_add]

end SteinbergRankThree.Rotations
