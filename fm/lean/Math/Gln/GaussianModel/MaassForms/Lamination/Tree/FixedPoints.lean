import Gln.GaussianModel.MaassForms.Lamination.Tree.LinearForms
noncomputable section
namespace Maass.Lamination
open Adelic Set Real Lamination.Tree
variable {ℓ : ℕ} [Fact ℓ.Prime] {α γ : RationalGLUnitDet ℓ} {p : Bool} {x : ℂ_[ℓ]}

theorem field_eq_zero_iff (h : x ∈ 𝔥 ℓ) : field α x = 0 ↔ α • x = x := by rw [field_eq h, mul_eq_zero_iff_right (denom_ne_zero α h), sub_eq_zero, eq_comm]

namespace Tree
variable {a b c d : ℂ_[ℓ]}

theorem linear_eq_zero {a b : ℚ} (h : x ∈ 𝔥 ℓ) (e : a * x + b = 0) : a = 0 ∧ b = 0 := by
  obtain rfl : a = 0 := by simpa [e, ← le_div_iff₀ (mem_𝔥.1 h)] using mul_im_le x a b
  simpa using e

theorem rat_eq_one_of (c : α.1 1 0 = 0) (d : α.1 1 1 - α.1 0 0 = 0) (b : -α.1 0 1 = 0) : rat α = 1 :=
  rat_eq_one.2 ⟨α.1 0 0, Matrix.ext (by simp_all [sub_eq_zero])⟩

structure Factors (α : RationalGLUnitDet ℓ) (a b c d : ℂ_[ℓ]) : Prop where
  two : (α.1 1 0 : ℚ) = a * c
  one : (α.1 1 1 : ℚ) - (α.1 0 0 : ℚ) = a * d + b * c
  zero : (α.1 0 1 : ℚ) = -(b * d)

theorem exists_factors (α : RationalGLUnitDet ℓ) : ∃ a b c d, Factors α a b c d := by
  obtain e | n := eq_or_ne (α.1 1 0 : ℂ_[ℓ]) 0
  · exact ⟨0, 1, (α.1 1 1 : ℚ) - (α.1 0 0 : ℚ), -(α.1 0 1 : ℚ), by simp [e], by simp, by simp⟩
  obtain ⟨x, e⟩ := exists_quadratic_eq_zero (b := ((α.1 1 1 : ℚ) - (α.1 0 0 : ℚ) : ℂ_[ℓ])) (c := -(α.1 0 1 : ℚ)) n (IsAlgClosed.exists_eq_mul_self _)
  exact ⟨1, -x, (α.1 1 0 : ℚ), (α.1 1 0 : ℚ) * x + (α.1 1 1 : ℚ) - (α.1 0 0 : ℚ), by ring, by ring, by linear_combination -e⟩

theorem Factors.field (h : Factors α a b c d) : field α = fun z => (a * z + b) * (c * z + d) := by
  ext z; unfold Lamination.field num denom; linear_combination z ^ 2 * h.two + z * h.one - h.zero

theorem Factors.symm (h : Factors α a b c d) : Factors α c d a b := ⟨h.two.trans (by ring), h.one.trans (by ring), h.zero.trans (by ring)⟩

theorem Factors.ne_zero (h : Factors α a b c d) (n : rat α ≠ 1) : a ≠ 0 ∨ b ≠ 0 := by
  contrapose! n
  apply rat_eq_one_of <;> apply Rat.cast_injective (α := ℂ_[ℓ]) <;> simp [h.two, h.one, h.zero, n]

theorem Factors.normAt (h : Factors α a b c d) (p γ) : normAt (-2) (Lamination.field α) p γ = lin p γ a b * lin p γ c d / ℓ ^ p.toNat := by
  have e := normAt_prod_lin .univ ![a, c] ![b, d] (-2) p γ
  have := lin_pos p γ (a := 0) (.inr one_ne_zero)
  simp only [Fin.prod_univ_two, Matrix.cons_val] at e
  rw [h.field, e, zpow_neg, zpow_ofNat, sq_sqrt (by positivity)]; field_simp

theorem normAt_field (α γ : RationalGLUnitDet ℓ) (p) : normAt (-2) (field α) p γ = normAt (-2) (field (γ⁻¹ * α * γ)) p 1 := iSup_congr fun ⟨z, h⟩ => by
  replace h := above_subset h
  have c : α * γ = γ * (γ⁻¹ * α * γ) := by group
  generalize γ⁻¹ * α * γ = β at c
  have m := (smul_mem_𝔥 (γ := β)).2 h
  have n := denom_ne_zero γ h
  have e := congrArg (denom · z) c
  have : field α (γ • z) = (γ.1.1.det : ℚ) * field β z / denom γ z ^ 2 := by
    have := denom_ne_zero γ m
    simp only [denom_mul h] at e
    rw [field_eq (by simpa), field_eq h, smul_smul, c, mul_smul, smul_sub_smul h m]
    field_simp; linear_combination (γ.1.1.det : ℚ) * (z - β • z) * e
  simp only [size, one_smul, zpow_neg, zpow_ofNat, sq_sqrt (im_nonneg _)]
  rw [this, im_smul, norm_div, norm_mul, norm_ratCast, mem_rationalGLUnitDet.1 γ.2, norm_pow]; field_simp

theorem normAt_field_one (α : RationalGLUnitDet ℓ) (p) : normAt (-2) (field α) p 1 =
    max (‖(α.1 1 0 : ℂ_[ℓ])‖ * ℓ ^ p.toNat) (max ‖((α.1 1 1 : ℚ) - (α.1 0 0 : ℚ) : ℂ_[ℓ])‖ (‖(α.1 0 1 : ℂ_[ℓ])‖ / ℓ ^ p.toNat)) := by
  have r : (0 : ℝ) < ℓ ^ p.toNat := pow_pos ell_pos _
  have := (nonempty_above ℓ p).to_subtype
  refine le_antisymm (ciSup_le fun ⟨z, h⟩ => ?_) ?_
  · have : field α z = (α.1 1 0 : ℚ) * z * z + ((α.1 1 1 : ℚ) - (α.1 0 0 : ℚ)) * z - (α.1 0 1 : ℚ) := by unfold field num denom; ring
    rw [one_smul, size, h.2, zpow_neg, zpow_ofNat, sq_sqrt r.le, mul_inv_le_iff₀ r, this]
    exact sub_le (add_le (by simp [h.1, r]) (by simp [h.1, r])) (by simp [← div_le_iff₀ r])
  obtain ⟨a, b, c, d, h⟩ := exists_factors α
  rw [h.normAt, h.two, h.one, h.zero, lin_one, lin_one]
  refine max_le ?_ (max_le (add_le ?_ ?_) ?_) <;> simp only [le_div_iff₀ r, norm_neg, norm_mul, div_mul_cancel₀ _ r.ne']
  · grw [← le_max_left, ← le_max_left]; linarith
  · grw [← le_max_left _ ‖b‖, ← le_max_right]; linarith
  · grw [← le_max_right _ ‖b‖, ← le_max_left]; linarith
  · grw [← le_max_right, ← le_max_right]

theorem normAt_field_le_one : normAt (-2) (field α) p γ ≤ 1 ↔ γ⁻¹ * α * γ ∈ K ℓ p := by
  have r : (0 : ℝ) < ℓ ^ p.toNat := pow_pos ell_pos _
  rw [normAt_field, normAt_field_one, mem_K, max_le_iff, max_le_iff, div_le_one r]
  generalize γ⁻¹ * α * γ = β
  refine ⟨fun ⟨c, d, b⟩ => ?_, fun ⟨a, b, c, d⟩ => ⟨c, sub_le d a, b⟩⟩
  have a : ‖(β.1 0 0 : ℂ_[ℓ])‖ ≤ 1 := le_of_not_gt fun l => by
    have := add_le (det_unit β).le (y := (β.1 0 1 : ℚ) * (β.1 1 0 : ℚ)) (by grw [norm_mul, b, mul_comm, c])
    rw [sub_add_cancel, norm_mul, norm_eq (d.trans_lt l)] at this; nlinarith
  exact ⟨a, b, c, by simpa using add_le d a⟩

theorem ell_le_normAt_field (h : γ⁻¹ * α * γ ∉ K ℓ p) : ℓ ≤ normAt (-2) (field α) p γ := by
  rw [← normAt_field_le_one, not_le] at h
  rw [normAt_field, normAt_field_one] at h ⊢
  generalize γ⁻¹ * α * γ = β at h
  simp only [lt_max_iff, le_max_iff] at h ⊢
  exact h.imp (by simpa [norm_ell] using ell_le (ℓ := ℓ) (q := β.1 1 0 / ℓ ^ p.toNat)) (.imp (by simpa using ell_le (ℓ := ℓ) (q := β.1 1 1 - β.1 0 0))
    (by simpa [norm_ell, div_eq_mul_inv] using ell_le (ℓ := ℓ) (q := β.1 0 1 * ℓ ^ p.toNat)))

theorem normAt_field_not (α γ : RationalGLUnitDet ℓ) (p) : normAt (-2) (field α) (!p) γ ≤ normAt (-2) (field α) p γ * ℓ := by
  have l := (one_lt_ell (ℓ := ℓ)).le
  simp only [normAt_field α γ, normAt_field_one, max_mul_of_nonneg _ _ (ell_pos (ℓ := ℓ)).le]
  generalize γ⁻¹ * α * γ = β
  have k {t : ℝ} (h : 0 ≤ t) : t ≤ t * ℓ := le_mul_of_one_le_right h l
  refine max_le_max ?_ (max_le_max (k (norm_nonneg _)) ?_) <;> cases p <;> simp [NeZero.ne ℓ]
  exacts [(k (norm_nonneg _)).trans (k (by positivity)), (div_le_self (norm_nonneg _) l).trans (k (norm_nonneg _))]

theorem Factors.fixed (h : Factors α a b c d) (n : rat α ≠ 1) (m : x ∈ 𝔥 ℓ) : α • x = x ↔ x = -b / a ∨ x = -d / c := by
  have z : x ≠ 0 := norm_pos_iff.1 (m.trans_le (im_le_norm x))
  have k {a b : ℂ_[ℓ]} (h : a ≠ 0 ∨ b ≠ 0) : a * x + b = 0 ↔ x = -b / a := by grind
  rw [← field_eq_zero_iff m, h.field, mul_eq_zero, k (h.ne_zero n), k (h.symm.ne_zero n)]

theorem ratio_conj (α γ : RationalGLUnitDet ℓ) : ratio (γ⁻¹ * α * γ) = ratio α :=
  congrArg₂ (· ^ 2 / ·) (Matrix.trace_units_conj' γ.1 α.1.1) (Matrix.det_units_conj' γ.1 α.1.1)

theorem ratio_sub_four (α : RationalGLUnitDet ℓ) : ratio α - 4 = (α.1.1.trace ^ 2 - 4 * α.1.1.det) / α.1.1.det := by
  rw [ratio, sub_div, mul_div_cancel_right₀ _ α.1.det_ne_zero]

end Tree

theorem rat_eq_one_of_isSquare (h : x ∈ 𝔥 ℓ) (e : α • x = x) (s : IsSquare (α.1.1.trace ^ 2 - 4 * α.1.1.det)) : rat α = 1 := by
  rw [← field_eq_zero_iff h, field, num, denom] at e
  obtain ⟨t, s⟩ := s
  replace s := congrArg (Rat.cast (K := ℂ_[ℓ])) s
  push_cast [Matrix.trace_fin_two, Matrix.det_fin_two] at s
  have : ((2 * α.1 1 0 : ℚ) * x + (α.1 1 1 - α.1 0 0 + t : ℚ)) * ((2 * α.1 1 0 : ℚ) * x + (α.1 1 1 - α.1 0 0 - t : ℚ)) = 0 := by
    push_cast; linear_combination s + 4 * (α.1 1 0 : ℚ) * e
  have c : α.1 1 0 = 0 := by obtain k | k := mul_eq_zero.1 this <;> simpa using (linear_eq_zero h k).1
  have := linear_eq_zero (a := α.1 1 1 - α.1 0 0) (b := -α.1 0 1) h (by push_cast [c] at e ⊢; linear_combination e)
  exact rat_eq_one_of c this.1 this.2

theorem rat_eq_one_of_ratio (h : x ∈ 𝔥 ℓ) (e : α • x = x) (r : ratio α = 4) : rat α = 1 :=
  rat_eq_one_of_isSquare h e ⟨0, by simpa [r, α.1.det_ne_zero] using (ratio_sub_four α).symm⟩

theorem finite_fixed (n : rat α ≠ 1) : {x ∈ 𝔥 ℓ | α • x = x}.Finite :=
  let ⟨a, b, c, d, h⟩ := exists_factors α
  (toFinite {-b / a, -d / c}).subset fun _ m => (h.fixed n m.1).1 m.2

theorem Tree.valAt_field_le (h : γ⁻¹ * α * γ ∉ K ℓ p) : valAt (-2) (field α) p γ ≤ -1 :=
  neg_le_neg (logb_self_eq_one (one_lt_ell (ℓ := ℓ)) ▸ logb_le_logb_of_le one_lt_ell ell_pos (ell_le_normAt_field h))

theorem depth_eq_zero (h : γ⁻¹ * α * γ ∉ K ℓ p) : depth α p γ = 0 := max_eq_right ((valAt_field_le h).trans (by simp))

theorem depth_eq_valAt (h : γ⁻¹ * α * γ ∈ K ℓ p) : depth α p γ = valAt (-2) (field α) p γ :=
  max_eq_left (neg_nonneg.2 (logb_nonpos one_lt_ell (Real.iSup_nonneg fun _ => size_nonneg) (normAt_field_le_one.2 h)))

theorem depth_congr {β} (h : rat α = rat β) : depth α = depth β := by
  obtain ⟨c, n, e⟩ := exists_scalar h
  have (z : ℂ_[ℓ]) : field β z = c * field α z := by simp [field, num, denom, e]; ring
  ext; simp only [depth, valAt, normAt, size, this, norm_mul, n, one_mul]

theorem depth_le (h : ratio α ≠ 4) : depth α p γ ≤ |Real.logb ℓ ‖(ratio α - 4 : ℚ_[ℓ])‖| := by
  have n : 0 < ‖(ratio α - 4 : ℚ_[ℓ])‖ := norm_pos_iff.2 (sub_ne_zero.2 (mod_cast h))
  suffices k : ‖(ratio α - 4 : ℚ_[ℓ])‖ ≤ normAt (-2) (field α) p γ ^ 2 by
    have := logb_le_logb_of_le (one_lt_ell (ℓ := ℓ)) n k
    rw [logb_pow] at this
    unfold depth valAt; grind
  rw [normAt_field, normAt_field_one, ← Tree.ratio_conj α γ]
  generalize γ⁻¹ * α * γ = β
  have e : β.1.1.trace ^ 2 - 4 * β.1.1.det = (β.1 1 1 - β.1 0 0) ^ 2 + (4 : ℕ) * (β.1 1 0 * β.1 0 1) := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]; ring
  rw [← Rat.cast_ofNat, ← Rat.cast_sub, ratio_sub_four, Rat.cast_div, norm_div, mem_rationalGLUnitDet.1 β.2, div_one, ← norm_ratCast, e]
  simp only [Rat.cast_add, Rat.cast_pow, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
  refine add_le (by rw [norm_pow]; gcongr; simp) ?_
  grw [norm_mul, IsUltrametricDist.norm_natCast_le_one, norm_mul, sq]
  have := ell_pos (ℓ := ℓ)
  exact (mul_le_mul (le_max_left ..) (le_max_of_le_right (le_max_right ..)) (by positivity) (by positivity)).trans_eq' (by field_simp)

theorem norm_ratio_le (h : γ⁻¹ * α * γ ∈ K ℓ p) : ‖(ratio α : ℚ_[ℓ])‖ ≤ 1 := by
  rw [← Tree.ratio_conj α γ, ratio, Rat.cast_div, norm_div, mem_rationalGLUnitDet.1 (γ⁻¹ * α * γ).2, div_one, ← norm_ratCast, Matrix.trace_fin_two, Rat.cast_pow, Rat.cast_add, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (add_le (mem_K.1 h).1 (mem_K.1 h).2.2.2)

theorem share_fixed (e : α • x = x) (h : γ⁻¹ * α * γ ∉ K ℓ p) : share x p γ = 0 :=
  by_contra fun n => h (mul_assoc γ⁻¹ α γ ▸ mem_K_of_share n (by rwa [← e, share_smul_mul]))

theorem Tree.lap_field (n : rat α ≠ 1) (p γ) : ∑ x ∈ (finite_fixed n).toFinset, share x p γ + lap (valAt (-2) (field α)) p γ = 1 - ℓ := by
  classical
  obtain ⟨a, b, c, d, h⟩ := exists_factors α
  have A := h.ne_zero n
  have B := h.symm.ne_zero n
  have v : valAt (-2) (field α) = fun p γ => -(logLin a b p γ + logLin c d p γ) := by
    ext p γ
    rw [valAt, h.normAt, logb_div (mul_pos (lin_pos p γ A) (lin_pos p γ B)).ne' (pow_pos ell_pos _).ne', logb_mul (lin_pos p γ A).ne' (lin_pos p γ B).ne',
      logb_pow, logb_self_eq_one one_lt_ell, logLin, logLin]; ring
  suffices ∑ x ∈ (finite_fixed n).toFinset, share x p γ = share (-b / a) p γ + share (-d / c) p γ by
    rw [this, v, Tree.lap_neg, Tree.lap_add, lap_logLin A, lap_logLin B]; ring
  rw [Finset.sum_subset (s₂ := {-b / a, -d / c}) (fun x m => by simp at m ⊢; exact (h.fixed n m.1).1 m.2)
    fun x m k => share_of_notMem fun l => k (by simpa [l, h.fixed n l] using m)]
  obtain e | e := ne_or_eq (-b / a) (-d / c)
  · exact Finset.sum_pair e
  have : -d / c ∉ 𝔥 ℓ := fun m => by
    have z : -d / c ≠ 0 := norm_pos_iff.1 (m.trans_le (im_le_norm _))
    refine rat_notMem (ℓ := ℓ) (-(α.1 1 1 - α.1 0 0) / α.1 1 0 / 2) ?_
    convert m; push_cast [h.one, h.two]; clear * - e z; grind
  simp [e, share_of_notMem this]

theorem Tree.valAt_field_not (n : rat α ≠ 1) (p γ) : valAt (-2) (field α) p γ ≤ valAt (-2) (field α) (!p) γ + 1 := by
  obtain ⟨a, b, c, d, h⟩ := exists_factors α
  have k (p) : 0 < normAt (-2) (field α) p γ := h.normAt p γ ▸ div_pos (mul_pos (lin_pos p γ (h.ne_zero n)) (lin_pos p γ (h.symm.ne_zero n))) (pow_pos ell_pos _)
  have := logb_le_logb_of_le (one_lt_ell (ℓ := ℓ)) (k _) (normAt_field_not α γ p)
  rw [logb_mul (k p).ne' ell_pos.ne', logb_self_eq_one one_lt_ell] at this
  unfold valAt; linarith

open Classical in
theorem fixed_points (n : rat α ≠ 1) (p γ) : ∑ x ∈ (finite_fixed n).toFinset, share x p γ + lap (depth α) p γ =
    2 * (if γ⁻¹ * α * γ ∈ K ℓ p then 1 else 0) - ∑ e, if ∀ q, (γ * turn p e)⁻¹ * α * (γ * turn p e) ∈ K ℓ q then 1 else 0 := by
  have same (e) : valAt (-2) (field α) p (γ * turn p e) = valAt (-2) (field α) p γ := by simp only [valAt, normAt_mul (turn_mem p e)]
  have fix (e) : (γ * turn p e)⁻¹ * α * (γ * turn p e) ∈ K ℓ p ↔ γ⁻¹ * α * γ ∈ K ℓ p := by simp only [← normAt_field_le_one, normAt_mul (turn_mem p e)]
  simp only [Bool.forall_bool' p, fix]
  by_cases h : γ⁻¹ * α * γ ∈ K ℓ p
  · have k (e) : depth α (!p) (γ * turn p e) - depth α p γ = valAt (-2) (field α) (!p) (γ * turn p e) - valAt (-2) (field α) p γ +
        (1 - if (γ * turn p e)⁻¹ * α * (γ * turn p e) ∈ K ℓ (!p) then 1 else 0) := by
      split_ifs with m
      · simp [depth_eq_valAt h, depth_eq_valAt m]
      · linarith [depth_eq_valAt h, depth_eq_zero m, valAt_field_le m, same e, valAt_field_not n p (γ * turn p e), show 0 ≤ depth α p γ from le_max_right ..]
    rw [lap, Finset.sum_congr rfl fun e _ => k e, Finset.sum_add_distrib, ← lap, ← add_assoc, lap_field n, Finset.sum_sub_distrib]
    simp only [h, true_and, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin]; ring
  rw [Finset.sum_eq_zero fun x m => share_fixed ((finite_fixed n).mem_toFinset.1 m).2 h, lap, Finset.sum_eq_zero fun e _ => ?_]
  · simp [h]
  have := valAt_field_not n (!p) (γ * turn p e)
  rw [Bool.not_not, same] at this
  rw [depth_eq_zero h, sub_zero]
  exact max_eq_right (by linarith [valAt_field_le h])

end Maass.Lamination
