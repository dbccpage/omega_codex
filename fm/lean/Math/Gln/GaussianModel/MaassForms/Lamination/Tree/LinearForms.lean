import Gln.GaussianModel.MaassForms.Lamination.Tree.Basic
noncomputable section
namespace Maass.Lamination
open Adelic Set Filter Real Lamination.Tree IsUltrametricDist
variable {ℓ : ℕ} [Fact ℓ.Prime] {x z a b : ℂ_[ℓ]} {p q : Bool} {γ δ : RationalGLUnitDet ℓ}

def lin (p : Bool) (γ : RationalGLUnitDet ℓ) (a b : ℂ_[ℓ]) : ℝ :=
  max (‖a * (γ.1 0 0 : ℚ) + b * (γ.1 1 0 : ℚ)‖ * ℓ ^ p.toNat) ‖a * (γ.1 0 1 : ℚ) + b * (γ.1 1 1 : ℚ)‖

theorem lin_one : lin p 1 a b = max (‖a‖ * ℓ ^ p.toNat) ‖b‖ := by simp [lin]
theorem lin_nonneg : 0 ≤ lin p γ a b := le_max_of_le_right (norm_nonneg _)

theorem lin_mul : lin p (γ * δ) a b = lin p δ (a * (γ.1 0 0 : ℚ) + b * (γ.1 1 0 : ℚ)) (a * (γ.1 0 1 : ℚ) + b * (γ.1 1 1 : ℚ)) := by
  simp [lin, Matrix.mul_apply]; ring_nf

theorem lin_const_mul (c) : lin p γ (c * a) (c * b) = ‖c‖ * lin p γ a b := by simp [lin, mul_assoc, ← mul_add, mul_max_of_nonneg]

theorem lin_pos_iff : 0 < lin p γ a b ↔ a ≠ 0 ∨ b ≠ 0 := by
  have k {γ : RationalGLUnitDet ℓ} {a b} (h : 0 < lin p γ a b) : a ≠ 0 ∨ b ≠ 0 := by contrapose! h; simp [lin, h]
  have o {a b : ℂ_[ℓ]} (h : a ≠ 0 ∨ b ≠ 0) : 0 < lin p 1 a b := by simpa [lin_one, pow_pos (ell_pos (ℓ := ℓ))]
  refine ⟨k, fun h => ?_⟩
  rw [← mul_one γ, lin_mul]
  exact o (k (γ := γ⁻¹) (by simpa only [← lin_mul, mul_inv_cancel] using o h))

theorem lin_pos (p γ) (h : a ≠ 0 ∨ b ≠ 0) : 0 < lin p γ a b := lin_pos_iff.2 h

theorem lin_mul_of_mem (h : δ ∈ K ℓ p) : lin p (γ * δ) a b = lin p γ a b := by
  have k (γ) {δ} (h : δ ∈ K ℓ p) : lin p (γ * δ) a b ≤ lin p γ a b := by
    obtain ⟨A, B, C, D⟩ := mem_K.1 h
    rw [lin_mul, lin, lin]
    generalize a * (γ.1 0 0 : ℚ) + _ = u, a * (γ.1 0 1 : ℚ) + _ = v
    grw [norm_add_le_max (u * _), norm_add_le_max (u * _), max_mul_of_nonneg _ _ (by positivity), norm_mul, norm_mul, norm_mul, norm_mul, mul_assoc ‖v‖, A, B, C, D]
    simp
  exact (k γ h).antisymm (by simpa using k (γ * δ) (inv_mem h))

theorem norm_denom_eq_lin (h : z ∈ above ℓ p) : ‖denom γ z‖ = lin p γ 0 1 := by simp [denom, norm_above h, lin]

namespace Tree

variable (ℓ) in
def general (p : Bool) : Filter ℂ_[ℓ] := (⨅ x : ℂ_[ℓ], 𝓟 {z | ℓ ^ p.toNat ≤ ‖z - x‖}) ⊓ 𝓟 (above ℓ p)

instance : (general ℓ p).NeBot := ((hasBasis_iInf_principal_finite _).inf_principal _).neBot_iff.2 fun f =>
  (exists_above p f.toFinset).imp fun _ h => ⟨by simpa using h.2, h.1⟩

theorem general_above : ∀ᶠ z in general ℓ p, z ∈ above ℓ p := mem_inf_of_right (mem_principal_self _)
theorem general_far (x) : ∀ᶠ z in general ℓ p, ℓ ^ p.toNat ≤ ‖z - x‖ := mem_inf_of_left (mem_iInf_of_mem x (mem_principal_self _))

theorem general_linear (a b) : ∀ᶠ z in general ℓ p, ‖a * z + b‖ = max (‖a‖ * ℓ ^ p.toNat) ‖b‖ := by
  obtain rfl | n := eq_or_ne a 0
  · simp
  filter_upwards [general_above, general_far (-b / a)] with z h k
  have l : ‖a * z‖ ≤ ‖a * z + b‖ := by grw [norm_mul, h.1, k, ← norm_mul, mul_sub, mul_div_cancel₀ _ n, sub_neg_eq_add]
  rw [← h.1, ← norm_mul]
  exact (norm_add_le_max ..).antisymm (max_le l (by simpa using sub_le le_rfl l))

theorem norm_linear_smul (h : z ∈ above ℓ p) :
    ‖a * γ • z + b‖ = ‖(a * (γ.1 0 0 : ℚ) + b * (γ.1 1 0 : ℚ)) * z + (a * (γ.1 0 1 : ℚ) + b * (γ.1 1 1 : ℚ))‖ / lin p γ 0 1 := by
  rw [← norm_denom_eq_lin h, smul_def (above_subset h), ← mul_div_assoc, div_add' _ _ _ (denom_ne_zero γ (above_subset h)), norm_div]
  congr 2; unfold num denom; ring

end Tree

theorem norm_le_lin (h : z ∈ above ℓ p) (γ : RationalGLUnitDet ℓ) (a b) : ‖a * γ • z + b‖ ≤ lin p γ a b / lin p γ 0 1 :=
  (norm_linear_smul h).trans_le (div_le_div_of_nonneg_right ((norm_add_le_max ..).trans_eq (by rw [norm_mul, h.1, lin])) lin_nonneg)

theorem general_lin (p) (γ : RationalGLUnitDet ℓ) (a b) : ∀ᶠ z in general ℓ p, ‖a * γ • z + b‖ = lin p γ a b / lin p γ 0 1 := by
  filter_upwards [general_above, general_linear _ _] with z h e
  rw [norm_linear_smul h]; exact congrArg (· / _) e

theorem normAt_prod_lin {ι} (s : Finset ι) (a b : ι → ℂ_[ℓ]) (k p γ) :
    normAt k (fun z => ∏ i ∈ s, (a i * z + b i)) p γ = (∏ i ∈ s, lin p γ (a i) (b i) / lin p γ 0 1) * √(ℓ ^ p.toNat / lin p γ 0 1 ^ 2) ^ k := by
  have e (z : above ℓ p) : im (γ • z.1) = ℓ ^ p.toNat / lin p γ 0 1 ^ 2 := by rw [im_smul, z.2.2, norm_denom_eq_lin z.2]
  simp only [normAt, size, e, norm_prod]
  obtain ⟨z, h, g⟩ := (general_above.and (s.eventually_all.2 fun i _ => general_lin p γ (a i) (b i))).exists
  refine IsGreatest.csSup_eq ⟨⟨⟨z, h⟩, congrArg (· * _) (Finset.prod_congr rfl g)⟩, forall_mem_range.2 fun z => ?_⟩
  gcongr; exact norm_le_lin z.2 ..

theorem normAt_lin (k p γ) : normAt k (fun z => a * z + b) p γ = lin p γ a b / lin p γ 0 1 * √(ℓ ^ p.toNat / lin p γ 0 1 ^ 2) ^ k := by
  simpa only [Finset.prod_singleton] using normAt_prod_lin {()} (fun _ => a) (fun _ => b) k p γ

namespace Tree

theorem lap_add (c d : Bool → RationalGLUnitDet ℓ → ℝ) (p γ) : lap (fun p γ => c p γ + d p γ) p γ = lap c p γ + lap d p γ := by
  simp only [lap, add_sub_add_comm, Finset.sum_add_distrib]

theorem lap_neg (c : Bool → RationalGLUnitDet ℓ → ℝ) (p γ) : lap (fun p γ => -c p γ) p γ = -lap c p γ := by simp only [lap, ← neg_sub', Finset.sum_neg_distrib]

def area (a b : ℂ_[ℓ]) : ℝ := ‖a‖ ^ 2 * im (-b / a)

theorem le_area {r} : r ≤ area a b ↔ ∀ q : ℚ, r ≤ ‖a‖ * ‖b + a * q‖ := by
  obtain rfl | n := eq_or_ne a 0
  · simp [area]
  have l : 0 < ‖a‖ ^ 2 := by positivity
  rw [area, ← div_le_iff₀' l, le_im]
  exact forall_congr' fun q => by rw [div_le_iff₀' l, sq, mul_assoc, ← norm_mul, mul_sub, mul_div_cancel₀ _ n, ← neg_add', norm_neg]

theorem area_linear (p q r s : ℚ) {a' b'} (A : a' = a * p + b * r) (B : b' = a * q + b * s) (n : (p * s - q * r : ℂ_[ℓ]) ≠ 0) :
    area a' b' = ‖(p * s - q * r : ℂ_[ℓ])‖ * area a b := by
  have k (a b : ℂ_[ℓ]) (p q r s : ℚ) : ‖(p * s - q * r : ℂ_[ℓ])‖ * area a b ≤ area (ℓ := ℓ) (a * p + b * r) (a * q + b * s) := le_area.2 fun t => by
    obtain rfl | n := eq_or_ne a 0
    · simp [area]; positivity
    have := mul_le_mul_of_nonneg_left (det_mul_im_le (-b / a) (-r) p (-(s + r * t)) (q + p * t)) (sq_nonneg ‖a‖)
    simp only [area, ← mul_assoc, ← norm_pow, ← norm_mul] at this ⊢
    exact (congrArg (‖·‖ * _) (by push_cast; ring)).trans_le (this.trans_eq (congrArg _ (by push_cast; field_simp; ring)))
  refine le_antisymm ?_ (A ▸ B ▸ k ..)
  rw [← inv_mul_le_iff₀ (norm_pos_iff.2 n), ← norm_inv]
  have ⟨d, e⟩ : ∃ d : ℚ, d * (p * s - q * r : ℂ_[ℓ]) = 1 := ⟨(p * s - q * r)⁻¹, by simp [n]⟩
  rw [inv_eq_of_mul_eq_one_left e]
  convert k a' b' (d * s) (-d * q) (-d * r) (d * p) using 3 <;> push_cast [A, B]
  · linear_combination -d * e
  · linear_combination -a * e
  · linear_combination -b * e

theorem area_comm (a b : ℂ_[ℓ]) : area a b = area b a := by simpa using area_linear (a := b) (b := a) 0 1 1 0 rfl rfl (by simp)

theorem max_area (h : ‖b‖ < ‖a‖) : max (‖b‖ * ℓ) ‖a‖ = ‖a‖ * max 1 (ℓ * area a b / ‖a‖ ^ 2) := by
  have n := (norm_nonneg b).trans_lt h
  have u : area a b ≤ ‖a‖ * ‖b‖ := by simpa using le_area.1 (le_refl (area a b)) 0
  obtain l | l := le_or_gt (‖b‖ * ℓ) ‖a‖
  · rw [max_eq_right l, max_eq_left (div_le_one_of_le₀ (by grw [u]; nlinarith) (sq_nonneg _)), mul_one]
  rw [u.antisymm (le_area.2 fun q => mul_le_mul_of_nonneg_left (le_of_not_gt fun k => ?_) n.le), mul_max_of_nonneg _ _ n.le, max_comm]
  · congr 1 <;> field_simp
  have e := norm_eq_of_add_norm_lt_max (lt_max_of_lt_left k)
  rw [e, norm_mul] at h l
  have := discrete (ℓ := ℓ) (a := q) (b := 1) (by simpa [n] using h)
  simp at this; nlinarith

theorem prod_max (a b : ℂ_[ℓ]) : max (‖b‖ * ℓ) ‖a‖ * ∏ j : Fin ℓ, max (‖a + b * j‖ * ℓ) ‖b‖ =
    ℓ ^ ℓ * max ‖a‖ ‖b‖ ^ (ℓ + 1) * max 1 (ℓ * area a b / max ‖a‖ ‖b‖ ^ 2) := by
  have big (a : ℂ_[ℓ]) : ‖a‖ ≤ ‖a‖ * ℓ := le_mul_of_one_le_right (norm_nonneg _) one_lt_ell.le
  obtain h | h := lt_or_ge ‖b‖ ‖a‖
  · have (j : ℕ) : ‖a + b * j‖ = ‖a‖ := add_eq (by grw [norm_mul, norm_natCast_le_one, mul_one]; exact h)
    simp only [this, max_area h, max_eq_left h.le, max_eq_left (h.le.trans (big a)), Fin.prod_const]; ring
  obtain rfl | n := eq_or_ne b 0
  · simp_all
  rw [max_eq_right h, max_eq_left (h.trans (big b))]
  by_cases! k : ∃ j : Fin ℓ, ‖a + b * j‖ < ‖b‖
  · obtain ⟨j, k⟩ := k
    have e : area b (a + b * j) = area a b := by simpa using area_linear (a := a) (b := b) 0 1 1 j rfl rfl (by simp)
    rw [Fintype.prod_eq_prod_compl_mul j, Finset.prod_eq_pow_card (b := ‖b‖ * ℓ) fun i m => ?_, max_area k, e, ← mul_assoc, ← pow_succ']
    · simp [Finset.card_compl, Nat.sub_add_cancel NeZero.one_le, -mul_eq_mul_right_iff]; ring
    have d : ‖b * (i - j)‖ = ‖b‖ := by rw [norm_mul, norm_digit_sub (by simpa using m), mul_one]
    rw [show a + b * i = b * (i - j) + (a + b * j) by ring, add_eq (d ▸ k), d, max_eq_left (big b)]
  have e (j : Fin ℓ) : ‖a + b * j‖ = ‖b‖ := (add_le h (by grw [norm_mul, norm_natCast_le_one, mul_one])).antisymm (k j)
  have := (mem_above_digits (z := -a / b) (by simpa using div_le_one_of_le₀ h (norm_nonneg _))).2 fun j => by
    rw [div_sub' n, ← neg_add', norm_div, norm_neg, e]; simp [n]
  rw [area_comm, area, this.2]
  simp [e, big, n, (one_lt_ell (ℓ := ℓ)).le]; ring

theorem prod_lin (a b : ℂ_[ℓ]) (p γ) : ∏ e, lin (!p) (γ * turn p e) a b * ℓ ^ p.toNat =
    ℓ ^ ℓ * lin p γ a b ^ (ℓ + 1) * max 1 (ℓ * (ℓ ^ p.toNat * area a b) / lin p γ a b ^ 2) := by
  have := area_linear (a := a) (b := b) (γ.1 0 0) (γ.1 0 1) (γ.1 1 0) (γ.1 1 1) rfl rfl (norm_ne_zero_iff.1 (by simp [det_unit]))
  rw [det_unit, one_mul] at this
  simp only [lin_mul, ← this, lin.eq_1 p γ, Fintype.prod_option]
  generalize a * (γ.1 0 0 : ℚ) + _ = u, a * (γ.1 0 1 : ℚ) + _ = v
  have n := NeZero.ne ℓ
  cases p
  · simpa [lin, turn, adjacentEdgeMatrix] using prod_max u v
  have e : area v (u / ℓ) = ℓ * area u v := by
    simpa [norm_ell, div_eq_mul_inv] using area_linear (a := u) (b := v) 0 (ℓ : ℚ)⁻¹ 1 0 rfl rfl (by simp [n])
  convert prod_max v (u / ℓ) using 1
  · congr 1
    · simp [lin, turn, adjacentEdgeMatrix, norm_ell, neg_div, max_mul_of_nonneg, n, max_comm]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [lin, turn, adjacentEdgeMatrix, norm_ell, max_mul_of_nonneg]; rw [max_comm]; ring_nf
  · simp [e, norm_ell, max_comm]

end Tree

def logLin (a b : ℂ_[ℓ]) (p : Bool) (γ : RationalGLUnitDet ℓ) : ℝ := logb ℓ (lin p γ a b) - p.toNat / 2

theorem Tree.lap_logLin_area (h : a ≠ 0 ∨ b ≠ 0) (p γ) :
    lap (logLin a b) p γ = (ℓ - 1) / 2 + logb ℓ (max 1 (ℓ * (ℓ ^ p.toNat * area a b) / lin p γ a b ^ 2)) := by
  have e := congrArg (logb ℓ) (prod_lin a b p γ)
  have l := ell_pos (ℓ := ℓ)
  have n (p γ) := (lin_pos p γ h).ne'
  have := lin_pos p γ h
  rw [logb_prod _ _ fun _ _ => mul_ne_zero (n _ _) (by positivity), logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity)] at e
  simp only [logb_mul (n _ _) (pow_pos l _).ne', logb_pow, logb_self_eq_one (one_lt_ell (ℓ := ℓ)), Finset.sum_add_distrib] at e
  cases p <;> simp [lap, logLin] at e ⊢ <;> linarith

theorem valAt_lin (h : a ≠ 0 ∨ b ≠ 0) : valAt 0 (fun z => a * z + b) = fun p γ => logLin 0 1 p γ + -logLin a b p γ := by
  ext p γ
  simp [valAt, normAt_lin, logLin, logb_div (lin_pos p γ h).ne' (lin_pos p γ (.inr one_ne_zero)).ne']

theorem share_eq (x : ℂ_[ℓ]) (p γ) : share x p γ = logb ℓ (max 1 (ℓ * (ℓ ^ p.toNat * im x) / lin p γ 1 (-x) ^ 2)) := by
  have := valAt_lin (b := -x) (.inl one_ne_zero)
  simp only [one_mul, ← sub_eq_add_neg _ x] at this
  rw [share, this, Tree.lap_add, Tree.lap_neg, lap_logLin_area (by simp), lap_logLin_area (by simp)]
  simp [area]

theorem share_nonneg (x : ℂ_[ℓ]) (p γ) : 0 ≤ share x p γ := share_eq x p γ ▸ logb_nonneg one_lt_ell (le_max_left ..)
theorem share_of_notMem (h : x ∉ 𝔥 ℓ) : share x p γ = 0 := by simp [share_eq, im_eq_zero h]
theorem Tree.rat_notMem (q : ℚ) : (q : ℂ_[ℓ]) ∉ 𝔥 ℓ := by simpa [mem_𝔥] using im_le (q : ℂ_[ℓ]) q

theorem lap_logLin (h : a ≠ 0 ∨ b ≠ 0) (p γ) : lap (logLin a b) p γ = (ℓ - 1) / 2 + share (-b / a) p γ := by
  rw [lap_logLin_area h, share_eq]
  obtain rfl | n := eq_or_ne a 0
  · simp [area, im_eq_zero (z := (0 : ℂ_[ℓ])) (by simpa using rat_notMem (ℓ := ℓ) 0)]
  have : lin p γ a b = ‖a‖ * lin p γ 1 (-(-b / a)) := by rw [← lin_const_mul]; congr 1 <;> field_simp
  rw [this, area]; congr 3; field_simp

theorem share_mul (h : δ ∈ K ℓ p) : share x p (γ * δ) = share x p γ := by simp only [share_eq, lin_mul_of_mem h]

theorem share_smul_mul : share (γ • x) p (γ * δ) = share x p δ := by
  by_cases h : x ∈ 𝔥 ℓ
  swap; · simp [share_of_notMem, h]
  have n := denom_ne_zero γ h
  have : ‖denom γ x‖ * lin p (γ * δ) 1 (-(γ • x)) = lin p δ 1 (-x) := by
    rw [← one_mul (lin p δ ..), ← det_unit γ, lin_mul, ← lin_const_mul, ← lin_const_mul, smul_def h]
    congr 1 <;> field_simp <;> unfold num denom <;> ring
  rw [share_eq, share_eq, ← this, im_smul]; ring_nf

open Classical in
theorem share_edge (e : ‖x‖ = im x) (h : ‖x‖ ∈ Icc (1 : ℝ) ℓ) (p γ) :
    share x p γ = if γ ∈ K ℓ p then bif p then logb ℓ ‖x‖ else 1 - logb ℓ ‖x‖ else 0 := by
  have l := one_lt_ell (ℓ := ℓ)
  obtain ⟨h, h'⟩ := h
  have n : ‖x‖ ≠ 0 := by positivity
  split_ifs with m
  · rw [← one_mul γ, share_mul m, share_eq, lin_one, ← e]
    cases p
    · simp [h, sq, mul_div_mul_right _ _ n, one_le_div (one_pos.trans_le h), h', logb_div ell_pos.ne' n, logb_self_eq_one l]
    · simp [h', h, ← mul_assoc, sq, NeZero.ne ℓ]
  rw [share_eq, max_eq_left (div_le_one_of_le₀ ?_ (sq_nonneg _)), logb_one]
  have k (a b : ℚ) : ‖1 * a + -x * b‖ = max (‖(b : ℂ_[ℓ])‖ * ‖x‖) ‖(a : ℂ_[ℓ])‖ := by simpa [add_comm, mul_comm] using norm_linear e (-b) a
  have L := le_refl (lin p γ 1 (-x))
  nth_rw 1 [lin] at L
  simp only [k, max_mul_of_nonneg _ _ (pow_pos (ell_pos (ℓ := ℓ)) _).le, max_le_iff] at L
  obtain ⟨⟨C, A⟩, D, B⟩ := L
  have r : (1 : ℝ) ≤ ℓ ^ p.toNat := one_le_pow₀ l.le
  have R : (ℓ : ℝ) ^ p.toNat ≤ ℓ * ‖x‖ := by grw [← h]; cases p <;> simp [l.le]
  have X : ‖x‖ ≤ ℓ * ℓ ^ p.toNat := by grw [← r, mul_one, h']
  simp only [mem_K, not_and_or, not_le] at m
  rw [← e]
  obtain m | m | m | m := m
  · grw [← A, ← ell_le m, X]; linarith
  · have : ℓ * ℓ ^ p.toNat ≤ ‖(γ.1 0 1 : ℂ_[ℓ])‖ := by
      simpa [norm_ell] using discrete (ℓ := ℓ) (a := (ℓ ^ p.toNat : ℚ)⁻¹) (b := γ.1 0 1) (by simpa [norm_ell])
    grw [← B, ← this, X]; linarith
  · have : ℓ ≤ ‖(γ.1 1 0 : ℂ_[ℓ])‖ * ℓ ^ p.toNat := by simpa [norm_ell] using ell_le (ℓ := ℓ) (q := γ.1 1 0 / ℓ ^ p.toNat) (by simpa [norm_ell])
    grw [mul_right_comm, ← this] at C
    grw [← C, R]; linarith
  · grw [← D, ← ell_le m, R]; linarith

open Classical in
theorem share_above (m : z ∈ above ℓ p) : share (γ • z) q δ = if p = q ∧ γ⁻¹ * δ ∈ K ℓ p then 1 else 0 := by
  have l := one_lt_ell (ℓ := ℓ)
  rw [← share_smul_mul (γ := γ⁻¹), inv_smul_smul, share_edge (m.1.trans m.2.symm), m.1]
  · cases p <;> cases q <;> simp [logb_self_eq_one l]
  · rw [m.1]; cases p <;> simp [l.le]

theorem share_smul (m : z ∈ above ℓ p) : share (γ • z) p γ = 1 := by simp [share_above m]

theorem exists_smul_edge (h : x ∈ 𝔥 ℓ) : ∃ γ : RationalGLUnitDet ℓ, ‖γ • x‖ = im (γ • x) ∧ ‖γ • x‖ ∈ Icc (1 : ℝ) ℓ := by
  have l := one_lt_ell (ℓ := ℓ)
  obtain ⟨n, a, b⟩ := exists_mem_Ico_zpow (mem_𝔥.1 h) (one_lt_pow₀ l two_ne_zero)
  obtain ⟨γ, -, e, k⟩ := exists_axis h n
  rw [← one_le_div (by positivity), ← k] at a
  rw [zpow_add_one₀ (by positivity), ← div_lt_iff₀' (by positivity), ← k] at b
  obtain c | c := le_total (im (γ • x)) ℓ
  · exact ⟨γ, e, e ▸ ⟨a, c⟩⟩
  obtain ⟨e, k⟩ := weyl_smul (by simpa) e true
  refine ⟨weyl ℓ true * γ, by rwa [mul_smul], ?_⟩
  rw [mul_smul, e, k, mem_Icc, one_le_div (by positivity), div_le_iff₀ (by positivity), Bool.toNat_true, pow_one]
  exact ⟨b.le, by nlinarith⟩

open Classical in
theorem exists_share (h : x ∈ 𝔥 ℓ) : ∃ δ, ∑ p, share x p δ = 1 ∧ ∀ p γ, share x p γ = if δ⁻¹ * γ ∈ K ℓ p then share x p δ else 0 := by
  obtain ⟨δ, e, m⟩ := exists_smul_edge h
  exact ⟨δ⁻¹, by simp [← share_smul_mul (γ := δ) (x := x), share_edge e m]⟩

theorem mem_K_of_share (h : share x p γ ≠ 0) (h' : share x p δ ≠ 0) : γ⁻¹ * δ ∈ K ℓ p := by
  classical
  obtain ⟨ε, -, e⟩ := exists_share (not_not.1 (mt share_of_notMem h))
  rw [e, ite_ne_right_iff] at h h'
  simpa [mul_assoc] using mul_mem (inv_mem h.1) h'.1

end Maass.Lamination
