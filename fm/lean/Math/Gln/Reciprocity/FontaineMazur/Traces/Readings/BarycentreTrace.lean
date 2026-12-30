import Gln.Reciprocity.FontaineMazur.Traces.Readings.BarycentresAgree

open Real CatZeroCone EuclideanCone
open scoped RealInnerProductSpace Pointwise

namespace FontaineMazurTheory.Traces.Rep

theorem exists_scale (R : Rep) (γ : ℝ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ} (M : R.Level (R.level n) γ)
    (S : Digits R.ℓ n) {Λ ν : ℝ}, C ≤ S.k → C ≤ S.logCardTops → n ≤ Λ * S.logCardTops → C ≤ ν → ν ≤ Λ →
    S.carry S.diff ≤ S.logCardTops / C →
    (∀ p, R.Good p → p ≤ Λ ^ C →
      S.carry (PadicInt.toZModPow n (R.trace p 1) • S.diff) ≤ S.logCardTops / C) →
    ∃ b > 0, ∀ c, S.logCardTops ≤ C * ⟪M.info fun v => S.top (R.read n c 1 v),
      M.eta (fun p v => R.right n (M.φ p v)) (M.info (R.reading S R.base 1)) 1 b ν⟫ := by
  obtain ⟨C₁, hC₁, precise⟩ := R.exists_precise
  have copies := R.one_le_copies
  have dim := R.one_le_dim
  have logℓ : 0 < log R.ℓ := by linarith [R.half_le_log_ℓ]
  have large (t : ℝ) : ∀ᶠ C : ℕ in Filter.atTop, t ≤ C :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop t
  apply Filter.Eventually.exists (f := Filter.atTop)
  filter_upwards [Filter.eventually_ge_atTop (4 * C₁ + 9 + R.copyLevel), large γ, large (2 * R.copies),
    large (max γ (4 * R.dim) ^ (2 * R.C₀)), large (R.copyLevel * log R.ℓ),
    large (1600 * R.copies * R.dim * log R.ℓ), large (12 * 1600 * R.copies * R.dim)]
    with C big hγ twice coarse tops ratio share
  refine ⟨by omega, fun {n} M S {Λ ν} le_k le_tops hn ge le one carries => ?_⟩
  have CΛ := ge.trans le
  have nine : (9 : ℝ) ≤ C := mod_cast by omega
  have oneΛ : 1 ≤ Λ := by linarith
  have hν : 0 < ν := by linarith
  have t0 : 0 < S.logCardTops := by linarith
  have k_le : S.k + R.copyLevel ≤ n := by
    have : (R.copyLevel : ℝ) ≤ n - S.k := le_of_mul_le_mul_right (tops.trans le_tops) logℓ
    exact_mod_cast le_sub_iff_add_le'.1 this
  have n0 : 0 < n := by omega
  have T0 : 0 < R.unit n := sqrt_pos.2 (by positivity)
  obtain ⟨θ, pos, hθ⟩ : ∃ θ > 0, θ * R.unit n = √S.logCardTops / 40 :=
    ⟨_, by positivity, div_mul_cancel₀ _ T0.ne'⟩
  have square : θ ^ 2 * R.unit n ^ 2 = S.logCardTops / 1600 := by
    rw [← mul_pow, hθ, div_pow, sq_sqrt t0.le]
    norm_num
  have value := eq_div_of_mul_eq (by positivity) square
  have h : R.Precise M (θ ^ 2) (Λ ^ (2 * C₁)) := by
    refine precise M (Λ := Λ ^ 2) (by omega) ?_ (hγ.trans (CΛ.trans (le_self_pow₀ oneΛ two_ne_zero))) ?_
      (pow_mul ..).ge
    · rw [value, div_le_one (by positivity)]
      linarith [R.le_unit_sq S.logCardTops_le]
    · grw [value, unit_sq, hn, sq]
      nth_grw 1 [← ratio.trans CΛ]
      exact le_of_eq (by field_simp)
  have hS : R.Admissible (θ ^ 2 * (n * log R.ℓ)) (Λ ^ (2 * C₁)) S := by
    refine (admissible_of_carry_le (by positivity) h.first_le (by omega) k_le one
      fun p hp le => carries p hp ?_).mono ?_
    · grw [le, nine, CΛ, ← pow_mul, ← pow_succ']
      exact pow_le_pow_right₀ oneΛ (by omega)
    · grw [← share, value, unit_sq]
      exact le_of_eq (by field_simp)
  have mark : ‖R.readingPoint M.toPoints S‖ ≤ R.dim * √S.logCardTops := by
    refine le_of_sq_le_sq ?_ (by positivity)
    grw [norm_readingPoint_sq, copies_le_dim, mul_pow, sq_sqrt t0.le, sq, mul_assoc]
  obtain ⟨b, hb, near⟩ := h.exists_abs_inner_sub_le pos hS
    (R.fibres_readingPoint M S (e := √S.logCardTops / 4) h.level_le (le_max_left ..) coarse (by
      grw [mark, ← le_max_right]
      exact le_of_eq (by field_simp))) ge (le.trans (le_self_pow₀ oneΛ (by omega)))
  refine ⟨R.copies * b, by positivity, fun c => ?_⟩
  have near := (abs_le.1 (near (M.height_info fun v => S.top (R.read n c 1 v)))).1
  have seen := h.le_inner_box hS c
  rw [← info_top_read, mul_assoc, square] at seen
  rw [M.norm_info (R.isUniform_top_read S c 1), logRange_top_read, mul_assoc, hθ, readingBarycentre,
    readingPoint, M.eta_smul _ _ R.copies_pos 1 hb hν, EuclideanCone.inner_smul_right] at near
  have last {x : ℝ} (le : S.logCardTops ≤ 2 * R.copies * x) : S.logCardTops ≤ C * x :=
    le.trans (mul_le_mul_of_nonneg_right twice (pos_of_mul_pos_right (t0.trans_le le) (by positivity)).le)
  exact last (by linarith [sq_sqrt t0.le])

end FontaineMazurTheory.Traces.Rep
