import Gln.Reciprocity.FontaineMazur.Cover.Ideal.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation

noncomputable section

open MeasureTheory Real Set Metric

namespace FontaineMazurTheory.Cover.Sections

variable {K : Type} [Group K] [SheetGroup K] {r d : ℝ} {c : ℝ → ℝ} {F f D : Pt K → ℝ}

structure Shapes (r d : ℝ) (c : ℝ → ℝ) (F f D : Pt K → ℝ) : Prop where
  nonneg : 0 ≤ c
  integrable : Integrable c
  isBump : IsBump F
  admissible : Admissible d F
  isDivisor_inner : IsDivisor f
  isDivisor_outer : IsDivisor D
  admissible_sup : Admissible d (D ⊔ f)
  disjoint : D ⊓ f = 0
  le : f ≤ base c
  semicontinuous : LowerSemicontinuous f
  inner : ∀ y w, 0 < f y → 0 < f (y * w) → f (y * w) + f y / w.freq ≤ F w
  outer : ∃ g, Integrable g ∧ LowerSemicontinuous g ∧ outside r c ≤ g ∧
    ∀ y w, 0 < g y → 0 < F w → F w + g y / w.freq ≤ D (y * w)

protected theorem Shapes.translate (h : Shapes r d c F f D) (u : ℝ) :
    Shapes r d (translate u c) F (left (.central u) f) (left (.central u) D) where
  nonneg v := h.nonneg (v - u)
  integrable := h.integrable.comp_sub_right u
  isBump := h.isBump
  admissible := h.admissible
  isDivisor_inner := h.isDivisor_inner.left _
  isDivisor_outer := h.isDivisor_outer.left _
  admissible_sup := h.admissible_sup.left _
  disjoint := by rw [← left_inf, h.disjoint, left_zero]
  le := (left_mono _ h.le).trans (left_base ..).le
  semicontinuous := h.semicontinuous.comp (continuous_const_mul _)
  inner y w := by simpa only [left_apply, mul_assoc] using h.inner ((Pt.central u : Pt K)⁻¹ * y) w
  outer := by
    obtain ⟨g, i, lsc, le, dom⟩ := h.outer
    refine ⟨left (.central u) g, integrable_left _ i, lsc.comp (continuous_const_mul _), fun x => ?_, fun y w => ?_⟩
    · simpa [outside, indicator, neg_add_eq_sub] using le ((Pt.central u : Pt K)⁻¹ * x)
    · simpa only [left_apply, mul_assoc] using dom ((Pt.central u : Pt K)⁻¹ * y) w

variable (K) in
theorem exists_shapes (pos : 0 < r) : ∃ (c : ℝ → ℝ) (F f D : Pt K → ℝ),
    Shapes r 29 c F f D ∧ Weil.IsTest c ∧ (∀ u, c u ≠ 0 → |u| ≤ 1) ∧ 0 < deg f := by
  obtain ⟨ρ, hρ, third, fifth⟩ : ∃ ρ > 0, ρ ≤ 1 / 3 ∧ ρ ≤ r / 5 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  let c : ContDiffBump (0 : ℝ) := ⟨ρ, 1, hρ, by linarith⟩
  have hc (u) (ne : c u ≠ 0) : |u| < 1 := by simpa using c.support_eq.le ne
  obtain ⟨χ, hχ, le, one, near⟩ := exists_plateau_ball (1 : Pt K) (r := 2 * ρ) (r' := 3 * ρ) (by linarith)
  replace le (x) : χ x ≤ 1 := le x
  let A (a b : ℝ) : Set (Pt K) := {x | |x.u| < a ∧ b < dist x.sheet 1}
  have opn (a b) : IsOpen (A a b) := (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))
  have div (a b) := isDivisor_indicator (opn a b).measurableSet
    ((Pt.isCompact_preimage_u (isCompact_Icc (a := -a) (b := a))).isBounded.subset fun x h => abs_le.1 h.1.le)
  have freq (w : Pt K) (h : dist w 1 ≤ 1) : 1 / w.freq ≤ 3 := by
    rw [one_div, Pt.freq, ← exp_neg]
    exact (exp_le_exp.2 ((neg_le_abs _).trans (w.abs_u_le.trans h))).trans exp_one_lt_three.le
  have lives : LivesNear 0 1 χ := fun x ne => by rw [sub_zero]; linarith [x.abs_u_le, near x ne]
  refine ⟨c, (4 : ℝ) • χ, (ball 1 ρ).indicator 1, (7 : ℝ) • (A 2 ρ).indicator 1, ?_, ⟨c.contDiff, c.hasCompactSupport⟩,
    fun u ne => (hc u ne).le, ?_⟩
  swap
  · rw [deg_indicator measurableSet_ball]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ hρ).ne' measure_ball_ne_top
  refine ⟨c.nonneg', c.integrable, hχ.isBump.smul (by simp), (lives.smul 4).admissible (a := 4) zero_le_one
    (by simpa using le) (by norm_num), isDivisor_indicator measurableSet_ball isBounded_ball, (div ..).smul (by simp),
    LivesNear.admissible (u := 0) (R := 2) (a := 7) (fun x => ?_) (by simp) (fun x => ?_) (by norm_num), funext fun x => ?_,
    indicator_le' (fun x h => (c.one_of_mem_closedBall ?_).ge) fun _ _ => c.nonneg,
    isOpen_ball.lowerSemicontinuous_indicator zero_le_one, fun y w hy hw => ?_, (A 1 (4 * ρ)).indicator 1,
    (div ..).integrable, (opn ..).lowerSemicontinuous_indicator zero_le_one, fun x => ?_, fun y w hy hw => ?_⟩
  · have := x.abs_u_le
    simp only [Pi.sup_apply, Pi.smul_apply, indicator, A, mem_ball, mem_setOf_eq, smul_eq_mul, sub_zero]
    grind
  · simp only [Pi.sup_apply, Pi.smul_apply, indicator]; split_ifs <;> simp
  · have : dist x.sheet 1 ≤ _ := x.dist_sheet_le 1
    simp only [Pi.inf_apply, Pi.smul_apply, indicator, A, mem_ball, mem_setOf_eq, smul_eq_mul, Pi.one_apply, Pi.zero_apply]
    grind
  · simpa using x.abs_u_le.trans (le_of_lt h)
  · replace hy := mem_of_indicator_ne_zero hy.ne'
    replace hw := mem_of_indicator_ne_zero hw.ne'
    have : dist w 1 ≤ 2 * ρ := by linarith [dist_triangle_right (y * w) y 1, y.dist_mul_self w, mem_ball.1 hy, mem_ball.1 hw]
    simp only [indicator_of_mem hy, indicator_of_mem hw, Pi.one_apply, Pi.smul_apply, one w this, smul_eq_mul]
    linarith [freq w (by linarith)]
  · have := hc x.u
    have := c.le_one (x := x.u)
    simp only [outside, indicator, A, mem_setOf_eq, base_apply, Pi.one_apply]
    grind
  · replace hy := mem_of_indicator_ne_zero hy.ne'
    replace hw := near w (right_ne_zero_of_mul hw.ne')
    have : y * w ∈ A 2 ρ := ⟨(abs_add_le y.u w.u).trans_lt (by linarith [hy.1, w.abs_u_le]), by
      linarith [hy.2, dist_triangle_left y.sheet 1 (y * w).sheet, (y * w).dist_sheet_le y, y.dist_mul_self w]⟩
    simp only [indicator_of_mem hy, indicator_of_mem this, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    linarith [freq w (by linarith), le w]

end FontaineMazurTheory.Cover.Sections
