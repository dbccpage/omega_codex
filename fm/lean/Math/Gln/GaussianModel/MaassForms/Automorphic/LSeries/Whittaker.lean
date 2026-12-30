import Gln.GaussianModel.MaassForms.Automorphic.LSeries.PartialDerivatives

noncomputable section
namespace Maass.Automorphic.Series
open Filter Topology Set
open UpperHalfPlane hiding I
open Complex (I)
open scoped Real RealInnerProductSpace
variable {F : ℂ → ℂ} {f : ℍ → ℂ} {μ : ℂ} {y : ℝ} {n : ℤ} {u w : ℝ → ℂ}

theorem IsSmooth.continuous (h : IsSmooth F) (p : 0 < y) : Continuous fun x : ℝ => F (x + y * I) :=
  continuous_iff_continuousAt.2 fun x => (h.re p x).continuousAt

theorem IsSmooth.hasDerivAt_co (h : IsSmooth F) (p : 0 < y) (n : ℤ) :
    HasDerivAt (fun y : ℝ => co (fun x => F (x + y * I)) n) (co (fun x => Series.along I F (x + y * I)) n) y := by
  have c {F} (h : IsSmooth F) {y : ℝ} (p : 0 < y) : Continuous fun x : ℝ => ex (-(n * x)) * F (x + y * I) := .mul (by fun_prop) (h.continuous p)
  obtain ⟨K, m, s, k⟩ := local_compact_nhds (Ioi_mem_nhds p)
  obtain ⟨C, b⟩ := ((isCompact_uIcc (a := 0) (b := 1)).prod k).exists_bound_of_continuousOn (f := fun p : ℝ × ℝ => Series.along I F (p.1 + p.2 * I))
    ((h.along I).continuousOn.comp (by fun_prop) fun p i => by simpa using s i.2)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F' := fun y x : ℝ => ex (-(n * x)) * Series.along I F (x + y * I)) m
    (mem_of_superset m fun y i => (c h (s i)).aestronglyMeasurable) ((c h p).intervalIntegrable ..) (c (h.along I) p).aestronglyMeasurable
    (.of_forall fun x i y j => ?_) intervalIntegrable_const (.of_forall fun x _ y j => (h.im (s j) x).const_mul _)).2
  simpa using b (x, y) ⟨uIoc_subset_uIcc i, j⟩

theorem periodic_deriv (p : Function.Periodic u 1) (d : ∀ x, HasDerivAt u (w x) x) : Function.Periodic w 1 := fun x =>
  (p.funext ▸ (d (x + 1)).comp_add_const x 1).unique (d x)

theorem co_deriv (p : Function.Periodic u 1) (d : ∀ x, HasDerivAt u (w x) x) (c : Continuous w) (n : ℤ) : co w n = 2 * π * I * n * co u n := by
  have e (x : ℝ) : HasDerivAt (fun x : ℝ => ex (-(n * x))) (-(2 * π * I * n) * ex (-(n * x))) x :=
    ((hasDerivAt_const_mul (n : ℝ)).fun_neg.ofReal_comp.const_mul _).cexp.congr_deriv (by rw [ex]; push_cast; ring)
  rw [co, intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => e x) (fun x _ => d x) (Continuous.intervalIntegrable (by fun_prop) ..)
    (c.intervalIntegrable ..), ex_eq_one.2 ⟨-n, by simp⟩]
  simp [p.eq, mul_assoc, co]

def Whittaker (μ : ℂ) (n : ℤ) (w : ℝ → ℂ) : Prop :=
  ∃ v : ℝ → ℂ, ∀ y > 0, HasDerivAt w (v y) y ∧ HasDerivAt v (((2 * π * n) ^ 2 - μ / y ^ 2) * w y) y

theorem HasEigenvalue.whittaker (h : HasEigenvalue μ f) (k : IsPeriodic f) (n : ℤ) : Whittaker μ n (coeff f n) := by
  have s := h.isSmooth
  refine ⟨fun y => co (fun x => along I (f ∘ ofComplex) (x + y * I)) n, fun y p =>
    ⟨(s.hasDerivAt_co p n).congr_of_eventuallyEq ?_, ((s.along I).hasDerivAt_co p n).congr_deriv ?_⟩⟩
  · filter_upwards [lt_mem_nhds p] with y p
    simp only [comp_ofComplex_eq f p, coeff]
  have q : Function.Periodic (fun x : ℝ => (f ∘ ofComplex) (x + y * I)) 1 := by simpa only [comp_ofComplex_eq f p] using k.periodic y
  have e := co_add (((s.along 1).along 1).continuous p) (((s.along I).along I).continuous p) n
  rw [co_deriv (periodic_deriv q (s.re p)) ((s.along 1).re p) (((s.along 1).along 1).continuous p),
    co_deriv q (s.re p) ((s.along 1).continuous p)] at e
  simp only [h.equation p, co_mul, comp_ofComplex_eq f p] at e
  rw [← coeff] at e
  linear_combination -e - (2 * π * n) ^ 2 * coeff f n y * Complex.I_sq

namespace Whittaker

theorem sub : Whittaker μ n u → Whittaker μ n w → Whittaker μ n fun y => u y - w y
  | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, fun y p => ⟨(a y p).1.sub (b y p).1, ((a y p).2.sub (b y p).2).congr_deriv (by ring)⟩⟩

theorem mul (c : ℂ) : Whittaker μ n u → Whittaker μ n fun y => c * u y
  | ⟨_, a⟩ => ⟨_, fun y p => ⟨(a y p).1.const_mul c, ((a y p).2.const_mul c).congr_deriv (by ring)⟩⟩

theorem eq_zero_of_eventually (h : Whittaker μ n w) (z : ∀ᶠ y in atTop, w y = 0) (p : 0 < y) : w y = 0 := by
  obtain ⟨v, h⟩ := h
  obtain ⟨Y, l, z⟩ := (atTop_basis' y).eventually_iff.1 z
  have a : w =ᶠ[𝓝 (Y + 1)] fun _ => 0 := mem_of_superset (Ici_mem_nhds (lt_add_one Y)) z
  have b := (h (Y + 1) (by linarith)).1.unique ((hasDerivAt_const ..).congr_of_eventuallyEq a)
  have d (t : ℝ) (i : t ≤ -y) := have k := h (-t) (by linarith); (k.1.prodMk k.2).scomp t (hasDerivAt_neg t)
  have e := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := -(Y + 1)) (b := -y) (K := max 1 (‖(2 * π * n : ℂ) ^ 2‖ + ‖μ‖ / y ^ 2))
    (fun t i => (d t i.2).continuousAt.continuousWithinAt) (fun t i => (d t i.2.le).hasDerivWithinAt)
    (by simp [-neg_add_rev, a.eq_of_nhds, b]) (fun t i => ?_) (-y) ⟨by linarith, le_rfl⟩
  · simpa using congr($(e).1)
  rw [neg_one_smul, norm_neg, Function.comp_apply, Prod.norm_mk, Prod.norm_mk, norm_mul]
  refine max_le (le_sup_right.trans (le_mul_of_one_le_left (by positivity) le_sup_left)) ?_
  refine mul_le_mul (le_sup_of_le_right ((norm_sub_le ..).trans ?_)) le_sup_left (by positivity) (by positivity)
  rw [norm_div, norm_pow ((-t : ℝ) : ℂ), Complex.norm_of_nonneg (by linarith [i.2])]
  gcongr; linarith [i.2]

theorem exists_test (μ : ℂ) (z : n ≠ 0) : ∃ Y > 0, ∀ w, Whittaker μ n w → (∃ C, ∀ y > 0, ‖w y‖ ≤ C) → w Y = 0 → ∀ y > 0, w y = 0 := by
  obtain ⟨Y, k⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_nhds (x := μ.re)).div_atTop (tendsto_pow_atTop two_ne_zero)
    |>.eventually_le_const (u := (2 * π * n) ^ 2) (by positivity))).exists_forall_of_atTop
  refine ⟨Y, (k Y le_rfl).1, fun w h ⟨C, b⟩ e y => h.eq_zero_of_eventually ((eventually_gt_atTop Y).mono fun y l => ?_)⟩
  obtain ⟨v, h⟩ := h
  replace h y (i : y ∈ Ici Y) := h y (k y i).1
  have c : ConvexOn ℝ (Ici Y) fun y => ‖w y‖ ^ 2 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici Y) (fun y i => (h y i).1.norm_sq.continuousAt.continuousWithinAt)
      (fun y i => (h y (interior_subset i)).1.norm_sq.hasDerivWithinAt)
      (fun y i => (((h y (interior_subset i)).1.inner ℝ (h y (interior_subset i)).2).const_mul 2).hasDerivWithinAt) fun y i => ?_
    refine mul_nonneg zero_le_two (add_nonneg ?_ real_inner_self_nonneg)
    rw [Complex.inner, mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal, Complex.sub_re, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    exact mul_nonneg (sub_nonneg.2 (mod_cast (k y (interior_subset i : y ∈ Ici Y)).2)) (Complex.normSq_nonneg _)
  have t : Tendsto (fun t => C ^ 2 / (t - Y)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have m : ‖w y‖ ^ 2 / (y - Y) ≤ 0 := ge_of_tendsto t <| (eventually_ge_atTop y).mono fun t i => by
    have s := c.secant_mono self_mem_Ici l.le (l.le.trans i) l.ne' (l.trans_le i).ne' i
    simp only [e, norm_zero, zero_pow two_ne_zero, sub_zero] at s
    refine s.trans ?_
    gcongr
    exacts [by linarith, b t (k t (l.le.trans i)).1]
  simpa using (div_le_iff₀ (sub_pos.2 l)).1 m

theorem line (a : Whittaker μ n u) (b : Whittaker μ n w) (z : n ≠ 0) {A B : ℝ} (c : ∀ y > 0, ‖u y‖ ≤ A) (d : ∀ y > 0, ‖w y‖ ≤ B)
    {x y : ℝ} (p : 0 < x) (q : 0 < y) : u x * w y = w x * u y := by
  obtain ⟨Y, -, h⟩ := exists_test μ z
  have k (x : ℝ) := h _ ((b.mul (u x)).sub (a.mul (w x))) ⟨‖u x‖ * B + ‖w x‖ * A, fun y p =>
    norm_sub_le_of_le (norm_mul_le_of_le le_rfl (d y p)) (norm_mul_le_of_le le_rfl (c y p))⟩
  exact sub_eq_zero.1 (k x (by linear_combination -k Y (by ring) x p) y q)

end Whittaker
end Maass.Automorphic.Series
