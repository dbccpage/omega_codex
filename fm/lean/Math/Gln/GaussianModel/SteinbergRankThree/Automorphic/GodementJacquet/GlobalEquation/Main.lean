import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.GlobalEquation.ZetaIntegrals
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalTestFunctions
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.FunctionalEquations

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Whole

open NumberField GaussianFoundations.Ideles Filter Topology ComplexConjugate
open MeasureTheory hiding integral
open Euler (product HasEuler)
open Statement (Eigenform)
open Complex (I)

variable [Datum] (f : Eigenform E D) (χ : Global)

@[fun_prop] theorem continuous_form : Continuous (form f) := f.continuous

def factor (x : AdelicAlgebraˣ) (y : ∀ p : placesWithInfinite f.S, (loc p).G) (Φ : ∀ p : placesWithInfinite f.S, Alg (loc p).K → ℂ) (s : ℂ) : ℂ :=
  near f x y fun p => direct ((loc p).comp χ) s (Φ p)

theorem factor_eq (x y Φ) (z s : ℂ) : factor f χ x y Φ s = ∫ g, (∏ p : placesWithInfinite f.S, direct ((loc p).comp χ) z (Φ p) (g p)) *
    form f (x * glue _ g * glue _ y) * (Real.log (size (glue _ g)) * (s - z)).exp := by
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [direct, Finset.prod_mul_distrib, prod_weight]
  have n := Complex.ofReal_ne_zero.2 (size_pos (glue _ g)).ne'
  rw [Complex.ofReal_log (size_pos _).le, ← Complex.cpow_def_of_ne_zero n, show s + 1 = z + 1 + (s - z) by ring, Complex.cpow_add _ _ n]; ring

theorem differentiable_factor (x y) {Φ} (t : ∀ p : placesWithInfinite f.S, (loc p).IsTest (Φ p)) : Differentiable ℂ (factor f χ x y Φ) := by
  rw [funext (factor_eq f χ x y Φ 0)]; simp only [sub_zero]
  have c (p) := (t p).continuous
  refine differentiable_mellin _ (by unfold direct; fun_prop) (Complex.continuous_ofReal.comp (.log (by fun_prop) fun _ => (size_pos _).ne'))
    (.of_support_subset_isCompact (isCompact_univ_pi fun p => (t p).compact_units.isCompact) fun g h p _ => subset_closure ?_)
  exact left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) p (by simp))

theorem exists_damping {x} (n : form f x ≠ 0) (R : ℝ) (z : ℂ) : ∃ Φ, (∀ p : placesWithInfinite f.S, (loc p).IsTest (Φ p)) ∧ factor f χ x 1 Φ z ≠ 0 ∧
    ∀ s, |s.re| ≤ R → ‖factor f χ x 1 Φ s‖ ≤ 2 * ‖factor f χ x 1 Φ z‖ := by
  replace n := norm_pos_iff.2 n
  have c : Continuous fun g => Real.log (size (glue (placesWithInfinite f.S) g)) := .log (by fun_prop) fun _ => (size_pos _).ne'
  have e : ∀ᶠ g in 𝓝 1, ‖form f x - form f (x * glue (placesWithInfinite f.S) g)‖ < ‖form f x‖ / 3 ∧
      ‖form f (x * glue _ g)‖ * (|Real.log (size (glue _ g))| * (R + |z.re|)).exp < 4 / 3 * ‖form f x‖ :=
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using n)).and
      (ContinuousAt.eventually_lt (.mul (by fun_prop) (c.abs.mul_const _).rexp.continuousAt) continuousAt_const (by simp; linarith))
  rw [nhds_pi] at e
  obtain ⟨_, _, U, u, e⟩ := Filter.mem_pi.1 e
  choose b t o i m using fun p : placesWithInfinite f.S => exists_bump p (u p)
  choose Φ T d using fun p => (t p).exists_direct ((loc p).comp χ) z
  let B (g : ∀ p : placesWithInfinite f.S, (loc p).G) := ∏ p, b p (g p)
  have one : ∫ g, B g = 1 := (integral_fintype_prod_volume_eq_prod fun p (g : (loc p.1).G) => b p g).trans (by simp [i])
  replace e {g} (h : B g ≠ 0) := @e g fun p _ => Units.val_injective.mem_set_image.1 (m p (subset_closure (Finset.prod_ne_zero_iff.1 h p (by simp))))
  have le {H : _ → ℂ} {C} (h : ∀ g, B g ≠ 0 → ‖H g‖ ≤ C) (g) : ‖B g * H g‖ ≤ B g * C := by
    have : 0 ≤ B g := Finset.prod_nonneg fun p _ => o p _
    by_cases z : B g = 0
    · simp [z]
    · grw [norm_mul, Complex.norm_of_nonneg this, h g z]
  have j (C) := (integrable_of_integral_eq_one one).mul_const C
  have mean {H : _ → ℂ} {C} (h : ∀ g, B g ≠ 0 → ‖H g‖ ≤ C) : ‖∫ g, B g * H g‖ ≤ C :=
    (norm_integral_le_of_norm_le (j C) (.of_forall (le h))).trans (by rw [integral_mul_const, one, one_mul])
  have q (s) : factor f χ x 1 Φ s = ∫ g, B g * (form f (x * glue _ g) * (Real.log (size (glue _ g)) * (s - z)).exp) := by
    simp only [factor_eq f χ x 1 Φ z, d, B, Complex.ofReal_prod, map_one, mul_one, mul_assoc]
  have near : ‖form f x - factor f χ x 1 Φ z‖ ≤ ‖form f x‖ / 3 := by
    have k := (integrable_of_integral_eq_one one).ofReal (𝕜 := ℂ)
    have a := (j _).mono' (k.1.mul (Continuous.aestronglyMeasurable (by fun_prop))) (.of_forall (le fun g h => (e h).1.le))
    have := integral_sub (k.mul_const (form f x)) a
    simp only [Pi.mul_apply, ← mul_sub, sub_sub_cancel] at this
    rw [integral_mul_const, integral_ofReal, one] at this
    simpa [q, show ∫ g, (B g : ℂ) * form f (x * glue _ g) = _ from this] using mean fun g h => (e h).1.le
  have := norm_sub_norm_le (form f x) (factor f χ x 1 Φ z)
  refine ⟨Φ, T, norm_pos_iff.1 (by linarith), fun s l => le_trans (b := 4 / 3 * ‖form f x‖) ?_ (by linarith)⟩
  rw [q]; refine mean fun g h => le_trans ?_ (e h).2.le
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.sub_re]
  gcongr _ * Real.exp ?_
  grw [← l, ← abs_sub, ← abs_mul, ← le_abs_self]

omit [Datum] in
theorem entire_ext {g h : ℂ → ℂ} (a : Differentiable ℂ g) (b : Differentiable ℂ h) (e : ∀ s, 5 < s.re → g s = h s) (s) : g s = h s :=
  congrFun (AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 6) (fun z _ => a.analyticAt z) (fun z _ => b.analyticAt z)
    ((continuousAt_const.eventually_lt Complex.continuous_re.continuousAt (by norm_num)).mono e)) s

variable [HasTheta] [HasEuler] {f} (h : IsForm (form f))
include h

theorem exists_zeta : ∃ c, ∀ x y Φ, (∀ p : placesWithInfinite f.S, (loc p).IsTest (Φ p)) → ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ R, ∃ C, ∀ s, |s.re| ≤ R → ‖Z s‖ ≤ C) ∧ ∀ s, 5 < s.re → Z s = product f χ s * factor f χ x y Φ s ∧
      Z (1 - s) = c * (size (centre (diff f.S * period f χ)⁻¹) : ℂ) ^ (s + 1) * conj (product f χ (conj s)) *
        near f x y fun p => dual (loc p).e ((loc p).comp χ) (1 - s) (Φ p) := by
  obtain ⟨c, -, k⟩ := HasTheta.continues
  obtain ⟨b, e⟩ := zeta_dual f χ
  refine ⟨c * b, fun x y Φ t => ?_⟩
  obtain ⟨Z, d, l, z⟩ := k _ _ x ((h.translate (glue _ y)).twist χ) (isBruhat_test χ t)
  have w (Ψ s) (j : AdelicAlgebraˣ → AdelicAlgebraˣ) : zeta Ψ (fun g => χ (det (x * j g) : Idele E) * form f (x * j g * glue _ y)) s =
      χ (det x : Idele E) * zeta Ψ (fun g => twistedTranslate₂ f χ x y (j g)) s := by
    rw [zeta, zeta, ← integral_const_mul]; refine congrArg _ (funext fun g => ?_)
    rw [map_mul det, QuotientGroup.mk_mul, map_mul, Circle.coe_mul, twistedTranslate₂]; ring
  have n : farVolume f ≠ 0 := (exists_core_integral f).choose_spec.1
  refine ⟨fun s => Z s / (χ (det x : Idele E) * farVolume f), d.div_const _, fun R => ?_, fun s l => ?_⟩
  · obtain ⟨C, l⟩ := l R
    exact ⟨C / _, fun s k => (norm_div ..).trans_le (div_le_div_of_nonneg_right (l s k) (norm_nonneg _))⟩
  obtain ⟨p, q⟩ := z s (by linarith)
  dsimp only
  rw [p, q, w _ _ fun g => g, w, e x y Φ s t l, zeta_direct χ x y t l, factor]
  have := (χ (det x : Idele E)).coe_ne_zero
  constructor <;> field_simp

theorem exists_L {x} (n : form f x ≠ 0) : ∃ L, Differentiable ℂ L ∧ ∀ s : ℂ, 5 < s.re → L s = product f χ s := by
  obtain ⟨c, k⟩ := exists_zeta χ h
  choose Φ t m _ using exists_damping f χ n 0
  choose Z d _ e using fun z => k x 1 _ (t z)
  have a (z) := differentiable_factor f χ x 1 (t z)
  refine ⟨fun s => Z s s / factor f χ x 1 (Φ s) s, fun z => ((d z z).div (a z z) (m z)).congr_of_eventuallyEq ?_,
    fun s l => (div_eq_iff (m s)).2 (e s s l).1⟩
  refine ((a z z).continuousAt.eventually_ne (m z)).mono fun s h => (div_eq_div_iff (m s) h).2 ?_
  exact entire_ext ((d s).fun_mul (a z)) ((d z).fun_mul (a s)) (fun u l => by rw [(e s u l).1, (e z u l).1, mul_right_comm]) s

omit h in
instance hasGlobal : HasGlobal where
  out {f} h := by
    replace h : IsForm (form f) := HasTheta.isForm h
    obtain ⟨x, n⟩ : ∃ x, form f x ≠ 0 := Function.ne_iff.1 f.ne_zero
    obtain ⟨C, b⟩ := h.bounded
    choose L d e using fun χ => exists_L χ h n
    choose c Z a l z using fun χ => exists_zeta χ h
    have q (χ x y Φ t) := entire_ext (a χ x y Φ t) ((d χ).fun_mul (differentiable_factor f χ x y t)) fun s l => by rw [(z χ x y Φ t s l).1, e χ s l]
    refine ⟨⟨L, d, fun χ s l => e χ s l ▸ HasEuler.hasProd f χ l, fun χ R u => ?_, -Real.log (inorm (diff f.S))⟩,
      .ofNormedAddCommGroup (fun g => form f (x * glue _ g)) (by fun_prop) C fun _ => b _, by simpa using n, fun χ => ?_⟩
    · obtain ⟨Φ, t, m, k⟩ := exists_damping f χ n R u
      obtain ⟨C, l⟩ := l χ x 1 Φ t R
      refine ⟨_, (differentiable_factor f χ x 1 t).div_const _, div_self m, C / ‖factor f χ x 1 Φ u‖, fun s r => ⟨?_, ?_⟩⟩
      · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 m)]; exact k s r
      · grw [div_mul_eq_mul_div, mul_comm, ← q χ x 1 Φ t, norm_div, l s r]
    have o : c χ ≠ 0 := fun o => by
      obtain ⟨Φ, t, m, -⟩ := exists_damping f χ n 0 6
      have := entire_ext (h := 0) ((a χ x 1 Φ t).fun_comp (differentiable_id.const_sub 1)) (by fun_prop)
        (fun s l => (z χ x 1 Φ t s l).2.trans (by simp [o])) (1 - 6)
      rw [id, sub_sub_cancel, (z χ x 1 Φ t 6 (by norm_num)).1] at this
      exact mul_ne_zero (HasEuler.ne_zero f χ (by norm_num)) m this
    obtain ⟨r, R⟩ : ∃ r, Real.log (conductor f.S χ) + -Real.log (inorm (diff f.S)) = r := ⟨_, rfl⟩
    have p (s : ℂ) : (size (centre (diff f.S * period f χ)⁻¹) : ℂ) ^ s = (3 * r * s).exp := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (size_pos _).ne'), ← Complex.ofReal_log (size_pos _).le, size_centre, Real.log_pow,
        map_inv, Real.log_inv, map_mul, Real.log_mul (inorm_pos _).ne' (inorm_pos _).ne', inorm_period, Real.log_inv, neg_add_rev, neg_neg, R]; simp
    refine ⟨(c χ * Complex.exp (21 * r))⁻¹, by simp [o], fun t Φ T u y => ?_⟩
    have k := (z χ (x * glue _ u) y Φ T (6 - t * I) (by norm_num)).2
    rw [q, show 1 - (6 - t * I) = -5 + t * I by ring, show conj (6 - t * I) = 6 + t * I by simp [map_ofNat], p,
      show 3 * r * (6 - t * I + 1) = 21 * r - 3 * r * t * I by ring, Complex.exp_sub] at k
    have m := HasEuler.ne_zero f χ (s := 6 + t * I) (by norm_num)
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_mul, ← mul_assoc x, direct_twist, dual_twist, Twists.ratio, R]
    show near f (x * glue _ u) y (fun p => dual _ _ _ (Φ p)) = _ * factor f χ (x * glue _ u) y Φ _
    rw [e χ (6 + t * I) (by norm_num)]
    replace m := (map_ne_zero conj).2 m
    generalize near f _ _ _ = A, factor f _ _ _ _ _ = B, L χ _ = M, conj (product _ _ _) = N, (3 * r * t * I : ℂ) = w at k m
    field_simp at k ⊢
    linear_combination -k

end SteinbergRankThree.Analysis.Standard.Whole
