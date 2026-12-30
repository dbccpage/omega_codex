import Gln.GaussianModel.Foundations.Motives.NumberFields.Faithful.Separation
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Separation

open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.Faithful
namespace LanglandsGroupTheory.AnyScale.Fields.Faithful
open Finset Filter Topology MeasureTheory GaussianFoundations.Theta
open Ideles hiding Class
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] [Reductions L] {𝓜 : LargeMatrices K L} [AnyScale.Lines 𝓜] {C : ℝ}

theorem exists_apart [PrimeFacts K] [MarksSeparate 𝓜] (B : Bubbles 𝓜 C) {u : Idele K} (u1 : inorm u = 1) (ne : (u : Ideles.Class K) ≠ 1) :
    ∃ (T : Test 𝓜) (c : ℝ), 0 < c ∧ ∃ g > 0, ∀ᶠ x in fine K, ∀ᶠ m in atTop, g ∣ m → c ≤ meanDist 0 (T.val m (u * x)) (T.val m x) := by
  obtain ⟨c₀, p0, b₀, q0, sep⟩ := MarksSeparate.out (𝓜 := 𝓜) u u1 ne
  obtain ⟨c, c0, ec⟩ : ∃ c > 0, 5 * c = (law K).real {z | 2⁻¹ < ‖arch z‖} * c₀ :=
    ⟨_, div_pos (mul_pos (reading_region_volume_pos K) p0) (by simp), mul_div_cancel₀ _ (by simp)⟩
  obtain ⟨C', C0, cong⟩ := Test.exists_congruent B
  obtain ⟨g, g0, small⟩ := Real.exists_nat_pos_inv_lt (div_pos c0 C0)
  rw [lt_div_iff₀' C0] at small
  obtain ⟨b₁, q1, cong⟩ := cong g g0
  have C1 := B.one_le
  have d := density_pos K
  have r := radiusSize_pos K
  obtain ⟨h, h0, eh⟩ : ∃ h > 0, 4 * C * h = (g : ℝ)⁻¹ ^ 2 := ⟨(g : ℝ)⁻¹ ^ 2 / (4 * C), by positivity, by field⟩
  obtain ⟨b₂, q2, fits⟩ := Test.exists_fits 𝓜 h0
  obtain ⟨t, lt⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (lt_min q0 (lt_min q1 q2))).exists
  obtain ⟨w, w1, ew⟩ : ∃ w ≥ 1, h * density K * ((w - 1) / 2 * (C * h)) = 3 * (C * radiusSize K) :=
    ⟨6 * radiusSize K / (h ^ 2 * density K) + 1, le_add_of_nonneg_left (by positivity), by field⟩
  obtain ⟨T, sep⟩ := sep _ (Real.exp_pos (-(t + w)))
  refine ⟨T, c, c0, g, g0, ?_⟩
  obtain ⟨a, big⟩ := ((eventually_cofinite.1 ((cong T).and ((fits T).and ((tendsto_log_pnorm.const_div_atTop
    (4 * (C * radiusSize K + 1) * g)).eventually_le_const c0)))).image fun p => Real.log (pnorm p)).bddAbove
  filter_upwards [(tendsto_atTop_add_const_right _ (-(t + w)) tendsto_pos).eventually
    ((PrimeFacts.mertens (K := K) 2⁻¹ (by simp)).and (eventually_gt_atTop a)), tendsto_inorm.eventually_le_const one_pos] with x ⟨mass, far⟩ x1
  filter_upwards [sep, eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (by positivity : 0 < c / 4)]
  rintro _ sep m0 thick ⟨k, rfl⟩
  generalize ea : pos (x : Ideles.Class K) + -(t + w) = a' at *
  obtain ⟨S, eS⟩ := ((finite_log_le K (a' + w)).subset
    (t := {v | Real.log (pnorm v.1) ∈ Set.Ioc a' (a' + w)}) fun _ h => h.2).exists_finset_coe
  replace mass := (abs_le.1 (mass (a' + w) (by linarith))).1
  rw [← eS, primeMass, finsum_mem_coe_finset] at mass
  have window {p} (h : p ∈ S) : Real.log (pnorm p.1) ∈ Set.Ioc a' (a' + w) := eS.le h
  have good {p} (h : p ∈ S) := not_not.1 fun n => (big ⟨p.1, n, rfl⟩).not_gt (far.trans (window h).1)
  have moderate {p} (h : p ∈ S) : inorm (x / primeIdele p.1) ∈ Set.Icc (Real.exp (-(t + w))) (Real.exp (-t)) := by
    rw [inorm_eq_exp, QuotientGroup.mk_div, pos_div, ← primeClass, pos_primeClass]
    constructor <;> apply Real.exp_le_exp.2 <;> linarith [(window h).1, (window h).2]
  have le {v} (v1 : inorm v = 1) {p} (h : p ∈ S) : inorm (v * x / primeIdele p.1) ≤ min b₀ (min b₁ b₂) := by
    rw [mul_div_assoc, map_mul, v1, one_mul]; exact (moderate h).2.trans lt
  simp only [le_min_iff] at le
  have F {v} (v1 : inorm v = 1) {p} (h : p ∈ S) := (good h).2.1 _ (le v1 h).2.2
  let δ (v : Idele K) (p : DegOne K) := T.count g k (v * x / primeIdele p.1) - T.count g k (v * x) - C * h
  have total {v} (v1 : inorm v = 1) : h * density K * ∑ p ∈ S, Real.log (pnorm p.1) / pnorm p.1 * δ v p ≤ C * radiusSize K := by
    simpa only [sum_map] using! Test.sum_count B (x := v * x) (S := S.map (.subtype _)) (by simpa [v1]) (forall_mem_map.2 fun p => F v1) m0
  obtain ⟨p, s, low⟩ : ∃ p ∈ S, δ u p + δ 1 p ≤ C * h := by
    by_contra! H
    have := sum_le_sum fun p s => mul_le_mul_of_nonneg_left (H p s).le (by positivity : 0 ≤ Real.log (pnorm p.1) / pnorm p.1)
    simp only [← sum_mul, mul_add, sum_add_distrib] at this
    have e := ew.ge
    grw [show (w - 1) / 2 ≤ ∑ p ∈ S, Real.log (pnorm p.1) / pnorm p.1 by linarith, this] at e
    linarith [total u1, total (map_one _), (by positivity : 0 < C * radiusSize K)]
  have y0 := inorm_pos (x / primeIdele p.1)
  have lp := log_pnorm_pos p.1
  set V := ((g : ℝ)⁻¹ * (g * k : ℕ) / inorm (x / primeIdele p.1) * Real.log (pnorm p.1)) • 𝓜.div (some p.1)
  have up {v} (v1 : inorm v = 1) : -2 * (C * h) ≤ δ v p := by
    have := Test.count_prime B (F v1 s) m0 1
    rw [pow_one, div_mul_cancel] at this; unfold δ; linarith
  have near {v} (v1 : inorm v = 1) (l : δ v p ≤ 3 * (C * h)) : meanDist V (T.val (g * k) (v * x)) (T.val (g * k) (v * (x / primeIdele p.1))) ≤ c := by
    have := (good s).1 k (Nat.pos_of_mul_pos_left m0) _ (le v1 s).2.1 1
    rw [pow_one, div_mul_cancel] at this
    specialize this (by unfold δ at l; linarith) _ le_rfl
    rw [mul_div_assoc v, map_mul, v1, one_mul] at this
    exact this.trans small.le
  have h1 := near u1 (by linarith [up (map_one _)])
  have h2 := near (map_one _) (by linarith [up u1])
  simp only [one_mul] at h2
  have h3 := T.meanDist_liouville B (x := x / primeIdele p.1) (x' := u * (x / primeIdele p.1)) (V := V) m0
    (by simpa only [one_mul] using (F (map_one _) s).le_one) (by simp [u1]) (.smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity))
  have h4 : 4 * ((C * radiusSize K + 1) * ((g * k : ℕ) / inorm (x / primeIdele p.1))) / ddeg V ≤ c :=
    le_of_eq_of_le (by rw [map_smul, 𝓜.divisorDegree_div, smul_eq_mul]; field) (good s).2.2
  have st := T.isStep_val (g * k)
  have h5 : 5 * c ≤ meanDist 0 (T.val (g * k) (u * (x / primeIdele p.1))) (T.val (g * k) (x / primeIdele p.1)) := by
    have R : MeasurableSet {z : Adele K | 2⁻¹ < ‖arch z‖} := (isOpen_lt continuous_const (by fun_prop)).measurableSet
    rw [ec, ← smul_eq_mul, ← integral_indicator_const _ R]
    refine mean_mono ((integrable_const _).indicator R) (integrable_dist (st _) (st _)) fun z m => Set.indicator_apply_le' (fun r => ?_) fun _ => dist_nonneg
    have r : 2⁻¹ < ‖arch z‖ := r
    simpa only [Test.val, r, ↓reduceIte, dist_red_zero, dist_stack, expect_eq_sum_div_card, card_range] using
      sep _ ⟨(moderate s).1, by simpa only [one_mul] using (le (map_one _) s).1⟩ z m r
  linarith [meanDist_le_zero (V := V) (st (u * x)) (st x),
    (abs_le.1 (abs_meanDist_sub (V := V) (st (u * x)) (st x) (st (u * (x / primeIdele p.1))) (st (x / primeIdele p.1)))).1]

end LanglandsGroupTheory.AnyScale.Fields.Faithful
