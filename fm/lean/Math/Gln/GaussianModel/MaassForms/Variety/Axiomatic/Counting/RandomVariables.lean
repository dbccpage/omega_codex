import Gln.GaussianModel.Foundations.Slopes.ConvexAnalysis

namespace Maass.Varieties.Printed.Counting
open MeasureTheory Filter Topology Set Real

class IsMult (μ : Measure ℝ) : Prop extends IsFiniteMeasure μ where
  one_le : ∀ᵐ x ∂μ, 1 ≤ x
  integrable : Integrable (fun x => x) μ

variable (μ ν : Measure ℝ) [IsMult μ] [IsMult ν] {φ : ℝ → ℝ} {x : ℝ}

theorem ae_one_le : ∀ᵐ x ∂μ, 1 ≤ x := IsMult.one_le

instance : IsMult 0 := { one_le := by simp, integrable := by simp }
instance : IsMult (μ + ν) := { one_le := by simp [ae_add_measure_iff, ae_one_le], integrable := IsMult.integrable.add_measure IsMult.integrable }

instance (c : ℝ) : IsMult (ENNReal.ofReal c • μ) :=
  have := μ.smul_finite (c := .ofReal c) (by simp)
  { one_le := Measure.ae_smul_measure (ae_one_le _) _, integrable := IsMult.integrable.smul_measure (by simp) }

instance {α : Type*} (s : Finset α) (μ : α → Measure ℝ) [∀ a, IsMult (μ a)] : IsMult (∑ a ∈ s, μ a) :=
  Finset.sum_induction _ IsMult (fun _ _ _ _ => inferInstance) inferInstance fun _ _ => inferInstance

@[fun_prop] theorem integrable_min (Λ : ℝ) : Integrable (fun x => min x Λ) μ := IsMult.integrable.inf (integrable_const Λ)

theorem integral_min_of_le_one {Λ : ℝ} (l : Λ ≤ 1) : ∫ x, min x Λ ∂μ = μ.real univ * Λ := by
  rw [integral_congr_ae ((ae_one_le μ).mono fun x h => min_eq_right (l.trans h))]; simp

theorem ext_of_min (h : ∀ Λ, 1 ≤ Λ → ∫ x, min x Λ ∂μ = ∫ x, min x Λ ∂ν) : μ = ν := by
  have m : μ.real univ = ν.real univ := by simpa [integral_min_of_le_one] using h 1 le_rfl
  have e (Λ : ℝ) : ∫ x, min x Λ ∂μ = ∫ x, min x Λ ∂ν := (le_total 1 Λ).elim (h Λ) fun l => by simp [integral_min_of_le_one, l, m]
  have t (μ : Measure ℝ) [IsMult μ] : Tendsto (fun Λ => ∫ x, min x Λ ∂μ) atTop (𝓝 (∫ x, x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x => x) (.of_forall fun _ => by fun_prop)
      ((eventually_ge_atTop 1).mono fun Λ l => (ae_one_le μ).mono fun x h => by rw [norm_eq_abs]; grind) IsMult.integrable
      (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_ge_atTop x).mono fun _ h => (min_eq_left h).symm))
  have i := tendsto_nhds_unique ((t μ).congr e) (t ν)
  refine GaussianFoundations.HarderNarasimhanLattice.measure_ext_of_integral_posPart_add IsMult.integrable IsMult.integrable fun w => ?_
  simp only [show ∀ x, max (x + w) 0 = x - min x (-w) by grind]
  rw [integral_sub IsMult.integrable (integrable_min ..), integral_sub IsMult.integrable (integrable_min ..), i, e]

structure Gain (φ : ℝ → ℝ) : Prop where
  mono : MonotoneOn φ (Ici 1)
  concave : ConcaveOn ℝ (Ici 1) φ

theorem gain_log : Gain log := have s : Ici (1 : ℝ) ⊆ Ioi 0 := Ici_subset_Ioi.2 one_pos
  ⟨strictMonoOn_log.monotoneOn.mono s, strictConcaveOn_log_Ioi.concaveOn.subset s (convex_Ici _)⟩

theorem gain_rpow {c p : ℝ} (c0 : 0 ≤ c) (p0 : 0 ≤ p) : Gain fun x => -(c / x) ^ p := by
  refine ⟨fun x (h : 1 ≤ x) y (k : 1 ≤ y) l => by gcongr, convex_Ici _, fun x (h : 1 ≤ x) y (k : 1 ≤ y) a b a0 b0 s => ?_⟩
  have e {x : ℝ} (h : 1 ≤ x) : (c / x) ^ p = c ^ p * exp (-p * log x) := by
    rw [div_rpow c0 (by linarith), rpow_def_of_pos (x := x) (by linarith), div_eq_mul_inv, ← exp_neg]; ring_nf
  have u := gain_log.2.2 h k a0 b0 s
  have v := convexOn_exp.2 (mem_univ (-p * log x)) (mem_univ (-p * log y)) a0 b0 s
  simp only [smul_eq_mul] at u v ⊢
  have w := (exp_le_exp.2 (show -p * log (a * x + b * y) ≤ _ by linear_combination p * u)).trans v
  rw [e h, e k, e (x := a * x + b * y) (by nlinarith)]
  linear_combination c ^ p * w

theorem Gain.integrable (g : Gain φ) : Integrable φ μ := by
  have m : Monotone fun x => φ (max x 1) := fun x y l => g.1 (by simp) (by simp) (by gcongr)
  have s : φ 1 ≤ φ 2 := g.1 (by simp) (by simp) (by simp)
  refine integrable_of_le_of_le (g₁ := fun _ => φ 1) (g₂ := fun x => φ 2 + (φ 2 - φ 1) * x)
    (m.measurable.aestronglyMeasurable.congr ((ae_one_le μ).mono fun x h => by simp [h])) ((ae_one_le μ).mono fun x h => g.1 (by simp) h h)
    ((ae_one_le μ).mono fun x h => ?_) (integrable_const _) ((integrable_const _).add (IsMult.integrable.const_mul _))
  obtain l | l := le_or_gt x 2
  · nlinarith [g.1 h (by simp) l]
  · have := g.2.slope_anti_adjacent (x := 1) (by simp) h one_lt_two l
    rw [div_le_iff₀ (by linarith)] at this
    linarith

@[fun_prop] theorem integrable_log : Integrable log μ := gain_log.integrable μ

theorem integrable_rpow {c p : ℝ} (c0 : 0 ≤ c) (p0 : 0 ≤ p) : Integrable (fun x => (c / x) ^ p) μ := by
  simpa using ((gain_rpow c0 p0).integrable μ).fun_neg

@[fun_prop] theorem integrable_div (c : ℝ) : Integrable (fun x => c / x) μ := by
  simpa [div_eq_mul_inv] using (integrable_rpow μ zero_le_one zero_le_one).const_mul c

noncomputable def broken (φ : ℝ → ℝ) (h : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  φ 1 + ∑ j ∈ Finset.range m, (φ (1 + (j + 1) * h) - φ (1 + j * h)) / h * (min x (1 + (j + 1) * h) - min x (1 + j * h))

theorem broken_succ (φ : ℝ → ℝ) (h : ℝ) (m : ℕ) (x : ℝ) :
    broken φ h (m + 1) x = broken φ h m x + (φ (1 + (m + 1) * h) - φ (1 + m * h)) / h * (min x (1 + (m + 1) * h) - min x (1 + m * h)) := by
  simp only [broken, Finset.sum_range_succ, add_assoc]

theorem Gain.broken_bounds (g : Gain φ) {h : ℝ} (p : 0 < h) (x1 : 1 ≤ x) (m : ℕ) : (1 + m * h ≤ x → broken φ h m x = φ (1 + m * h)) ∧
    broken φ h m x ∈ Icc (φ 1) (φ x) ∧ ∀ y, 1 ≤ y → y ≤ 1 + m * h → y + h ≤ x → φ y ≤ broken φ h m x := by
  induction m with
  | zero => simpa [broken] using ⟨g.1 (by simp) x1 x1, fun y a b _ => g.1 a (by simp) b⟩
  | succ m ih =>
  obtain ⟨a, ⟨b, c⟩, d⟩ := ih
  have u : 1 ≤ 1 + m * h := by simp [p]
  have l : 1 + m * h < 1 + (m + 1) * h := by linarith
  have v := u.trans l.le
  have le : broken φ h m x ≤ broken φ h (m + 1) x := by
    rw [broken_succ]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.2 (g.1 u v l.le)) p.le) (sub_nonneg.2 (min_le_min_left _ l.le)))
  have e (k : 1 + (m + 1) * h ≤ x) : broken φ h (m + 1) x = φ (1 + (m + 1) * h) := by
    rw [broken_succ, a (l.le.trans k), min_eq_right k, min_eq_right (l.le.trans k), show 1 + (m + 1) * h - (1 + m * h) = h by ring]; simp [p.ne']
  push_cast
  refine ⟨e, ⟨b.trans le, ?_⟩, fun y y1 k s => ?_⟩
  · obtain k | k := le_or_gt x (1 + m * h)
    · simpa [broken_succ, k, k.trans l.le]
    obtain k' | k' := le_or_gt (1 + (m + 1) * h) x
    · exact (e k').trans_le (g.1 v x1 k')
    have := g.2.slope_anti_adjacent u v k k'
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
    rw [broken_succ, a k.le, min_eq_left k'.le, min_eq_right k.le, ← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ p]
    linarith
  · obtain k' | k' := le_total y (1 + m * h)
    exacts [(d y y1 k' s).trans le, (g.1 y1 v k).trans (e (by linarith)).ge]

theorem Gain.tendsto_broken (g : Gain φ) (x1 : 1 ≤ x) : Tendsto (fun n : ℕ => broken φ (1 / (n + 1)) (n * (n + 1)) x) atTop (𝓝 (φ x)) := by
  have b (n : ℕ) := (g.broken_bounds (h := 1 / (n + 1)) (by positivity) x1 (n * (n + 1))).2
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => .of_forall fun n => (b n).1.2.trans_lt l⟩
  obtain rfl | x1 := x1.eq_or_lt
  · exact .of_forall fun n => l.trans_le (b n).1.1
  have c : ContinuousAt φ x := g.2.continuousOn_interior.continuousAt (by simpa using Ioi_mem_nhds x1)
  obtain ⟨y, lt, y1, k⟩ := ((lt_mem_nhds x1).and (c.eventually_const_lt l)).exists_lt
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop y, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.2 lt)] with n u v
  exact k.trans_le ((b n).2 y y1.le (by push_cast; field_simp; linarith) (by linarith))

theorem Gain.integral_le (g : Gain φ) (e : μ.real univ = ν.real univ) (le : ∀ Λ, 0 ≤ Λ → ∫ x, min x Λ ∂μ ≤ ∫ x, min x Λ ∂ν) :
    ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν := by
  have i (μ : Measure ℝ) [IsMult μ] (h m) : Integrable (broken φ h m) μ := by unfold broken; fun_prop
  have t (μ : Measure ℝ) [IsMult μ] := tendsto_integral_of_dominated_convergence (μ := μ) (fun x => max |φ 1| |φ x|) (fun _ => (i μ _ _).1)
    ((integrable_const _).sup (g.integrable μ).abs) (fun n => (ae_one_le μ).mono fun x h =>
      have b := (g.broken_bounds (h := 1 / (n + 1)) (by positivity) h (n * (n + 1))).2.1
      abs_le_max_abs_abs b.1 b.2) ((ae_one_le μ).mono fun _ => g.tendsto_broken)
  refine le_of_tendsto_of_tendsto' (t μ) (t ν) fun n => ?_
  have p : 0 < 1 / (n + 1 : ℝ) := by positivity
  generalize 1 / (n + 1 : ℝ) = h at p ⊢
  have u (m : ℝ) (z : 0 ≤ m) : 1 + m * h ∈ Ici 1 := by simp [p, z]
  have s (μ : Measure ℝ) [IsMult μ] (m : ℕ) : ∫ x, broken φ h (m + 1) x ∂μ = ∫ x, broken φ h m x ∂μ +
      (φ (1 + (m + 1) * h) - φ (1 + m * h)) / h * (∫ x, min x (1 + (m + 1) * h) ∂μ - ∫ x, min x (1 + m * h) ∂μ) := by
    simp only [broken_succ]
    rw [integral_add (i ..) (by fun_prop), integral_const_mul, integral_sub (by fun_prop) (by fun_prop)]
  have k (m : ℕ) : (φ (1 + (m + 1) * h) - φ (1 + m * h)) / h * (∫ x, min x (1 + m * h) ∂ν - ∫ x, min x (1 + m * h) ∂μ) ≤
      ∫ x, broken φ h m x ∂ν - ∫ x, broken φ h m x ∂μ := by
    induction m with
    | zero => simp [broken, integral_min_of_le_one, e]
    | succ m ih =>
      have a := g.2.slope_anti_adjacent (y := 1 + (m + 1) * h) (u m (by simp)) (u (m + 1 + 1) (by positivity)) (by linarith) (by linarith)
      simp only [show ∀ m : ℝ, 1 + (m + 1) * h - (1 + m * h) = h by grind] at a
      rw [s, s]; push_cast
      linarith [mul_le_mul_of_nonneg_right a (sub_nonneg.2 (le (1 + (m + 1) * h) (by positivity)))]
  exact sub_nonneg.1 (le_trans (mul_nonneg (div_nonneg (sub_nonneg.2 (g.1 (u _ (by positivity)) (u _ (by positivity)) (by linarith))) p.le)
    (sub_nonneg.2 (le _ (by positivity)))) (k _))

theorem integrableOn_min (x1 : 1 ≤ x) : IntegrableOn (fun Λ => min x Λ / Λ ^ 2) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos).const_mul x).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun Λ (l : 1 < Λ) => ?_)
  rw [norm_of_nonneg (by positivity), rpow_neg (by positivity), rpow_two, ← div_eq_mul_inv]
  gcongr; simp

theorem integral_min_div (x1 : 1 ≤ x) : ∫ Λ in Ioi 1, min x Λ / Λ ^ 2 = 1 + log x := by
  have x0 : 0 < x := by positivity
  rw [← intervalIntegral.integral_interval_add_Ioi (b := x) (integrableOn_min x1) ((integrableOn_min x1).mono_set (Ioi_subset_Ioi x1)),
    intervalIntegral.integral_congr (g := fun Λ => Λ⁻¹), integral_inv_of_pos one_pos x0,
    setIntegral_congr_fun (g := fun Λ => x * Λ ^ (-2 : ℝ)) measurableSet_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) x0]
  · norm_num [rpow_neg_one, x0.ne', add_comm]
  · intro Λ (l : x < Λ)
    simp only [min_eq_left l.le, rpow_neg (x0.trans l).le, rpow_two, div_eq_mul_inv]
  · rw [uIcc_of_le x1]
    intro Λ ⟨a, b⟩
    simp only [min_eq_right b]; field_simp

theorem integral_hull : IntegrableOn (fun Λ => (∫ x, min x Λ ∂μ) / Λ ^ 2) (Ioi 1) ∧
    ∫ Λ in Ioi 1, (∫ x, min x Λ ∂μ) / Λ ^ 2 = μ.real univ + ∫ x, log x ∂μ := by
  have i : Integrable (Function.uncurry fun x Λ : ℝ => min x Λ / Λ ^ 2) (μ.prod (volume.restrict (Ioi 1))) := by
    refine (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; fun_prop)).2 ⟨(ae_one_le μ).mono fun _ => integrableOn_min,
      ((integrable_const 1).add (integrable_log μ)).congr ((ae_one_le μ).mono fun x h => (integral_min_div h).symm.trans ?_)⟩
    exact setIntegral_congr_fun measurableSet_Ioi fun Λ (l : 1 < Λ) => (norm_of_nonneg (by positivity)).symm
  simp only [← integral_div]
  refine ⟨i.integral_prod_right, ?_⟩
  rw [← integral_integral_swap i, integral_congr_ae ((ae_one_le μ).mono fun _ => integral_min_div), integral_add (by fun_prop) (by fun_prop)]
  simp

end Maass.Varieties.Printed.Counting
