import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Defs

noncomputable section
namespace GaussianFoundations.Flag.IsYoung
open MeasureTheory Set Filter Topology ENNReal
variable {φ : ℝ → ℝ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem rpow {k : ℝ} (h : 1 ≤ k) : IsYoung (|·| ^ k) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b p q e => ?_⟩, by simp [(one_pos.trans_le h).ne'], fun _ => by positivity⟩
  refine le_trans ?_ ((convexOn_rpow h).2 (abs_nonneg x) (abs_nonneg y) p q e)
  dsimp; gcongr; simpa [abs_of_nonneg p, abs_of_nonneg q] using abs_add_le (a * x) (b * y)

theorem sq : IsYoung (· ^ 2) := by simpa using rpow one_le_two

theorem exp : IsYoung fun x => Real.exp x - 1 - x :=
  ⟨(convexOn_exp.sub (concaveOn_const 1 convex_univ)).sub (concaveOn_id convex_univ), by simp, fun x => by linarith [x.add_one_le_exp]⟩

theorem of_convex (h : ConvexOn ℝ univ φ) : ∃ a, IsYoung fun x => φ x - φ 0 - a * x := by
  refine ⟨derivWithin φ (Ioi 0) 0, (h.sub (concaveOn_const _ convex_univ)).sub ((LinearMap.mul ℝ ℝ _).concaveOn convex_univ), by simp, fun x => ?_⟩
  obtain l | rfl | l := lt_trichotomy x 0
  · have := (h.slope_le_leftDeriv_of_mem_interior trivial (by simp) l).trans (h.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this; linarith
  · simp
  · have := h.rightDeriv_le_slope_of_mem_interior (by simp) trivial l
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this; linarith

variable (h : IsYoung φ)
include h

theorem mul (c : ℝ) : IsYoung fun x => φ (c * x) := ⟨h.convex.comp_linearMap (LinearMap.mul ℝ ℝ c), by simp [h.zero], fun _ => h.nonneg _⟩
theorem neg : IsYoung fun x => φ (-x) := by simpa using h.mul (-1)
theorem continuous : Continuous φ := continuousOn_univ.1 (h.convex.continuousOn isOpen_univ)

theorem exists_measure : ∃ m : Measure ℝ, SFinite m ∧ (∀ᵐ c ∂m, 0 ≤ c) ∧ ∀ x, ∫⁻ c, .ofReal (x - c) ∂m = .ofReal (φ (max x 0)) := by
  let g x := derivWithin φ (Ioi x) x
  have mono : Monotone g := fun x y => h.convex.monotoneOn_rightDeriv (by simp) (by simp)
  have der x : HasDerivWithinAt φ (g x) (Ioi x) x := h.convex.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have pos {x} (l : 0 ≤ x) : 0 ≤ g x := le_trans (ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (der 0))
    (eventually_nhdsWithin_of_forall fun x l => by simpa [slope_def_field, h.zero] using div_nonneg (h.nonneg x) (le_of_lt l))) (mono l)
  have M : Monotone ((Ici 0).indicator g) := fun x y l => by
    simp only [indicator_apply, mem_Ici]; split_ifs with a b b; exacts [mono l, (b (a.trans l)).elim, pos b, le_rfl]
  have low {x} (l : x < 0) : M.stieltjesFunction x = 0 :=
    le_antisymm ((M.rightLim_le (by linarith : x < x / 2)).trans (indicator_of_notMem (by simp; linarith) _).le)
      ((indicator_of_notMem (by simpa) _).ge.trans (M.le_rightLim le_rfl))
  let m := M.stieltjesFunction.measure
  have e x : m (Iic x) = .ofReal (M.stieltjesFunction x) := by
    simpa using M.stieltjesFunction.measure_Iic (l := 0) (tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun _ l => (low l).symm)) x
  refine ⟨m, inferInstance, ?_, fun x => ?_⟩
  · refine measure_null_of_locally_null _ fun x (l : ¬0 ≤ x) => ⟨Iic (x / 2), nhdsWithin_le_nhds (Iic_mem_nhds (by linarith)), ?_⟩
    rw [e, low (by linarith), ofReal_zero]
  have S : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ x} := (measurableSet_le measurable_fst measurable_snd).inter (measurable_snd measurableSet_Iic)
  calc _ = m.prod volume {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ x} := by rw [Measure.prod_apply S]; simp [Icc_def]
    _ = ∫⁻ u, (Icc 0 x).indicator (fun u => .ofReal (g u)) u := by
      rw [Measure.prod_apply_symm S]
      refine lintegral_congr_ae ((M.countable_not_continuousAt.ae_notMem _).mono fun u c => ?_)
      have : M.stieltjesFunction u = _ := M.continuousWithinAt_Ioi_iff_rightLim_eq.1 (not_not.1 c).continuousWithinAt
      by_cases l : u ≤ x <;> by_cases p : 0 ≤ u <;> simp [l, p, Iic_def, e, this]
    _ = ∫⁻ u in Ioc 0 (max x 0), .ofReal (g u) := by
      rw [lintegral_indicator measurableSet_Icc, ← restrict_Ioc_eq_restrict_Icc]; congr 2; grind
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal mono.intervalIntegrable.1 (ae_restrict_of_forall_mem measurableSet_Ioc fun _ l => pos l.1.le),
        ← intervalIntegral.integral_of_le (by simp), intervalIntegral.integral_eq_sub_of_hasDeriv_right h.continuous.continuousOn
          (fun x _ => der x) mono.intervalIntegrable, h.zero, sub_zero]

def upper : Measure ℝ := h.exists_measure.choose

instance : SFinite h.upper := h.exists_measure.choose_spec.1
theorem ae_nonneg : ∀ᵐ c ∂h.upper, 0 ≤ c := h.exists_measure.choose_spec.2.1

theorem ofReal_eq (x : ℝ) : .ofReal (φ x) = ∫⁻ c, .ofReal (x - c) ∂h.upper + ∫⁻ c, .ofReal (-x - c) ∂h.neg.upper := by
  rw [upper, upper, h.exists_measure.choose_spec.2.2, h.neg.exists_measure.choose_spec.2.2]
  obtain l | l := le_total x 0 <;> simp [l, h.zero]

theorem lintegral_eq {μ : Measure Ω} [SFinite μ] {X : Ω → ℝ} (m : Measurable X) : ∫⁻ ω, .ofReal (φ (X ω)) ∂μ =
    ∫⁻ c, ∫⁻ ω, .ofReal (X ω - c) ∂μ ∂h.upper + ∫⁻ c, ∫⁻ ω, .ofReal (-X ω - c) ∂μ ∂h.neg.upper := by
  simp only [h.ofReal_eq]
  rw [lintegral_add_left (Measurable.lintegral_prod_right (by fun_prop))]
  congr 1 <;> exact lintegral_lintegral_swap (by fun_prop)

theorem lintegral_le {μ : Measure Ω} {ν : Measure Ω'} [SFinite μ] [SFinite ν] {X : Ω → ℝ} {Y : Ω' → ℝ} (m : Measurable X) (m' : Measurable Y)
    (up : ∀ c ≥ 0, ∫⁻ ω, .ofReal (X ω - c) ∂μ ≤ ∫⁻ ω, .ofReal (Y ω - c) ∂ν)
    (down : ∀ c ≥ 0, ∫⁻ ω, .ofReal (-X ω - c) ∂μ ≤ ∫⁻ ω, .ofReal (-Y ω - c) ∂ν) :
    ∫⁻ ω, .ofReal (φ (X ω)) ∂μ ≤ ∫⁻ ω, .ofReal (φ (Y ω)) ∂ν := by
  rw [h.lintegral_eq m, h.lintegral_eq m']
  exact add_le_add (lintegral_mono_ae (h.ae_nonneg.mono up)) (lintegral_mono_ae (h.neg.ae_nonneg.mono down))

end GaussianFoundations.Flag.IsYoung
