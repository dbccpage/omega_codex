import Mathlib

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory

variable {X Y Z B : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [CommRing B] [Algebra ℝ B]

theorem continuousAt_of_closed {r : Y → X → Prop} (c : IsClosed {z : Y × X | r z.1 z.2}) {p : Y → X} (m : ∀ y, r y (p y)) {f : Y → X → Z} {y : Y}
    (k : ∀ x, r y x → ContinuousAt (uncurry f) (y, x) ∧ f y x = f y (p y)) : ContinuousAt (fun y => f y (p y)) y := by
  refine continuousAt_iff_ultrafilter.2 fun u l => ?_
  have t : Tendsto (fun y => (y, p y)) u (𝓝 (y, (u.map p).lim)) := (tendsto_id'.2 l).prodMk_nhds (u.map p).le_nhds_lim
  obtain ⟨a, e⟩ := k _ (c.mem_of_tendsto t (.of_forall m))
  exact e ▸ a.tendsto.comp t

theorem exists_near (f : B →ₐ[ℝ] C(X, ℝ)) {F : X → ℝ} (c : Continuous F) (h : ∀ x y, (∀ b, f b x = f b y) → F x = F y) {ε : ℝ} (p : 0 < ε) :
    ∃ b, ∀ x, |f b x - F x| < ε := by
  obtain ⟨s, k⟩ : ∃ s : Setoid X, ∀ x y, s x y ↔ ∀ b, f b x = f b y := ⟨.ker fun x b => f b x, fun _ _ => funext_iff⟩
  let π : C(X, Quotient s) := ⟨Quotient.mk s, by exact continuous_quot_mk⟩
  obtain ⟨⟨g, b, e⟩, l⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (f.range.comap (ContinuousMap.compRightAlgHom ℝ ℝ π)) (by
      rintro ⟨x⟩ ⟨y⟩ n
      obtain ⟨b, n⟩ := not_forall.1 (mt (k x y).2 (mt (Quotient.sound (s := s)) n))
      exact ⟨_, ⟨⟨_, (f b).continuous.quotient_lift (s := s) fun _ _ e => (k _ _).1 e b⟩, ⟨b, rfl⟩, rfl⟩, n⟩)
    _ (c.quotient_lift (s := s) fun x y e => h x y ((k _ _).1 e)) ε p
  exact ⟨b, fun x => (congr($e x) : f b x = _) ▸ l ⟦x⟧⟩

theorem exists_same_values [MeasurableSpace X] [MeasurableSpace Y] (f : B →ₐ[ℝ] C(X, ℝ)) (g : B →ₐ[ℝ] Y → ℝ) (c : ∀ b, Continuous (g b))
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (i : ∀ b, Integrable (g b) ν) (e : ∀ b, ∫ x, f b x ∂μ = ∫ y, g b y ∂ν)
    {y : Y} (m : y ∈ ν.support) : ∃ x, ∀ b, f b x = g b y := by
  by_contra! n
  obtain ⟨T, t⟩ := isCompact_univ.elim_finite_subcover (fun b => {x | f b x ≠ g b y}) (fun b => isOpen_ne_fun (by fun_prop) (by fun_prop))
    fun x _ => mem_iUnion.2 (n x)
  obtain ⟨b, z, p⟩ : ∃ b, g b y = 0 ∧ ∀ x, 0 < f b x := by
    refine ⟨∑ b ∈ T, (b - g b y • 1) ^ 2, by simp, fun x => ?_⟩
    obtain ⟨b, m, n⟩ := mem_iUnion₂.1 (t (mem_univ x))
    simpa using Finset.sum_pos' (f := fun b => (f b x - g b y) ^ 2) (fun _ _ => sq_nonneg _) ⟨b, m, sq_pos_iff.2 (sub_ne_zero.2 n)⟩
  obtain ⟨b, z, p⟩ : ∃ b, 1 < g b y ∧ ∀ x, |f b x| ≤ 1 := by
    obtain ⟨δ, d, l⟩ := isCompact_univ.exists_forall_le' (f b).continuous.continuousOn fun x _ => p x
    refine ⟨1 + (‖f b‖ + 1)⁻¹ • (δ • 1 - b), by simp [z]; positivity, fun x => ?_⟩
    have u := (le_abs_self _).trans ((f b).norm_coe_le_norm x)
    have l := l x trivial
    simp only [map_add, map_one, map_smul, map_sub, ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      smul_eq_mul, abs_le]
    constructor <;> field_simp <;> linarith
  obtain ⟨r, l, u⟩ := exists_between z
  have pos : 0 < ν.real {y | r < g b y} :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).1 m _ ((c b).continuousAt (Ioi_mem_nhds u))).ne' (measure_ne_top _ _)
  obtain ⟨k, big⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ l two_ne_zero)).atTop_mul_const pos).eventually_gt_atTop 1).exists
  refine big.not_ge (le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => by simp; positivity) (i ((b ^ 2) ^ k)) ((r ^ 2) ^ k)).trans ?_))
  · refine mul_le_mul_of_nonneg_left (measureReal_mono fun y (m : r < _) => ?_) (by positivity)
    simp only [map_pow, Pi.pow_apply, mem_ofPred_eq]; gcongr
  · rw [← e]
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (μ := μ) (f := f ((b ^ 2) ^ k)) (C := 1) (.of_forall fun x => ?_)).trans (by simp))
    simp only [map_pow, ContinuousMap.pow_apply, norm_pow, ← pow_mul]
    exact pow_le_one₀ (norm_nonneg _) (p x)

theorem dist_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ} (i : Integrable f μ) (j : Integrable g μ) {ε : ℝ}
    (h : ∀ x, |f x - g x| ≤ ε) : dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε := by
  simpa [dist_eq_norm, integral_sub i j] using norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - g x) (.of_forall h)

end QuaternionForms.Position
