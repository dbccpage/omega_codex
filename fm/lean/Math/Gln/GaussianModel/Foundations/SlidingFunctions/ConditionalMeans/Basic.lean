import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.TestFunctions

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open Filter Topology MeasureTheory Set Means
open Integers (PrimePlace placesOver window)
variable {Z : Flow} {B : ℝ} {g φ φ' : Z → ℝ}

theorem Means.ae_nonneg {U : Set Z} (o : IsOpen U) (m : Measurable φ) (b : IsLocallyBounded φ)
    (h : ∀ g : Z → ℝ, Continuous g → HasCompactSupport g → 0 ≤ g → EqOn g 0 Uᶜ → 0 ≤ ∫ ζ, φ ζ * g ζ) : ∀ᵐ ζ, ζ ∈ U → 0 ≤ φ ζ := by
  by_contra n
  obtain ⟨K, s, k, p⟩ := (o.measurableSet.inter (measurableSet_lt m (measurable_const (a := 0)))).exists_lt_isCompact (μ := volume) (r := 0)
    (pos_iff_ne_zero.2 (by simpa [ae_iff, inter_def] using n))
  obtain ⟨g, one, zero, c, l⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ k k.isClosed.isGδ o.isClosed_compl
    (disjoint_compl_right_iff_subset.2 fun _ m => (s m).1)
  obtain ⟨B, w⟩ := exists_within g.continuous c
  have t : Tendsto (fun n : ℕ => ∫ ζ, φ ζ * (g ζ ^ n * g ζ)) atTop (𝓝 (∫ ζ, K.indicator φ ζ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => by fun_prop) (w.mul m b).integrable.norm (fun n => .of_forall fun ζ => ?_)
      (.of_forall fun ζ => ?_)
    · rw [mul_left_comm, norm_mul, norm_pow, Real.norm_of_nonneg (l ζ).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (l ζ).1 (l ζ).2)
    by_cases e : g ζ = 1
    · simp [one, e]
    · simpa [one, e] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (l ζ).1 ((l ζ).2.lt_of_ne e)).mul_const (g ζ)).const_mul (φ ζ)
  have := ge_of_tendsto' t fun n => h _ (by fun_prop) c.mul_left (fun ζ => mul_nonneg (pow_nonneg (l ζ).1 _) (l ζ).1) fun ζ m => by simp [zero m]
  have pos : 0 < ∫ ζ in K, -φ ζ := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem k.measurableSet fun ζ m => neg_nonneg.2 (s m).2.le)
      ((w.mul m b).neg.integrable.integrableOn.congr_fun (fun ζ m => by simp [show g ζ = 1 from one.le m]) k.measurableSet)).2 ?_
    exact p.trans_le (measure_mono fun ζ m => ⟨(neg_pos.2 (s m).2).ne', m⟩)
  rw [integral_indicator k.measurableSet] at this
  rw [integral_neg] at pos
  linarith

namespace Tower
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) {ξ : ℕ → ℝ} {ψ ψ' : ℕ → Z → ℝ}

theorem hasMean_const (r : Tendsto ξ atTop atTop) (a : ℝ) : T.HasMean ξ (fun _ _ => a) fun _ => a :=
  ⟨r, fun _ => measurable_const, fun _ => ⟨|a|, by simp⟩, measurable_const, locallyBounded continuous_const, fun g c k => by
    obtain ⟨B, w⟩ := exists_within c k
    simpa [integral_const_mul] using ((w.tendsto_of_continuous T c).comp r).const_mul a⟩

namespace HasMean
variable {T} (h : T.HasMean ξ ψ φ) (h' : T.HasMean ξ ψ' φ')
include h

theorem near (B) : ∃ C, ∀ᶠ i in atTop, ∀ᵐ ω ∂near D B (Z.pos (Z.real (ξ i))), |ψ i (T.θ ω)| ≤ C := by simpa only [ae_near, Z.pos_real] using h.uniform B

theorem integrable (w : Within B g) : ∀ᶠ i in atTop, Integrable (fun ω => ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹)) (weights D) :=
  (h.near B).choose_spec.mono fun i => w.integrable_mul T (h.measurable i)

theorem tendsto_of_ae (w : Within B g) (c : ∀ᵐ ζ, ContinuousAt g ζ) :
    Tendsto (fun i => ∫ ω, ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂weights D) atTop (𝓝 (∫ ζ, φ ζ * g ζ)) :=
  w.tendsto_mul T h.measurable (h.near _).choose_spec h.measurable_mean h.bounded (fun f c w => h.tendsto f c w.compact)
    fun _ c' w => (w.tendsto T (c.mono fun _ c => (c.sub c'.continuousAt).abs)).comp h.recedes

theorem comp {k : ℕ → ℕ} (t : Tendsto k atTop atTop) : T.HasMean (fun i => ξ (k i)) (fun i => ψ (k i)) φ :=
  ⟨h.1.comp t, fun _ => h.2 _, fun B => (h.3 B).imp fun _ => t.eventually, h.4, h.5, fun g c s => (h.6 g c s).comp t⟩

theorem mul (m : Measurable g) (b : IsLocallyBounded g) (c : ∀ᵐ ζ, ContinuousAt g ζ) :
    T.HasMean ξ (fun i θ => ψ i θ * g (θ * (Z.real (ξ i))⁻¹)) fun ζ => φ ζ * g ζ := by
  refine ⟨h.1, fun i => (h.2 i).mul (m.comp (measurable_mul_const _)), fun B => ?_, h.4.mul m, locallyBounded_op (· * ·) h.5 b, fun f c' k => ?_⟩
  · obtain ⟨C, u⟩ := h.3 B
    obtain ⟨K, k⟩ := b B
    refine ⟨C * K, u.mono fun i u => u.mono fun ω u l => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (u l) (k _ (by rwa [pos_div, Z.pos_real])) (abs_nonneg _) ((abs_nonneg _).trans (u l))
  · obtain ⟨B, w⟩ := exists_within c' k
    simpa only [mul_assoc] using h.tendsto_of_ae (w.mul m b) (c.mono fun _ c => c.mul c'.continuousAt)

theorem mul_continuous (c : Continuous g) : T.HasMean ξ (fun i θ => ψ i θ * g (θ * (Z.real (ξ i))⁻¹)) fun ζ => φ ζ * g ζ :=
  h.mul c.measurable (locallyBounded c) (.of_forall fun _ => c.continuousAt)

theorem tendsto_mul {a : ℕ → ℝ} {b} (t : Tendsto a atTop (𝓝 b)) : T.HasMean ξ (fun i θ => a i * ψ i θ) fun ζ => b * φ ζ := by
  refine ⟨h.1, fun i => (h.2 i).const_mul _, fun B => ?_, h.4.const_mul _, locallyBounded_op (fun x _ => b * x) h.5 h.5, fun f c k => ?_⟩
  · obtain ⟨C, u⟩ := h.3 B
    refine ⟨(|b| + 1) * C, (t.abs.eventually_le_const (lt_add_one _)).mp (u.mono fun i u k => u.mono fun ω u l => ?_)⟩
    grw [abs_mul, k, u l]
  · simpa only [mul_assoc, integral_const_mul] using t.mul (h.6 f c k)

theorem const_mul (a : ℝ) : T.HasMean ξ (fun i θ => a * ψ i θ) fun ζ => a * φ ζ := h.tendsto_mul tendsto_const_nhds

theorem neg : T.HasMean ξ (fun i θ => -ψ i θ) fun ζ => -φ ζ := by simpa using h.const_mul (-1)

theorem translate (a : ℝ) : T.HasMean (fun i => ξ i + a) ψ fun ζ => φ (ζ * Z.real a) := by
  refine ⟨h.1.atTop_add tendsto_const_nhds, h.2, fun B => (h.3 (B + |a|)).imp fun C u => u.mono fun i u => u.mono fun ω u l => u (by grind),
    h.4.comp (measurable_mul_const _), fun B => (h.5 (B + |a|)).imp fun C u ζ l => u _ (by rw [Z.pos_mul, Z.pos_real]; grind), fun g c k => ?_⟩
  convert h.6 (fun ζ => g (ζ * (Z.real a)⁻¹)) (by fun_prop) (k.comp_homeomorph (.mulRight _)) using 2
  · simp only [add_comm _ a, Z.real_add, mul_inv_rev, mul_assoc]
  · simpa using integral_mul_right_eq_self (μ := volume) (fun ζ => φ ζ * g (ζ * (Z.real a)⁻¹)) (Z.real a)

theorem congr_mean (m : Measurable φ') (b : IsLocallyBounded φ') (e : φ =ᵐ[volume] φ') : T.HasMean ξ ψ φ' :=
  ⟨h.1, h.2, h.3, m, b, fun g c k => (integral_congr_ae (e.mono fun ζ e => congrArg (· * g ζ) e) : ∫ ζ, φ ζ * g ζ = ∫ ζ, φ' ζ * g ζ) ▸ h.6 g c k⟩

theorem of_near (m : ∀ i, Measurable (ψ' i))
    (e : ∀ B, ∀ ε > 0, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → |ψ' i (T.θ ω) - ψ i (T.θ ω)| ≤ ε) : T.HasMean ξ ψ' φ := by
  refine ⟨h.1, m, fun B => ?_, h.4, h.5, fun g c k => ?_⟩
  · obtain ⟨C, u⟩ := h.3 B
    exact ⟨C + 1, (e B 1 one_pos).mp (u.mono fun i u e => e.mp (u.mono fun ω u e l => by linarith [u l, e l, abs_sub_abs_le_abs_sub (ψ' i (T.θ ω)) (ψ i (T.θ ω))]))⟩
  obtain ⟨B, w⟩ := exists_within c k
  refine tendsto_of_abs ((∫ ζ, |g ζ|) + 2) fun ε p => ?_
  filter_upwards [e B ε p, h.integrable w, Metric.tendsto_nhds.1 (h.6 g c k) ε p,
    h.1.eventually ((w.abs.tendsto_of_continuous T c.abs).eventually_le_const (lt_add_one _))] with i e int h₁ h₂
  rw [← Z.pos_real (ξ i), ← ae_near] at e
  have h₃ := w.abs_integral_le T (ψ := ψ' i - ψ i) e
  have h₄ := integral_add (w.integrable_mul T (ψ := ψ' i - ψ i) ((m i).sub (h.2 i)) e) int
  simp only [Pi.sub_apply, ← add_mul, sub_add_cancel] at h₃ h₄
  grw [h₂] at h₃
  rw [abs_le] at h₃ ⊢
  constructor <;> linarith [abs_lt.1 h₁]

theorem congr (m : ∀ i, Measurable (ψ' i))
    (e : ∀ B, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → ψ' i (T.θ ω) = ψ i (T.θ ω)) : T.HasMean ξ ψ' φ :=
  h.of_near m fun B ε p => (e B).mono fun i e => e.mono fun ω e l => by simp [e l, p.le]

theorem integrable_window (a l : ℝ) : ∀ᶠ i in atTop, Integrable (fun ω => ψ i (T.θ ω)) (window D l (ξ i + a)) := by
  obtain ⟨C, u⟩ := h.3 (|a| + |l|)
  refine u.mono fun i u => .of_bound ((h.2 i).comp T.measurable_θ).aestronglyMeasurable C ?_
  rw [window_eq]
  exact (ae_restrict_iff' (measurable_log measurableSet_Ico)).2 (u.mono fun ω u m => u (by have := m.1; have := m.2; grind))

theorem tendsto_window (a l : ℝ) :
    Tendsto (fun i => ∫ ω, ψ i (T.θ ω) ∂window D l (ξ i + a)) atTop (𝓝 (∫ ζ in Z.pos ⁻¹' Ico a (a + l), φ ζ)) := by
  convert h.tendsto_of_ae (within_abs_add_slab a (a + l)) (ae_continuousAt_slab _ _) using 2 with i
  · rw [window_eq, ← integral_indicator (by exact measurable_log measurableSet_Ico)]
    congr with ω
    simp only [positionIntervalIndicator, indicator, mem_preimage, pos_div, Z.pos_real, mem_Ico, mem_ofPred_eq, Pi.one_apply]
    grind
  · rw [← integral_indicator (Z.measurable_pos measurableSet_Ico)]
    simp [positionIntervalIndicator, indicator]

include h'

theorem add : T.HasMean ξ (fun i θ => ψ i θ + ψ' i θ) fun ζ => φ ζ + φ' ζ := by
  refine ⟨h.1, fun i => (h.2 i).add (h'.2 i), fun B => ?_, h.4.add h'.4, locallyBounded_op (· + ·) h.5 h'.5, fun g c k => ?_⟩
  · obtain ⟨C, u⟩ := h.3 B
    obtain ⟨C', u'⟩ := h'.3 B
    exact ⟨C + C', u'.mp (u.mono fun i u u' => u'.mp (u.mono fun ω u u' l => by grw [abs_add_le, u l, u' l]))⟩
  obtain ⟨B, w⟩ := exists_within c k
  simp only [add_mul, integral_add (w.mul h.4 h.5).integrable (w.mul h'.4 h'.5).integrable]
  exact ((h.6 g c k).add (h'.6 g c k)).congr' ((h'.integrable w).mp ((h.integrable w).mono fun i a b => (integral_add a b).symm))

theorem sub : T.HasMean ξ (fun i θ => ψ i θ - ψ' i θ) fun ζ => φ ζ - φ' ζ := h.add h'.neg

theorem le_on {U : Set Z} (o : IsOpen U)
    (l : ∀ B, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → T.θ ω * (Z.real (ξ i))⁻¹ ∈ U → ψ i (T.θ ω) ≤ ψ' i (T.θ ω)) :
    ∀ᵐ ζ, ζ ∈ U → φ ζ ≤ φ' ζ := by
  have d := h'.sub h
  refine (ae_nonneg o d.4 d.5 fun g c k p z => ?_).mono (by simp)
  obtain ⟨B, w⟩ := exists_within c k
  refine ge_of_tendsto (d.6 g c k) ((l B).mono fun i l => integral_nonneg_of_ae (l.mono fun ω l => ?_))
  by_cases e : g (T.θ ω * (Z.real (ξ i))⁻¹) = 0
  · simp [e]
  exact mul_nonneg (sub_nonneg.2 (l (by simpa only [pos_div, Z.pos_real, not_lt] using mt w.zero e) (by_contra fun n => e (z n)))) (p _)

theorem le (l : ∀ B, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → ψ i (T.θ ω) ≤ ψ' i (T.θ ω)) : φ ≤ᵐ[volume] φ' :=
  (h.le_on h' isOpen_univ (by simpa using l)).mono fun _ h => h trivial

theorem unique (e : ψ = ψ' := by rfl) : φ =ᵐ[volume] φ' := (h.le h' (by simp [e])).antisymm (h'.le h (by simp [e]))

omit h' in
theorem sq_le (h' : T.HasMean ξ (fun i θ => ψ i θ ^ 2) φ') : ∀ᵐ ζ, φ ζ ^ 2 ≤ φ' ζ := by
  have (q : ℚ) := (h.const_mul (2 * q)).le (h'.add (T.hasMean_const h.1 (q ^ 2))) fun _ => .of_forall fun i => .of_forall fun ω _ => by
    linarith [sq_nonneg (ψ i (T.θ ω) - q)]
  filter_upwards [ae_all_iff.2 this] with ζ k
  linarith [Rat.denseRange_cast.induction_on (p := fun q : ℝ => 2 * q * φ ζ ≤ φ' ζ + q ^ 2) (φ ζ) (isClosed_le (by fun_prop) (by fun_prop)) k]

end HasMean

theorem hasMean_sum {J : Type*} (s : Finset J) {ψ : J → ℕ → Z → ℝ} {φ : J → Z → ℝ} (r : Tendsto ξ atTop atTop) (h : ∀ j ∈ s, T.HasMean ξ (ψ j) (φ j)) :
    T.HasMean ξ (fun i θ => ∑ j ∈ s, ψ j i θ) fun ζ => ∑ j ∈ s, φ j ζ := by
  induction s using Finset.cons_induction with
  | empty => exact T.hasMean_const r 0
  | cons j s n ih => simpa only [Finset.sum_cons] using (h j (by simp)).add (ih fun j m => h j (by simp [m]))

end GaussianFoundations.SlidingFunctions.Tower
