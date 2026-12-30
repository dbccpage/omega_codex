import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size

noncomputable section
namespace ShtukaTheory.Index
open Filter Topology MeasureTheory
open scoped ENNReal

variable {I : Index} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ ν : I → Measure α}
  {P Q : (I → α) → Prop} {p : I → α → Prop} {f : I → α → ℝ}

theorem eventually_nearly : (∀ᶠ ω in I.nearly μ, P ω) ↔ ∃ A : I → Set α, Tendsto (fun i => μ i (A i)) I.𝒰 (𝓝 0) ∧
    ∀ ω : I → α, (∀ᶠ i in I.𝒰, ω i ∉ A i) → P ω := Iff.rfl

theorem exists_measurable_of_nearly (h : ∀ᶠ ω in I.nearly μ, P ω) : ∃ A : I → Set α, (∀ i, MeasurableSet (A i)) ∧
    Tendsto (fun i => μ i (A i)) I.𝒰 (𝓝 0) ∧ ∀ ω : I → α, (∀ᶠ i in I.𝒰, ω i ∉ A i) → P ω :=
  let ⟨A, t, k⟩ := h
  ⟨fun i => toMeasurable (μ i) (A i), fun _ => measurableSet_toMeasurable .., by simpa using t,
    fun ω e => k ω (e.mono fun _ a b => a (subset_toMeasurable _ _ b))⟩

theorem nearly_eventually_iff : (∀ᶠ ω in I.nearly μ, ∀ᶠ i in I.𝒰, p i (ω i)) ↔
    Tendsto (fun i => μ i {x | ¬ p i x}) I.𝒰 (𝓝 0) := by
  refine ⟨fun ⟨A, t, k⟩ => ?_, fun t => ⟨_, t, fun ω e => e.mono fun _ => not_not.1⟩⟩
  cases isEmpty_or_nonempty α
  · simp [Measure.eq_zero_of_isEmpty (μ _)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t (.of_forall fun _ => bot_le) <|
    (I.uniform_on (α := fun _ => α) (A := fun i x => x ∉ A i) (P := p) k).mono fun i e =>
      measure_mono fun x n => by_contra fun a => n (e x a)

theorem nearly_of_ae (h : ∀ᶠ i in I.𝒰, ∀ᵐ x ∂μ i, p i x) : ∀ᶠ ω in I.nearly μ, ∀ᶠ i in I.𝒰, p i (ω i) :=
  nearly_eventually_iff.2 (tendsto_const_nhds.congr' (h.mono fun _ e => (ae_iff.1 e).symm))

theorem tendsto_ennreal_zero {g : I → ℝ≥0∞} : Tendsto g I.𝒰 (𝓝 0) ↔ ∀ ε > 0, ∀ᶠ i in I.𝒰, g i ≤ .ofReal ε := by
  rw [ENNReal.tendsto_nhds_zero]
  refine ⟨fun h ε hε => h _ (by simpa), fun h ε hε => ?_⟩
  obtain ⟨r, -, a, b⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  exact (h r (by simpa using a)).mono fun _ e => e.trans b.le

theorem nearly_eventually_iff_le : (∀ᶠ ω in I.nearly μ, ∀ᶠ i in I.𝒰, p i (ω i)) ↔
    ∀ ε > 0, ∀ᶠ i in I.𝒰, μ i {x | ¬ p i x} ≤ .ofReal ε := nearly_eventually_iff.trans tendsto_ennreal_zero

theorem nearly_eventually_iff_real [∀ i, IsFiniteMeasure (μ i)] : (∀ᶠ ω in I.nearly μ, ∀ᶠ i in I.𝒰, p i (ω i)) ↔
    Tendsto (fun i => (μ i).real {x | ¬ p i x}) I.𝒰 (𝓝 0) :=
  nearly_eventually_iff.trans (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top).symm

instance : CountableInterFilter (I.nearly μ) := by
  refine ⟨fun S c h => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨s, rfl⟩ := c.exists_eq_range ne
  choose A t k using fun n => h (s n) ⟨n, rfl⟩
  obtain ⟨n, tn, e⟩ := I.diagonal (P := fun n i => ∑ j ∈ .range n, μ i (A j i) ≤ (n : ℝ≥0∞)⁻¹) fun n =>
    (tendsto_finsetSum (.range n) fun j _ => t j).eventually_le_const (by simp)
  refine ⟨fun i => ⋃ j ∈ Finset.range (n i), A j i, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ENNReal.tendsto_inv_nat_nhds_zero.comp tn)
      (.of_forall fun _ => bot_le) (e.mono fun i e => (measure_biUnion_finset_le _ _).trans (e _ le_rfl))
  · rintro ω e _ ⟨j, rfl⟩
    refine k j ω ?_
    filter_upwards [e, tn.eventually_gt_atTop j] with i a b c using a (Set.mem_biUnion (Finset.mem_range.2 b) c)

theorem nearly_forall {κ : Sort*} [Countable κ] {P : κ → (I → α) → Prop} (h : ∀ k, ∀ᶠ ω in I.nearly μ, P k ω) :
    ∀ᶠ ω in I.nearly μ, ∀ k, P k ω := eventually_countable_forall.2 h

theorem nearly_forall_gt {a : ℝ} {P : ℝ → (I → α) → Prop} (mono : ∀ ε ε' ω, a < ε → ε ≤ ε' → P ε ω → P ε' ω)
    (h : ∀ ε > a, ∀ᶠ ω in I.nearly μ, P ε ω) : ∀ᶠ ω in I.nearly μ, ∀ ε > a, P ε ω :=
  (nearly_forall fun q : {q : ℚ // a < q} => h q.1 q.2).mono fun ω k ε hε =>
    let ⟨q, x, y⟩ := exists_rat_btwn hε
    mono q ε ω x y.le (k ⟨q, x⟩)

theorem nearly_mono {C : ℝ≥0∞} (hC : C ≠ ∞) (h : ∀ᶠ i in I.𝒰, ∀ A, ν i A ≤ C * μ i A) : I.nearly ν ≤ I.nearly μ :=
  fun _ ⟨A, t, k⟩ => ⟨A, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul t (.inr hC)) (.of_forall fun _ => bot_le) (h.mono fun i e => e (A i)), k⟩

theorem nearly_mono_smul {C : ℝ≥0∞} (hC : C ≠ ∞) (h : ∀ᶠ i in I.𝒰, ν i ≤ C • μ i) : I.nearly ν ≤ I.nearly μ :=
  nearly_mono hC (h.mono fun _ e A => e A)

theorem nearly_mono_le (h : ∀ᶠ i in I.𝒰, ν i ≤ μ i) : I.nearly ν ≤ I.nearly μ :=
  nearly_mono_smul ENNReal.one_ne_top (by simpa)

theorem nearly_congr (h : ∀ᶠ i in I.𝒰, ν i = μ i) : I.nearly ν = I.nearly μ :=
  (nearly_mono_le (h.mono fun _ e => e.le)).antisymm (nearly_mono_le (h.mono fun _ e => e.ge))

theorem nearly_restrict_le (A : I → Set α) : I.nearly (fun i => (μ i).restrict (A i)) ≤ I.nearly μ :=
  nearly_mono_le (.of_forall fun _ => Measure.restrict_le_self)

theorem nearly_restrict_iff {A : I → Set α} (hA : ∀ i, MeasurableSet (A i)) :
    (∀ᶠ ω in I.nearly fun i => (μ i).restrict (A i), P ω) ↔ ∀ᶠ ω in I.nearly μ, (∀ᶠ i in I.𝒰, ω i ∈ A i) → P ω := by
  refine ⟨fun ⟨B, t, k⟩ => ⟨fun i => B i ∩ A i, by simpa only [Measure.restrict_apply' (hA _)] using t,
    fun ω e a => k ω (by filter_upwards [e, a] with i x y z using x ⟨z, y⟩)⟩, fun h => ?_⟩
  exact (nearly_of_ae (p := fun i x => x ∈ A i) (.of_forall fun i => ae_restrict_mem (hA i))).mp
    (h.filter_mono (nearly_restrict_le A))

theorem tendsto_nearly {ν : I → Measure β} {g : I → α → β} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᶠ i in I.𝒰, ∀ A, MeasurableSet A → μ i (g i ⁻¹' A) ≤ C * ν i A) :
    Tendsto (fun ω i => g i (ω i)) (I.nearly μ) (I.nearly ν) := fun _ hS =>
  let ⟨A, m, t, k⟩ := exists_measurable_of_nearly hS
  ⟨fun i => g i ⁻¹' A i, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul t (.inr hC)) (.of_forall fun _ => bot_le) (h.mono fun i e => e (A i) (m i)),
    fun _ e => k _ e⟩

theorem tendsto_nearly_of_preserving {ν : I → Measure β} {g : I → α → β} (h : ∀ᶠ i in I.𝒰, MeasurePreserving (g i) (μ i) (ν i)) :
    Tendsto (fun ω i => g i (ω i)) (I.nearly μ) (I.nearly ν) :=
  tendsto_nearly ENNReal.one_ne_top (h.mono fun _ e _ m => by rw [one_mul, e.measure_preimage m.nullMeasurableSet])

theorem nearly_mixture {κ : Type*} [Nonempty κ] {ν : I → κ → Measure α} {s : I → Finset κ} {w : I → κ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (sum : ∀ᶠ i in I.𝒰, ∑ k ∈ s i, w i k ≤ C) (le : ∀ᶠ i in I.𝒰, ∀ A, μ i A ≤ ∑ k ∈ s i, w i k * ν i k A)
    (h : ∀ k : I → κ, (∀ᶠ i in I.𝒰, k i ∈ s i) → ∀ᶠ ω in I.nearly fun i => ν i (k i), ∀ᶠ i in I.𝒰, p i (ω i)) :
    ∀ᶠ ω in I.nearly μ, ∀ᶠ i in I.𝒰, p i (ω i) := by
  refine nearly_eventually_iff.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  filter_upwards [sum, le, I.uniform_on (α := fun _ => κ) (A := fun i k => k ∈ s i)
    (P := fun i k => ν i k {x | ¬ p i x} ≤ ε / C) fun k hk =>
      (nearly_eventually_iff.1 (h k hk)).eventually_le_const (ENNReal.div_pos hε.ne' hC)] with i a b c
  calc _ ≤ _ := b _
    _ ≤ ∑ k ∈ s i, w i k * (ε / C) := by gcongr with k hk; exact c k hk
    _ ≤ C * (ε / C) := by rw [← Finset.sum_mul]; gcongr
    _ ≤ ε := ENNReal.mul_div_le

theorem nearly_forall_le {a : ℝ} (h : ∀ b > a, ∀ᶠ ω in I.nearly μ, ∀ᶠ i in I.𝒰, f i (ω i) ≤ b) :
    ∀ᶠ ω in I.nearly μ, ∀ b > a, ∀ᶠ i in I.𝒰, f i (ω i) ≤ b :=
  nearly_forall_gt (fun _ _ _ _ le e => e.mono fun _ e => e.trans le) h

theorem nearly_tendsto_iff {a : ℝ} : (∀ᶠ ω in I.nearly μ, Tendsto (fun i => f i (ω i)) I.𝒰 (𝓝 a)) ↔
    ∀ ε > 0, Tendsto (fun i => μ i {x | ε < |f i x - a|}) I.𝒰 (𝓝 0) := by
  simp only [← not_le (b := (_ : ℝ)) (a := |_|), ← nearly_eventually_iff]
  refine ⟨fun h ε hε => h.mono fun ω t => t.eventually (Metric.closedBall_mem_nhds a hε), fun h => ?_⟩
  exact (nearly_forall_le (f := fun i x => |f i x - a|) h).mono fun ω e => Metric.nhds_basis_closedBall.tendsto_right_iff.2 e

theorem nearly_le_of_lintegral (m : ∀ i, AEMeasurable (f i) (μ i))
    (h : Tendsto (fun i => ∫⁻ x, .ofReal (f i x) ∂μ i) I.𝒰 (𝓝 0)) : ∀ᶠ ω in I.nearly μ, ∀ ε > 0, ∀ᶠ i in I.𝒰, f i (ω i) ≤ ε :=
  nearly_forall_le fun ε hε => (nearly_eventually_iff (p := fun i x => f i x ≤ ε)).2 <|
    have z : ENNReal.ofReal ε ≠ 0 := by simpa
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ENNReal.Tendsto.div_const h (.inr z))
      (fun _ => bot_le) fun i => (measure_mono fun _ e => ENNReal.ofReal_le_ofReal (le_of_not_ge e)).trans
        (meas_ge_le_lintegral_div (m i).ennreal_ofReal z ENNReal.ofReal_ne_top)

theorem nearly_tendsto_of_lintegral (m : ∀ i, AEMeasurable (f i) (μ i)) (pos : ∀ i x, 0 ≤ f i x)
    (h : Tendsto (fun i => ∫⁻ x, .ofReal (f i x) ∂μ i) I.𝒰 (𝓝 0)) :
    ∀ᶠ ω in I.nearly μ, Tendsto (fun i => f i (ω i)) I.𝒰 (𝓝 0) :=
  (nearly_le_of_lintegral m h).mono fun ω e => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε =>
    (e ε hε).mono fun i e => by simpa [abs_of_nonneg (pos i _)]

theorem nearly_tendsto_of_integral (m : ∀ i, Integrable (f i) (μ i)) (pos : ∀ i x, 0 ≤ f i x)
    (h : Tendsto (fun i => ∫ x, f i x ∂μ i) I.𝒰 (𝓝 0)) : ∀ᶠ ω in I.nearly μ, Tendsto (fun i => f i (ω i)) I.𝒰 (𝓝 0) :=
  nearly_tendsto_of_lintegral (fun i => (m i).aemeasurable) pos <| by
    simpa [ofReal_integral_eq_lintegral_ofReal (m _) (.of_forall (pos _))] using ENNReal.tendsto_ofReal h

theorem integral_le_of_nearly [∀ i, IsFiniteMeasure (μ i)] {a C : ℝ} (m : ∀ᶠ i in I.𝒰, Integrable (f i) (μ i))
    (bdd : ∀ᶠ i in I.𝒰, ∀ᵐ x ∂μ i, f i x ≤ C) (h : ∀ᶠ ω in I.nearly μ, ∀ᶠ i in I.𝒰, f i (ω i) ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in I.𝒰, ∫ x, f i x ∂μ i ≤ (μ i).real .univ * a + ε := by
  have t := ((nearly_eventually_iff_real (p := fun i x => f i x ≤ a)).1 h).mul_const (C - a)
  filter_upwards [m, bdd, t.eventually_le_const (u := ε) (by simpa)] with i m bdd t
  have hA := measurableSet_toMeasurable (μ i) {x | ¬ f i x ≤ a}
  have int := (integrable_const (μ := μ i) (C - a)).indicator hA
  refine (integral_mono_ae m ((integrable_const a).add int) (bdd.mono fun x e => ?_)).trans ?_
  · by_cases k : x ∈ toMeasurable (μ i) {x | ¬ f i x ≤ a}
    · rwa [Pi.add_apply, Set.indicator_of_mem k, add_sub_cancel]
    · rw [Pi.add_apply, Set.indicator_of_notMem k, add_zero]
      exact by_contra fun n => k (subset_toMeasurable _ _ n)
  · rw [integral_add' (integrable_const a) int, integral_indicator_const _ hA]
    simpa [Measure.real] using t

theorem tendsto_integral_of_nearly [∀ i, IsProbabilityMeasure (μ i)] {a C : ℝ} (m : ∀ᶠ i in I.𝒰, AEMeasurable (f i) (μ i))
    (bdd : ∀ᶠ i in I.𝒰, ∀ᵐ x ∂μ i, |f i x| ≤ C) (h : ∀ᶠ ω in I.nearly μ, Tendsto (fun i => f i (ω i)) I.𝒰 (𝓝 a)) :
    Tendsto (fun i => ∫ x, f i x ∂μ i) I.𝒰 (𝓝 a) := by
  have int : ∀ᶠ i in I.𝒰, Integrable (f i) (μ i) := by
    filter_upwards [m, bdd] with i m b using .of_bound m.aestronglyMeasurable C b
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  filter_upwards [integral_le_of_nearly (a := a + ε / 2) int (bdd.mono fun _ e => e.mono fun _ => le_of_abs_le)
      (h.mono fun _ t => t.eventually_le_const (by linarith)) (half_pos hε),
    integral_le_of_nearly (f := fun i x => -f i x) (a := -a + ε / 2) (int.mono fun _ e => e.neg)
      (bdd.mono fun _ e => e.mono fun _ => (neg_le_abs _).trans)
      (h.mono fun _ t => t.neg.eventually_le_const (by linarith)) (half_pos hε)] with i x y
  simp only [probReal_univ, one_mul, integral_neg] at x y
  rw [Metric.mem_closedBall, Real.dist_eq]
  exact abs_le.2 ⟨by linarith, by linarith⟩

namespace Often
theorem mono (h : I.Often μ P) (k : ∀ ω, P ω → Q ω) : I.Often μ Q :=
  let ⟨A, c, p, m, le, e⟩ := h
  ⟨A, c, p, m, le, fun ω a => k ω (e ω a)⟩

theorem of_le {A : I → Set α} {c : ℝ} (pos : 0 < c) (m : ∀ i, MeasurableSet (A i)) (le : ∀ᶠ i in I.𝒰, c ≤ (μ i).real (A i)) :
    I.Often μ fun ω => ∀ᶠ i in I.𝒰, ω i ∈ A i := ⟨A, c, pos, m, le, fun _ e => e⟩

protected theorem «exists» (h : I.Often μ P) : ∃ ω, P ω := by
  obtain ⟨A, c, p, -, le, e⟩ := h
  have ne : ∀ᶠ i in I.𝒰, ∃ x, x ∈ A i := le.mono fun i le => nonempty_of_measureReal_ne_zero (p.trans_le le).ne'
  have : Nonempty α := ne.exists.elim fun _ h => h.nonempty
  exact (I.skolem ne).imp e

theorem and_nearly (h : I.Often μ P) (k : ∀ᶠ ω in I.nearly μ, Q ω) : I.Often μ fun ω => P ω ∧ Q ω := by
  obtain ⟨A, c, p, m, le, e⟩ := h
  obtain ⟨B, m', t, k⟩ := exists_measurable_of_nearly k
  refine ⟨fun i => A i \ B i, c / 2, half_pos p, fun i => (m i).diff (m' i), ?_,
    fun ω a => ⟨e ω (a.mono fun _ => And.left), k ω (a.mono fun _ => And.right)⟩⟩
  filter_upwards [le, tendsto_ennreal_zero.1 t _ (half_pos p)] with i a b
  have : (μ i).real (B i) ≤ c / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos p).le b
  linarith [le_measureReal_sdiff (μ := μ i) (s₁ := A i) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top b)]

theorem frequently (h : I.Often μ P) : ∃ᶠ ω in I.nearly μ, P ω := fun k => (h.and_nearly k).exists.elim fun _ e => e.2 e.1

theorem neBot (h : I.Often μ P) : (I.nearly μ).NeBot := ⟨fun e => h.frequently (by simp [e])⟩

theorem of_nearly {c : ℝ} (pos : 0 < c) (le : ∀ᶠ i in I.𝒰, c ≤ (μ i).real .univ) (h : ∀ᶠ ω in I.nearly μ, P ω) : I.Often μ P :=
  ((of_le pos (fun _ => .univ) le).and_nearly h).mono fun _ => And.right

theorem mono_measure [∀ i, IsFiniteMeasure (ν i)] {C : ℝ≥0∞} (h : I.Often μ P) (hC : C ≠ ∞)
    (k : ∀ᶠ i in I.𝒰, ∀ A, μ i A ≤ C * ν i A) : I.Often ν P := by
  obtain ⟨A, c, p, m, le, e⟩ := h
  refine ⟨A, c / (C.toReal + 1), by positivity, m, ?_, e⟩
  filter_upwards [le, k] with i a b
  have : (μ i).real (A i) ≤ C.toReal * (ν i).real (A i) :=
    (ENNReal.toReal_mono (by finiteness) (b (A i))).trans_eq ENNReal.toReal_mul
  rw [div_le_iff₀ (by positivity)]
  linarith [measureReal_nonneg (μ := ν i) (s := A i)]
end Often

theorem nearly_neBot {c : ℝ} (pos : 0 < c) (le : ∀ᶠ i in I.𝒰, c ≤ (μ i).real .univ) : (I.nearly μ).NeBot :=
  (Often.of_le pos (fun _ => .univ) le).neBot

instance [∀ i, IsProbabilityMeasure (μ i)] : (I.nearly μ).NeBot := nearly_neBot one_pos (by simp)

theorem often_or_nearly_not [∀ i, IsFiniteMeasure (μ i)] (m : ∀ i, MeasurableSet {x | p i x}) :
    I.Often μ (fun ω => ∀ᶠ i in I.𝒰, p i (ω i)) ∨ ∀ᶠ ω in I.nearly μ, ∀ᶠ i in I.𝒰, ¬ p i (ω i) := by
  refine or_iff_not_imp_left.2 fun n => (nearly_eventually_iff_le (p := fun i x => ¬ p i x)).2 fun ε hε => ?_
  refine (Ultrafilter.eventually_not.2 fun k => n (Often.of_le hε m k)).mono fun i e => ?_
  simp only [not_not]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le).2 (le_of_not_ge e)

theorem exists_mem_of_nearly {A : I → Set α} {c : ℝ≥0∞} (pos : 0 < c) (le : ∀ᶠ i in I.𝒰, c ≤ μ i (A i))
    (h : ∀ᶠ ω in I.nearly μ, P ω) : ∃ ω, P ω ∧ ∀ᶠ i in I.𝒰, ω i ∈ A i := by
  by_contra n
  have t := (nearly_eventually_iff (μ := μ) (p := fun i x => x ∉ A i)).1 <|
    h.mono fun ω e => Ultrafilter.eventually_not.2 fun k => n ⟨ω, e, k⟩
  obtain ⟨i, a, b⟩ := (le.and (t.eventually_lt_const pos)).exists
  exact a.not_gt (by simpa using b)

end ShtukaTheory.Index
