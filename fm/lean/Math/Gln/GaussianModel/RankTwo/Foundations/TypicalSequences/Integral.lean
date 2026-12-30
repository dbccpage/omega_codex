import Gln.GaussianModel.RankTwo.Foundations.TypicalSequences.Basic

namespace RankTwoForms
open GaussianFoundations Filter MeasureTheory Topology

section
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {f : X → ℝ} {t ε M : ℝ}

theorem measureReal_lt_le (p : ∀ z, 0 ≤ f z) (int : Integrable f ν) (pos : 0 < t) (h : ∫ z, f z ∂ν ≤ t * ε) : ν.real {z | t < f z} ≤ ε :=
  (measureReal_mono fun _ h => le_of_lt (α := ℝ) h).trans (le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (.of_forall p) int t).trans h) pos)

theorem integral_le_add_mul {s : Set X} (int : Integrable f ν) (m : 0 ≤ M) (a : ∀ z ∉ s, f z ≤ t) (b : ∀ z, f z ≤ t + M) :
    ∫ z, f z ∂ν ≤ t + M * ν.real s := by
  have k := measurableSet_toMeasurable ν s
  have j := (integrable_const (μ := ν) M).indicator k
  refine (integral_mono int ((integrable_const t).add j) fun z => ?_).trans_eq ?_
  · by_cases h : z ∈ toMeasurable ν s
    · simpa [h] using b z
    · simpa [h] using a z fun k => h (subset_toMeasurable _ _ k)
  · rw [integral_add' (integrable_const t) j, integral_indicator_const _ k]; simp [Measure.real, mul_comm]

end

variable {I α : Type*} {P : I → Type*} [∀ i, MeasurableSpace (P i)] {l : Filter I} {μ : ∀ i, Measure (P i)} [∀ i, IsProbabilityMeasure (μ i)]
  {f g : ∀ i, P i → ℝ} {a b M : ℝ}

theorem typical_le_mul_integral (int : ∀ᶠ i in l, Integrable (f i) (μ i)) :
    ∀ᶠ x in typical l μ, ∃ M > 0, ∀ᶠ i in l, |f i (x i)| ≤ M * ∫ z, |f i z| ∂μ i := by
  refine typical_of_small fun ε e => ⟨fun i z => |f i z| ≤ ε⁻¹ * ∫ z, |f i z| ∂μ i, int.mono fun i int => ?_, .of_forall fun _ h => ⟨_, inv_pos.2 e, h⟩⟩
  rcases (by positivity : 0 ≤ ∫ z, |f i z| ∂μ i).eq_or_lt with h | h
  · have : ∀ᵐ z ∂μ i, |f i z| ≤ ε⁻¹ * ∫ z, |f i z| ∂μ i :=
      ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) int.abs).1 h.symm).mono fun z k => by rw [← h, mul_zero]; exact k.le
    rw [Measure.real, ae_iff.1 this]; exact e.le
  · simp only [not_le]; exact measureReal_lt_le (fun _ => abs_nonneg _) int.abs (by positivity) (le_of_eq (by field_simp))

theorem typical_isBigO (int : ∀ᶠ i in l, Integrable (f i) (μ i)) : ∀ᶠ x in typical l μ, (fun i => f i (x i)) =O[l] fun i => ∫ z, |f i z| ∂μ i :=
  (typical_le_mul_integral int).mono fun _ ⟨M, m, h⟩ => .of_bound M (h.mono fun _ h => h.trans (by gcongr; exact le_abs_self _))

theorem typical_le_mul {r : I → ℝ} (p : ∀ i z, 0 ≤ f i z) (int : ∀ᶠ i in l, Integrable (f i) (μ i)) (h : ∀ᶠ i in l, ∫ z, f i z ∂μ i ≤ r i) :
    ∀ᶠ x in typical l μ, ∃ M > 0, ∀ᶠ i in l, f i (x i) ≤ M * r i := by
  refine (typical_le_mul_integral int).mono fun x ⟨M, m, k⟩ => ⟨M, m, ?_⟩
  simp only [abs_of_nonneg (p _ _)] at k
  filter_upwards [h, k] with i h k using k.trans (by gcongr)

theorem typical_bounded (p : ∀ i z, 0 ≤ f i z) (int : ∀ᶠ i in l, Integrable (f i) (μ i)) (h : ∀ᶠ i in l, ∫ z, f i z ∂μ i ≤ a) :
    ∀ᶠ x in typical l μ, ∃ M, ∀ᶠ i in l, f i (x i) ≤ M := (typical_le_mul p int h).mono fun _ ⟨_, _, h⟩ => ⟨_, h⟩

theorem typical_tendsto_zero (p : ∀ i z, 0 ≤ f i z) (int : ∀ᶠ i in l, Integrable (f i) (μ i)) (h : Tendsto (fun i => ∫ z, f i z ∂μ i) l (𝓝 0)) :
    ∀ᶠ x in typical l μ, Tendsto (fun i => f i (x i)) l (𝓝 0) :=
  (typical_isBigO int).mono fun _ k => k.trans_tendsto (by simpa only [abs_of_nonneg (p _ _)])

theorem typical_exists_le [Unbounded l] {f : α → ∀ i, P i → ℝ} (p : ∀ m i z, 0 ≤ f m i z) (int : ∀ m, ∀ᶠ i in l, Integrable (f m i) (μ i))
    (h : ∀ ε > 0, ∃ m, ∀ᶠ i in l, ∫ z, f m i z ∂μ i ≤ ε) : ∀ᶠ x in typical l μ, ∀ ε > 0, ∃ m, ∀ᶠ i in l, f m i (x i) ≤ ε := by
  refine eventually_forall_pos (fun ε e => typical_of_small fun δ d => ?_) fun _ _ _ _ le h => h.imp fun _ h => h.mono fun _ h => h.trans le
  obtain ⟨m, h⟩ := h _ (mul_pos e d)
  refine ⟨fun i z => f m i z ≤ ε, ?_, .of_forall fun _ h => ⟨m, h⟩⟩
  filter_upwards [h, int m] with i h int using by simpa using measureReal_lt_le (p m i) int e h

theorem typical_frequently_lim_le [Unbounded l] [l.NeBot] {G : Filter α} [G.NeBot] [G.IsCountablyGenerated] {f : α → ∀ i, P i → ℝ}
    {F : α → (∀ i, P i) → ℝ} (p : ∀ m i z, 0 ≤ f m i z) (int : ∀ m, ∀ᶠ i in l, Integrable (f m i) (μ i))
    (t : ∀ᶠ x in typical l μ, ∀ m, Tendsto (fun i => f m i (x i)) l (𝓝 (F m x))) (h : ∀ ε > 0, ∀ᶠ m in G, ∀ᶠ i in l, ∫ z, f m i z ∂μ i ≤ ε) :
    ∀ᶠ x in typical l μ, ∀ ε > 0, ∃ᶠ m in G, F m x ≤ ε := by
  obtain ⟨s, B⟩ := G.exists_antitone_basis
  have k n := typical_exists_le (l := l) (μ := μ) (f := fun m : s n => f m) (p ·) (int ·) fun ε e =>
    let ⟨m, a, b⟩ := ((h ε e).and (B.mem n)).exists; ⟨⟨m, b⟩, a⟩
  filter_upwards [t, eventually_countable_forall.2 k] with x t k ε e
  exact B.1.frequently_iff.2 fun n _ => let ⟨m, k⟩ := k n ε e; ⟨m, m.2, le_of_tendsto (t m) k⟩

theorem typical_lim_tendsto_zero [Unbounded l] [l.NeBot] [Preorder α] {f : α → ∀ i, P i → ℝ} {F : α → (∀ i, P i) → ℝ}
    (p : ∀ m i z, 0 ≤ f m i z) (int : ∀ m, ∀ᶠ i in l, Integrable (f m i) (μ i))
    (t : ∀ᶠ x in typical l μ, ∀ m, Tendsto (fun i => f m i (x i)) l (𝓝 (F m x))) (anti : ∀ᶠ x in typical l μ, Antitone (F · x))
    (h : ∀ ε > 0, ∃ m, ∀ᶠ i in l, ∫ z, f m i z ∂μ i ≤ ε) : ∀ᶠ x in typical l μ, Tendsto (F · x) atTop (𝓝 0) := by
  filter_upwards [t, anti, typical_exists_le p int h] with x t anti h
  refine (tendsto_zero_iff_le fun m => ge_of_tendsto' (t m) fun _ => p ..).2 fun ε e => ?_
  obtain ⟨m, h⟩ := h ε e
  exact (eventually_ge_atTop m).mono fun n le => (anti le).trans (le_of_tendsto (t m) h)

theorem frequently_typical_le (int : ∀ᶠ i in l, Integrable (f i) (μ i)) (low : ∀ᶠ i in l, ∀ z, M ≤ f i z) (h : ∀ᶠ i in l, ∫ z, f i z ∂μ i ≤ a)
    (lt : a < b) : ∃ᶠ x in typical l μ, ∀ᶠ i in l, f i (x i) ≤ b := by
  have pos : 0 < |b - M| + 1 := by positivity
  refine frequently_typical (p := fun i z => f i z ≤ b) (div_pos (sub_pos.2 lt) pos) ?_
  filter_upwards [int, low, h] with i int low h
  have := integral_le_add_mul (f := fun z => -f i z) (s := {z | f i z ≤ b}) (t := -b) int.neg pos.le (fun z n => neg_le_neg (le_of_not_ge n))
    fun z => by linarith [low z, le_abs_self (b - M)]
  rw [integral_neg] at this; rw [div_le_iff₀' pos]; linarith

theorem frequently_typical_ge (int : ∀ᶠ i in l, Integrable (f i) (μ i)) (up : ∀ᶠ i in l, ∀ z, f i z ≤ M) (h : ∀ᶠ i in l, a ≤ ∫ z, f i z ∂μ i)
    (lt : b < a) : ∃ᶠ x in typical l μ, ∀ᶠ i in l, b ≤ f i (x i) := by
  simpa using frequently_typical_le (l := l) (μ := μ) (f := fun i z => -f i z) (M := -M) (int.mono fun _ h => h.neg) (by simpa)
    (by simpa [integral_neg]) (neg_lt_neg lt)

def SmallTails (l : Filter I) (μ : ∀ i, Measure (P i)) (f : ∀ i, P i → ℝ) : Prop :=
  ∀ ε > 0, ∃ M, ∀ᶠ i in l, Integrable (f i) (μ i) ∧ ∫ z, max (f i z - M) 0 ∂μ i ≤ ε

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem SmallTails.of_le (int : ∀ᶠ i in l, Integrable (f i) (μ i)) (h : ∀ᶠ i in l, ∀ z, f i z ≤ M) : SmallTails l μ f := fun ε e =>
  ⟨M, by filter_upwards [int, h] with i int h using ⟨int, by simp [h, e.le]⟩⟩

theorem SmallTails.of_sq (int : ∀ᶠ i in l, MemLp (f i) 2 (μ i)) (h : ∀ᶠ i in l, ∫ z, f i z ^ 2 ∂μ i ≤ a) : SmallTails l μ f := fun ε e => by
  obtain ⟨M, pos, le⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (a / ε))).exists
  use M
  filter_upwards [int, h] with i int h
  refine ⟨int.integrable one_le_two, (integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (int.integrable_sq.div_const M)
    (.of_forall fun z => max_le ((le_div_iff₀ pos).2 (by nlinarith [sq_nonneg (f i z - M), sq_nonneg (f i z)])) (by positivity))).trans ?_⟩
  rw [integral_div]; exact (div_le_iff₀' pos).2 (h.trans ((div_le_iff₀ e).1 le))

theorem SmallTails.mono (t : SmallTails l μ g) (int : ∀ᶠ i in l, Integrable (f i) (μ i)) (h : ∀ᶠ i in l, ∀ z, f i z ≤ g i z + a) : SmallTails l μ f := by
  intro ε e
  obtain ⟨M, t⟩ := t ε e
  use M + a
  filter_upwards [t, int, h] with i t int h
  exact ⟨int, (integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (t.1.sub (integrable_const M)).pos_part
    (.of_forall fun z => max_le_max_right _ (by dsimp; linarith [h z]))).trans t.2⟩

theorem SmallTails.integral_le (t : SmallTails l μ f) (h : ∀ᶠ x in typical l μ, ∀ ε > 0, ∀ᶠ i in l, f i (x i) ≤ a + ε) :
    ∀ ε > 0, ∀ᶠ i in l, ∫ z, f i z ∂μ i ≤ a + ε := fun ε e => by
  have e' : 0 < ε / 3 := by positivity
  obtain ⟨M, t⟩ := t _ e'
  have h := ((typical_iff_tendsto_real (p := fun i z => f i z ≤ a + ε / 3)).1 (h.mono fun _ h => h _ e')).const_mul |M - a|
  rw [mul_zero] at h
  filter_upwards [t, h.eventually_le_const e'] with i ⟨int, t⟩ h
  have j : Integrable (fun z => max (f i z - M) 0) (μ i) := (int.sub (integrable_const M)).pos_part
  have := integral_le_add_mul (s := {z | ¬f i z ≤ a + ε / 3}) (t := a + ε / 3) (int.sub j) (abs_nonneg (M - a))
    (fun z n => (sub_le_self _ (le_max_right ..)).trans (not_not.1 n)) fun z => by dsimp; linarith [le_max_left (f i z - M) 0, le_abs_self (M - a)]
  rw [integral_sub' int j] at this; linarith

theorem integral_le_of_typical (j : ∀ᶠ i in l, Integrable (f i) (μ i)) (k : ∀ᶠ i in l, Integrable (g i) (μ i)) (bound : ∀ᶠ i in l, ∀ z, f i z - g i z ≤ M)
    (h : ∀ᶠ x in typical l μ, ∀ ε > 0, ∀ᶠ i in l, f i (x i) ≤ g i (x i) + ε) : ∀ ε > 0, ∀ᶠ i in l, ∫ z, f i z ∂μ i ≤ ∫ z, g i z ∂μ i + ε := fun ε e => by
  filter_upwards [j, k, (SmallTails.of_le (f := fun i z => f i z - g i z) ((j.and k).mono fun _ h => h.1.sub h.2) bound).integral_le (a := 0)
    (by simpa only [zero_add, sub_le_iff_le_add']) ε e] with i j k h
  rw [integral_sub j k] at h; linarith

theorem lim_integral_le_of_typical [l.NeBot] (j : ∀ᶠ i in l, Integrable (f i) (μ i)) (k : ∀ᶠ i in l, Integrable (g i) (μ i))
    (bound : ∀ᶠ i in l, ∀ z, f i z - g i z ≤ M) (s : Tendsto (fun i => ∫ z, f i z ∂μ i) l (𝓝 a)) (t : Tendsto (fun i => ∫ z, g i z ∂μ i) l (𝓝 b))
    (h : ∀ᶠ x in typical l μ, ∃ u v, Tendsto (fun i => f i (x i)) l (𝓝 u) ∧ Tendsto (fun i => g i (x i)) l (𝓝 v) ∧ u ≤ v) : a ≤ b :=
  le_of_forall_pos_le_add fun ε e => le_of_tendsto_of_tendsto s (t.add_const ε) <| integral_le_of_typical j k bound
    (h.mono fun _ ⟨u, v, s, t, h⟩ ε e => (s.eventually_lt (t.add_const ε) (by linarith)).mono fun _ => le_of_lt) ε e

theorem SmallTails.tendsto_integral (s : SmallTails l μ f) (t : SmallTails l μ fun i z => -f i z)
    (h : ∀ᶠ x in typical l μ, Tendsto (fun i => f i (x i)) l (𝓝 a)) : Tendsto (fun i => ∫ z, f i z ∂μ i) l (𝓝 a) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  filter_upwards [s.integral_le (h.mono fun _ h _ e => h.eventually_le_const (lt_add_of_pos_right _ e)) ε e,
    t.integral_le (h.mono fun _ h _ e => h.neg.eventually_le_const (lt_add_of_pos_right _ e)) ε e] with i s t
  rw [integral_neg] at t; rw [Real.closedBall_eq_Icc]; exact ⟨by linarith, s⟩

theorem tendsto_integral_of_typical (m : ∀ᶠ i in l, AEStronglyMeasurable (f i) (μ i)) (bound : ∀ᶠ i in l, ∀ z, |f i z| ≤ M)
    (h : ∀ᶠ x in typical l μ, Tendsto (fun i => f i (x i)) l (𝓝 a)) : Tendsto (fun i => ∫ z, f i z ∂μ i) l (𝓝 a) :=
  have int : ∀ᶠ i in l, Integrable (f i) (μ i) := (m.and bound).mono fun _ h => .of_bound h.1 M (.of_forall h.2)
  (SmallTails.of_le int (bound.mono fun _ h z => le_of_abs_le (h z))).tendsto_integral
    (.of_le (int.mono fun _ h => h.neg) (bound.mono fun _ h z => (neg_le_abs _).trans (h z))) h

end RankTwoForms
