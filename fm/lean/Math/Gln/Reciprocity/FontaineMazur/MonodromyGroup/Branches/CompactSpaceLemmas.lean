import Gln.Reciprocity.FontaineMazur.Ground.Bundle

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy.Branches

section AndOr

variable {Y : Type*} [TopologicalSpace Y] {𝓕 : Set (Y → ℝ)} {f : Y → ℝ}

theorem one_sub_pow_mul_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (l : ℕ) : (1 - s) ^ l * (1 + l * s) ≤ 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have : 0 ≤ (1 - s) ^ l * (s * s * (l + 1)) := mul_nonneg (pow_nonneg (by linarith) _) (by positivity)
    rw [pow_succ]; push_cast; nlinarith

theorem one_sub_one_sub_pow_le {s : ℝ} (h1 : s ≤ 1) (l : ℕ) : 1 - (1 - s) ^ l ≤ l * s := by
  have := one_add_mul_le_pow (a := -s) (by linarith) l
  rw [← sub_eq_add_neg] at this; linarith

theorem one_sub_pow_le {s ε : ℝ} {l : ℕ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (pos : 0 < ε) (le : 1 ≤ ε * (l * s)) : (1 - s) ^ l ≤ ε := by
  have h := one_sub_pow_mul_le h0 h1 l
  have n : 0 ≤ (1 - s) ^ l := pow_nonneg (by linarith) _
  nlinarith [mul_le_mul_of_nonneg_left le n, mul_le_mul_of_nonneg_left h pos.le, mul_nonneg n pos.le]

theorem exists_threshold {α β ε : ℝ} (h0 : 0 ≤ α) (lt : α < β) (h1 : β ≤ 1) (pos : 0 < ε) :
    ∃ k l : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, (t ≤ α → 1 - (1 - t ^ k) ^ l ≤ ε) ∧ (β ≤ t → (1 - t ^ k) ^ l ≤ ε) := by
  have hβ : 0 < β := h0.trans_lt lt
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h0 hβ.le) ((div_lt_one hβ).2 lt)).div_const ε).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 (lt.trans_le h1))
  obtain ⟨k, hk⟩ := (lim.eventually_le_const (u := ε) (by simpa using pos)).exists
  refine ⟨k, ⌈1 / (ε * β ^ k)⌉₊, fun t ⟨t0, t1⟩ => ⟨fun le => ?_, fun le => ?_⟩⟩
  · calc _ ≤ ⌈1 / (ε * β ^ k)⌉₊ * t ^ k := one_sub_one_sub_pow_le (pow_le_one₀ t0 t1) _
      _ ≤ (1 / (ε * β ^ k) + 1) * α ^ k := by gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le
      _ = (α / β) ^ k / ε + α ^ k := by rw [div_pow]; field_simp
      _ ≤ ε := hk
  · refine one_sub_pow_le (by positivity) (pow_le_one₀ t0 t1) pos ?_
    calc (1 : ℝ) = ε * (1 / (ε * β ^ k) * β ^ k) := by field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _

structure IsAndOr (𝓕 : Set (Y → ℝ)) : Prop where
  continuous : ∀ f ∈ 𝓕, Continuous f
  mem : ∀ f ∈ 𝓕, ∀ y, f y ∈ Icc (0 : ℝ) 1
  zero : 0 ∈ 𝓕
  one : 1 ∈ 𝓕
  both : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, f * g ∈ 𝓕
  either : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, 1 - (1 - f) * (1 - g) ∈ 𝓕

theorem IsAndOr.pow (h : IsAndOr 𝓕) (hf : f ∈ 𝓕) (k : ℕ) : f ^ k ∈ 𝓕 := by
  induction k with
  | zero => simpa using h.one
  | succ k ih => rw [pow_succ]; exact h.both _ ih _ hf

theorem IsAndOr.any (h : IsAndOr 𝓕) (hf : f ∈ 𝓕) (l : ℕ) : 1 - (1 - f) ^ l ∈ 𝓕 := by
  induction l with
  | zero => simpa using h.zero
  | succ l ih => simpa [pow_succ] using h.either _ ih _ hf

theorem IsAndOr.exists_separating (h : IsAndOr 𝓕) {C C' : Set Y} (hC : IsCompact C) (hC' : IsCompact C')
    (sep : ∀ x ∈ C, ∀ y ∈ C', ∃ f ∈ 𝓕, f y < f x) :
    ∀ ε > (0 : ℝ), ∃ f ∈ 𝓕, (∀ y ∈ C, 1 - f y ≤ ε) ∧ ∀ y ∈ C', f y ≤ ε := by
  let Sep (C C' : Set Y) := ∀ ε > (0 : ℝ), ∃ f ∈ 𝓕, (∀ y ∈ C, 1 - f y ≤ ε) ∧ ∀ y ∈ C', f y ≤ ε
  have near (x) (hx : x ∈ C) : ∃ U ∈ 𝓝 x, Sep U C' := by
    refine hC'.induction_on (p := fun S => ∃ U ∈ 𝓝 x, Sep U S) ⟨univ, univ_mem, fun ε pos => ⟨1, h.one, by simp [pos.le]⟩⟩ ?_ ?_ ?_
    · rintro S T le ⟨U, hU, s⟩
      exact ⟨U, hU, fun ε pos => (s ε pos).imp fun f hf => ⟨hf.1, hf.2.1, fun y hy => hf.2.2 y (le hy)⟩⟩
    · rintro S T ⟨U, hU, s⟩ ⟨U', hU', s'⟩
      refine ⟨U ∩ U', inter_mem hU hU', fun ε pos => ?_⟩
      obtain ⟨f, hf, f1, f0⟩ := s _ (half_pos pos)
      obtain ⟨g, hg, g1, g0⟩ := s' _ (half_pos pos)
      refine ⟨f * g, h.both _ hf _ hg, fun y hy => ?_, fun y hy => ?_⟩ <;>
        obtain ⟨_, _⟩ := h.mem f hf y <;> obtain ⟨_, _⟩ := h.mem g hg y <;> rw [Pi.mul_apply]
      · nlinarith [f1 y hy.1, g1 y hy.2]
      · rcases hy with hy | hy
        · nlinarith [f0 y hy]
        · nlinarith [g0 y hy]
    · intro y hy
      obtain ⟨f, hf, lt⟩ := sep x hx y hy
      obtain ⟨α, l1, lt⟩ := exists_between lt
      obtain ⟨β, lt, l2⟩ := exists_between lt
      refine ⟨{z | f z ≤ α}, mem_nhdsWithin_of_mem_nhds (((h.continuous f hf).tendsto y).eventually_le_const l1),
        {z | β ≤ f z}, ((h.continuous f hf).tendsto x).eventually_const_le l2, fun ε pos => ?_⟩
      obtain ⟨k, l, t⟩ := exists_threshold ((h.mem f hf y).1.trans l1.le) lt (l2.le.trans (h.mem f hf x).2) pos
      exact ⟨_, h.any (h.pow hf k) l, fun z hz => by simpa using (t _ (h.mem f hf z)).2 hz,
        fun z hz => (t _ (h.mem f hf z)).1 hz⟩
  refine hC.induction_on (p := fun S => Sep S C') (fun ε pos => ⟨0, h.zero, by simp [pos.le]⟩) ?_ ?_
    fun x hx => (near x hx).imp fun _ h => ⟨mem_nhdsWithin_of_mem_nhds h.1, h.2⟩
  · exact fun S T le s ε pos => (s ε pos).imp fun f hf => ⟨hf.1, fun y hy => hf.2.1 y (le hy), hf.2.2⟩
  · intro S T s s' ε pos
    obtain ⟨f, hf, f1, f0⟩ := s _ (half_pos pos)
    obtain ⟨g, hg, g1, g0⟩ := s' _ (half_pos pos)
    refine ⟨_, h.either _ hf _ hg, fun y hy => ?_, fun y hy => ?_⟩ <;>
      obtain ⟨_, _⟩ := h.mem f hf y <;> obtain ⟨_, _⟩ := h.mem g hg y <;>
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    · rcases hy with hy | hy
      · nlinarith [f1 y hy]
      · nlinarith [g1 y hy]
    · nlinarith [f0 y hy, g0 y hy]

end AndOr

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {f : X → ℝ} {Ω : Set X} {c : ℝ}

theorem integrable_of_continuous (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem le_setIntegral (h : Continuous f) (hΩ : MeasurableSet Ω) (le : ∀ x ∈ Ω, c ≤ f x) : c * μ.real Ω ≤ ∫ x in Ω, f x ∂μ := by
  simpa [mul_comm] using setIntegral_mono_on (μ := μ) (integrable_const c) (integrable_of_continuous h) hΩ le

theorem setIntegral_le (h : Continuous f) (hΩ : MeasurableSet Ω) (le : ∀ x ∈ Ω, f x ≤ c) : ∫ x in Ω, f x ∂μ ≤ c * μ.real Ω := by
  simpa [mul_comm] using setIntegral_mono_on (μ := μ) (integrable_of_continuous h) (integrable_const c) hΩ le

theorem le_of_forall_le_add_mul {a b c : ℝ} (h : ∀ ε > (0 : ℝ), a ≤ b + ε * c) : a ≤ b :=
  ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε => b + ε * c)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall h)

theorem le_setIntegral_of_local {m : Set X → ℝ} {C : ℝ} (hf : Continuous f) (empty : m ∅ ≤ 0)
    (add : ∀ {A B}, MeasurableSet A → MeasurableSet B → Disjoint A B → m (A ∪ B) ≤ m A + m B)
    (loc : ∀ {A x r}, MeasurableSet A → 0 ≤ r → A ⊆ Metric.closedBall x r → m A ≤ (f x + C * r) * μ.real A)
    (hΩ : MeasurableSet Ω) : m Ω ≤ ∫ x in Ω, f x ∂μ := by
  refine le_of_forall_le_add_mul (c := 2 * μ.real Ω) fun ε pos => ?_
  have cont : Continuous fun x => f x + 2 * ε := by fun_prop
  obtain ⟨U, -, sub, h⟩ : ∃ U, MeasurableSet U ∧ univ ⊆ U ∧ ∀ A ⊆ U, MeasurableSet A → m A ≤ ∫ x in A, f x + 2 * ε ∂μ := by
    refine isCompact_univ.induction_on
      (p := fun S => ∃ U, MeasurableSet U ∧ S ⊆ U ∧ ∀ A ⊆ U, MeasurableSet A → m A ≤ ∫ x in A, f x + 2 * ε ∂μ)
      ⟨∅, by simpa⟩ (fun S T le h => h.imp fun _ h => ⟨h.1, le.trans h.2.1, h.2.2⟩) ?_ fun x _ => ?_
    · rintro S T ⟨U, hU, s, h⟩ ⟨U', hU', s', h'⟩
      refine ⟨U ∪ U', hU.union hU', union_subset_union s s', fun A le hA => ?_⟩
      have a := add (hA.inter hU) (hA.diff hU) (disjoint_sdiff_inter.symm)
      have i := setIntegral_union (μ := μ) (disjoint_sdiff_inter.symm) (hA.diff hU) (integrable_of_continuous cont)
        (integrable_of_continuous cont)
      rw [inter_union_diff] at a i
      linarith [h _ inter_subset_right (hA.inter hU), h' _ (diff_subset_iff.2 le) (hA.diff hU)]
    · have e1 := eventually_closedBall_subset ((hf.tendsto x).eventually_const_le (sub_lt_self (f x) pos))
      have e2 := ((continuous_const_mul C).tendsto' 0 0 (mul_zero _)).eventually_le_const pos
      obtain ⟨r, r0, r1, r2⟩ := (e1.and e2).exists_gt
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x r0), _, measurableSet_closedBall, subset_rfl,
        fun A le hA => (loc hA r0.le le).trans (le_setIntegral cont hA fun y hy => ?_)⟩
      linarith [show f x - ε ≤ f y from r1 (le hy)]
  refine (h Ω ((subset_univ _).trans sub) hΩ).trans_eq ?_
  rw [integral_add (integrable_of_continuous hf) (integrable_const _)]; simp; ring

variable (μ) [μ.IsOpenPosMeasure]

omit [CompactSpace X] [BorelSpace X] in
theorem real_closedBall_pos (x : X) {r : ℝ} (pos : 0 < r) : 0 < μ.real (Metric.closedBall x r) :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos μ x pos).ne' (measure_ne_top _ _)

theorem exists_abs_le_of_integral_sq_le (x : X) (C : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ f : X → ℝ, Continuous f → (∀ y, |f y - f x| ≤ C * dist y x) → ∫ y, f y ^ 2 ∂μ ≤ δ → |f x| ≤ ε := by
  obtain ⟨r, r0, hr⟩ := exists_pos_mul_lt (half_pos pos) |C|
  have m := real_closedBall_pos μ x r0
  have p : 0 < (ε / 2) ^ 2 * μ.real (Metric.closedBall x r) := by positivity
  refine ⟨_, half_pos p, fun f hf lip le => le_of_not_gt fun lt => ?_⟩
  have cont : Continuous fun y => f y ^ 2 := by fun_prop
  have := (le_setIntegral (μ := μ) (c := (ε / 2) ^ 2) (Ω := Metric.closedBall x r) cont measurableSet_closedBall fun y hy => by
    have : C * dist y x ≤ |C| * r := mul_le_mul (le_abs_self _) hy dist_nonneg (abs_nonneg _)
    rw [← sq_abs (f y)]
    gcongr
    linarith [lip y, abs_sub_abs_le_abs_sub (f x) (f y), abs_sub_comm (f x) (f y)]).trans
    (setIntegral_le_integral (integrable_of_continuous cont) (.of_forall fun _ => sq_nonneg _))
  linarith

theorem le_of_integral_pow_le {M : ℝ} (hf : Continuous f) (nonneg : ∀ x, 0 ≤ f x) (hM : 0 ≤ M)
    (le : ∀ k : ℕ, ∫ x, f x ^ k ∂μ ≤ M ^ k) (x : X) : f x ≤ M := by
  refine le_of_not_gt fun lt => ?_
  obtain ⟨β, l1, l2⟩ := exists_between lt
  have hβ := hM.trans_lt l1
  obtain ⟨r, r0, hr⟩ := (eventually_closedBall_subset ((hf.tendsto x).eventually_const_le l2)).exists_gt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (real_closedBall_pos μ x r0) ((div_lt_one hβ).2 l1)
  have cont : Continuous fun y => f y ^ k := by fun_prop
  have := (le_setIntegral (μ := μ) cont measurableSet_closedBall fun y hy => pow_le_pow_left₀ hβ.le (hr hy) k).trans
    (setIntegral_le_integral (integrable_of_continuous cont) (.of_forall fun _ => pow_nonneg (nonneg _) _))
  rw [div_pow, div_lt_iff₀ (by positivity)] at hk
  linarith [le k]

end FontaineMazurTheory.Monodromy.Branches
