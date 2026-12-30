import Gln.GaussianModel.QuaternionForms.Walls.Brackets.Defs
import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Main

namespace QuaternionForms.Walls.Brackets
open Set Filter Topology MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {X κ : Type} [TopologicalSpace X] [MeasurableSpace X] {S U : Set X} {φ ψ f : X → ℝ} {x : X} {L L' : (X → ℝ) → ℝ} {P : (X → ℝ) → Prop}

structure TestOn (S : Set X) (φ : X → ℝ) : Prop where
  test : IsTest φ
  sub : tsupport φ ⊆ S

def small (S : Set X) (x : X) : Filter (X → ℝ) := comap tsupport (𝓝 x).smallSets ⊓ 𝓟 {φ | TestOn S φ}

theorem eventually_small : (∀ᶠ φ in small S x, P φ) ↔ ∃ V ∈ 𝓝 x, ∀ φ, TestOn S φ → tsupport φ ⊆ V → P φ := by
  rw [small, (((𝓝 x).hasBasis_smallSets.comap tsupport).inf_principal _).eventually_iff]
  exact exists_congr fun V => and_congr_right fun _ => ⟨fun h _ a b => h ⟨b, a⟩, fun h _ a => h _ a.2 a.1⟩

theorem small_intro (v : U ∈ 𝓝 x) (h : ∀ φ, TestOn S φ → tsupport φ ⊆ U → P φ) : ∀ᶠ φ in small S x, P φ := eventually_small.2 ⟨U, v, h⟩
theorem small_testOn (S : Set X) (x : X) : ∀ᶠ φ in small S x, TestOn S φ := small_intro univ_mem fun _ a _ => a
theorem testOn_self (t : IsTest φ) : TestOn (tsupport φ) φ := ⟨t, subset_rfl⟩
theorem TestOn.mono (t : TestOn S φ) (s : S ⊆ U) : TestOn U φ := ⟨t.1, t.2.trans s⟩
theorem small_mono (s : S ⊆ U) : small S x ≤ small U x := inf_le_inf_left _ (principal_mono.2 fun _ t => t.mono s)
theorem TestOn.tests_of_testOn_tsupport {H c} (t : TestOn (tsupport φ) ψ) (a : Tests H φ c) : Tests H ψ c := ⟨t.1, fun q m x h => a.smooth q m x (t.2 h)⟩

variable [BorelSpace X] [T2Space X]

theorem testOn_zero : TestOn S 0 := ⟨isTest_zero, by simp⟩
theorem TestOn.add (t : TestOn S φ) (u : TestOn S ψ) : TestOn S (φ + ψ) := ⟨t.1.add u.1, (tsupport_add _ _).trans (union_subset t.2 u.2)⟩
theorem TestOn.smul (t : TestOn S φ) (r : ℝ) : TestOn S (r • φ) := ⟨t.1.smul, (tsupport_smul_subset_right (fun _ => r) φ).trans t.2⟩
theorem TestOn.diff (t : TestOn S φ) (u : TestOn S ψ) : TestOn S (φ - ψ) := by simpa [sub_eq_add_neg] using t.add (u.smul (-1))
theorem TestOn.mul (t : TestOn S φ) (k : ContinuousOn f S) : TestOn S (φ * f) := ⟨t.1.mul_continuousOn (k.mono t.2), tsupport_mul_subset_left.trans t.2⟩
theorem TestOn.mul_test (t : TestOn S φ) (k : IsTest f) : TestOn S (φ * f) := ⟨t.1.mul k, tsupport_mul_subset_left.trans t.2⟩

theorem TestOn.of_abs_le (t : TestOn S φ) (m : Measurable ψ) (l : ∀ x, |ψ x| ≤ |φ x|) : TestOn S ψ := by
  have s : Function.support ψ ⊆ Function.support φ := fun x h e => h (by simpa [e] using l x)
  exact ⟨⟨m, t.1.bounded.imp fun _ h x => (l x).trans (h x), t.1.compact.mono s⟩, (closure_mono s).trans t.2⟩

theorem TestOn.indicator (t : TestOn S φ) (m : MeasurableSet U) : TestOn S (U.indicator φ) :=
  t.of_abs_le (t.1.measurable.indicator m) fun x => norm_indicator_le_norm_self φ x

theorem TestOn.abs (t : TestOn S φ) : TestOn S |φ| := t.of_abs_le t.1.measurable.abs (by simp)

theorem testOn_indicator (k : IsCompact S) : TestOn S (S.indicator 1) :=
  ⟨isTest_indicator k.measurableSet subset_rfl k, closure_minimal support_indicator_subset k.isClosed⟩

theorem continuousOn {H} (a : SmoothOn H f S) : ContinuousOn f S := fun x h => (a x h).continuousAt.continuousWithinAt

theorem test_induction (t : IsTest φ) (P : (X → ℝ) → Prop) (zero : P 0)
    (add : ∀ ψ χ, TestOn (tsupport φ) ψ → TestOn (tsupport φ) χ → P ψ → P χ → P (ψ + χ))
    (loc : ∀ x ∈ tsupport φ, ∀ᶠ ψ in small (tsupport φ) x, (0 ≤ φ → 0 ≤ ψ) → P ψ) : P φ := by
  have i {A} (m : MeasurableSet A) := (testOn_self t).indicator m
  obtain ⟨T, s, m, h⟩ : ∃ T ⊇ tsupport φ, MeasurableSet T ∧ ∀ A ⊆ T, MeasurableSet A → P (A.indicator φ) := by
    refine t.compact.induction_on (p := fun S => ∃ T ⊇ S, MeasurableSet T ∧ ∀ A ⊆ T, MeasurableSet A → P (A.indicator φ))
      ⟨∅, subset_rfl, .empty, fun A s _ => by rwa [subset_empty_iff.1 s, indicator_empty']⟩ (fun _ _ s ⟨T, a, b⟩ => ⟨T, s.trans a, b⟩) ?_ fun x hx => ?_
    · rintro _ _ ⟨T, s, m, h⟩ ⟨T', s', m', h'⟩
      refine ⟨T ∪ T', union_subset_union s s', m.union m', fun A a n => ?_⟩
      convert add _ _ (i (n.inter m)) (i (n.diff m)) (h _ inter_subset_right (n.inter m)) (h' _ (sdiff_subset_iff.2 a) (n.diff m))
      ext x; by_cases x ∈ A <;> by_cases x ∈ T <;> simp [*]
    · obtain ⟨V, v, h⟩ := eventually_small.1 (loc x hx)
      obtain ⟨O, T, o, p, a, b, d⟩ := (t.compact.diff (isOpen_interior (s := V))).separation_of_notMem fun h => h.2 (mem_interior_iff_mem_nhds.2 v)
      refine ⟨T, mem_nhdsWithin_of_mem_nhds (p.mem_nhds b), T, subset_rfl, p.measurableSet, fun A s m =>
        h _ (i m) (fun y hy => ?_) fun n => indicator_nonneg fun y _ => n y⟩
      by_contra n
      exact closure_minimal (support_indicator_subset.trans (s.trans d.subset_compl_left)) o.isClosed_compl hy
        (a ⟨(i m).2 hy, fun h => n (interior_subset h)⟩)
  simpa [indicator_eq_self.2 (subset_closure.trans s)] using h T subset_rfl m

theorem apply_add (m : IsMeasureOn L S) (t : TestOn S φ) (u : TestOn S ψ) : L (φ + ψ) = L φ + L ψ := m.apply_add t.1 u.1 t.2 u.2
theorem apply_smul (m : IsMeasureOn L S) (t : TestOn S φ) (r : ℝ) : L (r • φ) = r * L φ := m.apply_smul t.1 t.2

theorem apply_sub (m : IsMeasureOn L S) (t : TestOn S φ) (u : TestOn S ψ) : L (φ - ψ) = L φ - L ψ := by
  rw [eq_sub_iff_add_eq, ← apply_add m (t.diff u) u, sub_add_cancel]

theorem measure_const_mul (m : IsMeasureOn L S) (r : ℝ) : IsMeasureOn (fun φ => r * L φ) S := m.clm (.mul ℝ ℝ r)

theorem measure_sub (m : IsMeasureOn L S) (n : IsMeasureOn L' S) : IsMeasureOn (fun φ => L φ - L' φ) S := by
  simpa [sub_eq_add_neg] using m.add (measure_const_mul n (-1))

theorem measure_sum {s : Finset κ} {L : κ → (X → ℝ) → ℝ} (m : ∀ i, IsMeasureOn (L i) S) : IsMeasureOn (fun φ => ∑ i ∈ s, L i φ) S := by
  induction s using Finset.cons_induction with
  | empty => simpa using .zero
  | cons a s _ h => simpa using (m a).add h

theorem measure_of_compact (h : ∀ K ⊆ S, IsCompact K → ∃ L', IsMeasureOn L' K ∧ ∀ φ, TestOn K φ → L φ = L' φ) : IsMeasureOn L S := fun K s k => by
  obtain ⟨L', m, e⟩ := h K s k
  obtain ⟨μ, p, a, b, c, d⟩ := m K subset_rfl k
  exact ⟨μ, p, a, b, c, fun φ t u => (e φ ⟨t, u⟩).trans (d φ t u)⟩

theorem le_of_local (m : IsMeasureOn L S) (n : IsMeasureOn L' S) (t : TestOn S φ) (p : 0 ≤ φ)
    (h : ∀ x ∈ S, ∀ᶠ ψ in small S x, 0 ≤ ψ → L ψ ≤ L' ψ) : L φ ≤ L' φ := by
  refine test_induction t.1 (fun φ => L φ ≤ L' φ) (by simp [m.apply_zero, n.apply_zero]) (fun _ _ a b c d => ?_)
    fun x hx => ((h x (t.2 hx)).filter_mono (small_mono t.2)).mono fun _ a b => a (b p)
  rw [apply_add m (a.mono t.2) (b.mono t.2), apply_add n (a.mono t.2) (b.mono t.2)]
  exact add_le_add c d

theorem eq_of_nonneg (m : IsMeasureOn L S) (n : IsMeasureOn L' S) (t : TestOn S φ) (h : ∀ ψ, TestOn S ψ → 0 ≤ ψ → L ψ = L' ψ) : L φ = L' φ := by
  have := h _ (t.abs.diff t) (sub_nonneg.2 (le_abs_self φ))
  rwa [apply_sub m t.abs t, apply_sub n t.abs t, h _ t.abs (abs_nonneg φ), sub_right_inj] at this

theorem eq_of_local (m : IsMeasureOn L S) (n : IsMeasureOn L' S) (t : TestOn S φ) (h : ∀ x ∈ S, ∀ᶠ ψ in small S x, L ψ = L' ψ) : L φ = L' φ :=
  eq_of_nonneg m n t fun _ u p => (le_of_local m n u p fun x hx => (h x hx).mono fun _ e _ => e.le).antisymm
    (le_of_local n m u p fun x hx => (h x hx).mono fun _ e _ => e.ge)

theorem nonneg_of_density (m : IsMeasureOn L S) (n : IsMeasureOn L' S) (t : TestOn S φ) (p : 0 ≤ φ)
    (h : ∀ x ∈ S, ∀ ε > 0, ∀ᶠ ψ in small S x, 0 ≤ ψ → -ε * L' ψ ≤ L ψ) : 0 ≤ L φ := by
  have l : Tendsto (fun ε : ℝ => -ε * L' φ) (𝓝[>] 0) (𝓝 0) := (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto l (eventually_nhdsWithin_of_forall fun ε e => le_of_local (measure_const_mul n (-ε)) m t p fun x hx => h x hx ε e)

theorem eq_zero_of_density (m : IsMeasureOn L S) (n : IsMeasureOn L' S) (t : TestOn S φ)
    (h : ∀ x ∈ S, ∀ ε > 0, ∀ᶠ ψ in small S x, 0 ≤ ψ → |L ψ| ≤ ε * L' ψ) : L φ = 0 := by
  refine eq_of_nonneg m .zero t fun ψ u p => ?_
  have a := nonneg_of_density m n u p fun x hx ε e => (h x hx ε e).mono fun _ a b => by linarith [abs_le.1 (a b)]
  have b := nonneg_of_density (measure_const_mul m (-1)) n u p fun x hx ε e => (h x hx ε e).mono fun _ a b => by linarith [abs_le.1 (a b)]
  linarith

def Negligible (S : Set X) (D : X → (X → ℝ) → ℝ) : Prop :=
  ∃ N, IsMeasureOn N S ∧ ∀ x ∈ S, ∀ ε > 0, ∀ᶠ ψ in small S x, 0 ≤ ψ → |D x ψ| ≤ ε * N ψ

variable {D D' : X → (X → ℝ) → ℝ}

theorem Negligible.zero : Negligible S fun _ _ => 0 := ⟨_, .zero, by simp⟩

theorem Negligible.add (a : Negligible S D) (b : Negligible S D') : Negligible S fun x φ => D x φ + D' x φ := by
  obtain ⟨⟨N, m, a⟩, N', n, b⟩ := And.intro a b
  refine ⟨_, m.add n, fun x hx ε e => ?_⟩
  filter_upwards [a x hx ε e, b x hx ε e] with ψ a b p
  linarith [a p, b p, abs_add_le (D x ψ) (D' x ψ)]

theorem Negligible.sum {s : Finset κ} {D : κ → X → (X → ℝ) → ℝ} (m : ∀ i, Negligible S (D i)) : Negligible S fun x φ => ∑ i ∈ s, D i x φ := by
  induction s using Finset.cons_induction with
  | empty => simpa using .zero
  | cons a s _ h => simpa using (m a).add h

theorem Negligible.congr (a : Negligible S D) (e : ∀ x ∈ S, ∀ φ, TestOn S φ → D' x φ = D x φ) : Negligible S D' := by
  obtain ⟨N, m, a⟩ := a
  refine ⟨N, m, fun x hx ε p => ?_⟩
  filter_upwards [a x hx ε p, small_testOn S x] with ψ a t
  rwa [e x hx ψ t]

theorem negligible_freeze (m : IsMeasureOn L S) (k : IsCompact S) (c : ContinuousOn f S) : Negligible S fun x φ => L (φ * f) - f x * L φ := by
  obtain ⟨μ, p, a, b, i, e⟩ := m S subset_rfl k
  refine ⟨fun φ => ∫ x, φ x * |p x| ∂μ, fun _ _ _ => ⟨μ, _, a, b, i.abs, fun _ _ _ => rfl⟩, fun x hx ε e₀ => ?_⟩
  refine small_intro (eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 (c x hx) ε e₀)) fun φ t s n => ?_
  have u := (t.mul c).diff (t.smul (f x))
  obtain ⟨C, hC⟩ := t.1.bounded
  dsimp only
  rw [← apply_smul m t, ← apply_sub m (t.mul c) (t.smul _), e _ u.1 u.2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (G := ℝ) ((i.abs.bdd_mul t.1.measurable.aestronglyMeasurable (.of_forall hC)).const_mul ε) (.of_forall fun y => ?_)
  by_cases z : φ y = 0
  · simp [z]
  have l : |f y - f x| ≤ ε := (s (subset_closure z) (t.2 (subset_closure z))).le
  calc _ = |f y - f x| * (|φ y| * |p y|) := by simp only [← abs_mul, Real.norm_eq_abs]; congr 1; simp; ring
    _ ≤ _ := by grw [l, abs_of_nonneg (n y)]

end QuaternionForms.Walls.Brackets
