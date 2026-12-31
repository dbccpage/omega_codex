import Gln.GaussianModel.QuaternionForms.Walls.Brackets.BorelCombinations

namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory Brackets
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {X X' : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ℝ≥0∞)} [Boxed H]
  [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] {H' : Set (X' → ℝ≥0∞)} [Boxed H']
  {I : (X → ℝ) → Multiset (Form X) → ℝ} {φ : X → ℝ} {c : Multiset (Form X)}

theorem Brackets.isCurrent_map (C : IsCurrent H I) {π : X → X'} (p : Pulls π H H') (t : ∀ ψ, IsTest ψ → Tests H (φ * ψ ∘ π) c) :
    IsCurrent H' fun ψ c' => I (φ * ψ ∘ π) (c'.map (.comap π) + c) := by
  have s {ψ : X' → ℝ} {x} (i : x ∈ tsupport (φ * ψ ∘ π)) : π x ∈ tsupport ψ :=
    p.continuous.closure_preimage_subset (Function.support ψ) (tsupport_mul_subset_right i)
  have T {ψ c'} (u : Tests H' ψ c') : Tests H (φ * ψ ∘ π) (c'.map (.comap π) + c) :=
    tests_add_iff.2 ⟨⟨(t ψ u.1).1, Multiset.forall_mem_map_iff.2 fun q m x i => (u.smooth q m _ (s i)).comap p⟩, t ψ u.1⟩
  refine ⟨fun c' => measure_of_compact fun K a k => ?_, fun u => ?_, fun u a => ?_, fun {κ _ _ ψ c' f h Φ} u a D e => ?_⟩
  · have u := testOn_indicator k
    have u := T (c' := c') ⟨u.1, fun q m x i => a (u.2 i) q m⟩
    refine ⟨_, ((C.measure _).map p.continuous u.1 fun x i q m => u.smooth q m x i).mono (subset_univ _), fun ψ v => ?_⟩
    rw [mul_assoc, ← Pi.mul_comp, mul_comm _ ψ, mul_indicator v.2]
  · have u := T u
    simp only [Multiset.map_cons, Multiset.cons_add] at u ⊢
    exact C.mul_comm u
  · simpa using C.hess_affine (T u) fun x i => p.affineAt (a _ (s i))
  · have := C.chain (f := f ∘ π) (T u) (fun j x i => p.smoothAt (a j _ (s i))) D fun x i => (e _ (s i)).comp_tendsto (p.tendsto x)
    simp only [Multiset.map_cons, Multiset.cons_add, Pi.mul_apply, mul_assoc] at this ⊢
    exact ⟨fun g G => this.1 _ fun x i => p.smoothAt (G _ (s i)), this.2⟩

theorem IsCurrent.map (C : IsCurrent H I) {π : X → X'} (p : Pulls π H H') (t : Tests H φ c) :
    IsCurrent H' fun ψ c' => I (φ * ψ ∘ π) (c'.map (.comap π) + c) :=
  isCurrent_map C p fun _ u => u.bounded.elim fun _ l =>
    TestOn.tests_of_testOn_tsupport ⟨t.1.mul_bounded (u.1.comp p.continuous.measurable) fun _ _ => l _, tsupport_mul_subset_left⟩ t

theorem IsCurrent.map_proper (C : IsCurrent H I) {π : X → X'} (p : Pulls π H H') (k : IsProperMap π) :
    IsCurrent H' fun ψ c' => I (ψ ∘ π) (c'.map (.comap π)) := by
  simpa only [one_mul, add_zero] using isCurrent_map (φ := 1) (c := 0) C p fun ψ u => by simpa using u.comp k

theorem IsCurrent.const_mul (C : IsCurrent H I) (r : ℝ) : IsCurrent H fun ψ c => r * I ψ c where
  measure c := measure_const_mul (C.measure c) r
  mul_comm t := by rw [C.mul_comm t]
  hess_affine t a := by rw [C.hess_affine t a, mul_zero]
  chain t a D e := ⟨fun g G => by rw [(C.chain t a D e).1 g G, Finset.mul_sum], by simp only [(C.chain t a D e).2, _root_.mul_add, Finset.mul_sum]⟩

end QuaternionForms.Walls
