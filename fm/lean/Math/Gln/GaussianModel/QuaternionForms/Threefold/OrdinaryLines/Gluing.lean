import Gln.GaussianModel.QuaternionForms.Walls.Brackets.Main

noncomputable section
namespace QuaternionForms.Walls.Brackets
open Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false

variable {X F : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ENNReal)} [Boxed H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {L L' : (X → ℝ) → F} {U : Set X} {φ ψ f : X → ℝ}

theorem mul_eq_of_one (h : ∀ x ∈ tsupport φ, ψ x = 1) : φ * ψ = φ := (Elem.mul_eq_mul h).trans (mul_one φ)

theorem eq_at {x} (h : φ =ᶠ[boxes H x] ψ) : φ x = ψ x := (h.filter_mono nhds_le_boxes).eq_of_nhds

theorem eq_of_near (m : IsMeasureOn L (tsupport φ)) (n : IsMeasureOn L' (tsupport φ)) (t : IsTest φ)
    (h : ∀ x ∈ tsupport φ, ∃ V ∈ 𝓝 x, ∀ ψ, TestOn (tsupport φ) ψ → tsupport ψ ⊆ V → L ψ = L' ψ) : L φ = L' φ :=
  test_induction t (fun ψ => L ψ = L' ψ) (by rw [m.apply_zero, n.apply_zero])
    (fun _ _ a b p q => by rw [m.apply_add a.1 b.1 a.2 b.2, n.apply_add a.1 b.1 a.2 b.2, p, q]) fun x k => (eventually_small.2 (h x k)).mono fun _ e _ => e

theorem exists_glued [FiniteDimensional ℝ F] [LocallyCompactSpace X] {κ : Type*} {V : κ → Set X} {l : κ → (X → ℝ) → F} (o : ∀ i, IsOpen (V i))
    (m : ∀ i, IsMeasureOn (l i) (V i)) (e : ∀ i j, ∀ x ∈ V i ∩ V j, ∃ W ∈ 𝓝 x, ∀ φ, TestOn W φ → l i φ = l j φ) :
    ∃ L, IsMeasureOn L (⋃ i, V i) ∧ ∀ i φ, TestOn (V i) φ → L φ = l i φ := by
  have ex (K : Set X) (k : IsCompact K) (s : K ⊆ ⋃ i, V i) : ∃ L, IsMeasureOn L univ ∧ ∀ i φ, TestOn (V i) φ → tsupport φ ⊆ K → L φ = l i φ := by
    obtain ⟨t, s⟩ := k.elim_finite_subcover V o s
    obtain ⟨ρ, sub, one, -, c⟩ := exists_continuous_sum_one_of_isOpen_isCompact (s := fun a => V (t.equivFin.symm a)) (fun _ => o _) k
      (s.trans (iUnion₂_subset fun i m => subset_iUnion_of_subset (t.equivFin ⟨i, m⟩) (by simp)))
    refine ⟨∑ a, fun φ => l (t.equivFin.symm a) (ρ a * φ), Finset.sum_induction _ (IsMeasureOn · univ) (fun _ _ => .add) .zero fun a _ =>
      (m _).map continuous_id (.of_continuous (ρ a).2 (c a)) (sub a), fun i φ u s => ?_⟩
    have w a : TestOn (V i) (φ * ρ a) := u.mul (ρ a).2.continuousOn
    nth_rw 2 [← mul_eq_of_one fun x m => one (s m)]
    rw [Finset.sum_apply, Finset.mul_sum, (m i).apply_sum fun a _ => ⟨(w a).1, (w a).2⟩]
    refine Finset.sum_congr rfl fun a _ => ?_
    have s := (tsupport_mul_subset_right (f := φ)).trans (sub a)
    rw [mul_comm]
    exact eq_of_near ((m _).mono s) ((m i).mono (w a).2) (w a).1 fun x k => (e _ i x ⟨s k, (w a).2 k⟩).imp fun _ => .imp id fun h _ t s => h _ ⟨t.1, s⟩
  choose! L M h using ex
  refine ⟨fun φ => L (tsupport φ) φ, fun K s k => ?_, fun i φ t => h _ t.1.compact (subset_iUnion_of_subset i t.2) i φ t subset_rfl⟩
  obtain ⟨μ, p, a, b, c, d⟩ := M K k s K (subset_univ _) k
  refine ⟨μ, p, a, b, c, fun φ t u => .trans ?_ (d φ t u)⟩
  refine eq_of_near (L := L (tsupport φ)) ((M _ t.compact (u.trans s)).mono (subset_univ _)) ((M K k s).mono (subset_univ _)) t fun x m => ?_
  obtain ⟨i, m⟩ := mem_iUnion.1 (s (u m))
  exact ⟨_, (o i).mem_nhds m, fun ψ w l => by rw [h _ t.compact (u.trans s) i ψ ⟨w.1, l⟩ w.2, h K k s i ψ ⟨w.1, l⟩ (w.2.trans u)]⟩

theorem eq_of_support [CompleteSpace F] [LocallyCompactSpace X] (m : IsMeasureOn L U) (o : IsOpen U) (t : TestOn U φ) (u : TestOn U ψ)
    (h : ∀ x ∈ U, φ x ≠ ψ x → ∃ V ∈ 𝓝 x, ∀ χ, TestOn U χ → tsupport χ ⊆ V → L χ = 0) : L φ = L ψ := by
  obtain ⟨K, k, big, s⟩ := exists_compact_between (IsCompact.union t.1.compact u.1.compact) o (union_subset t.2 u.2)
  obtain ⟨μ, p, _, _, i, e⟩ := m K s k
  have z := Elem.ae_eq_zero i (U := interior K ∩ {x | ∃ V ∈ 𝓝 x, ∀ χ, TestOn U χ → tsupport χ ⊆ V → L χ = 0})
    (isOpen_interior.inter (isOpen_iff_eventually.2 fun x ⟨V, a, b⟩ => (eventually_mem_nhds_iff.2 a).mono fun _ a => ⟨V, a, b⟩)) fun χ c k _ l => by
      have sub : tsupport χ ⊆ K := fun x m => interior_subset (l m).1
      rw [← e χ (.of_continuous c k) sub]
      exact eq_of_near (m.mono (sub.trans s)) .zero (.of_continuous c k) fun x m => (l m).2.imp fun _ => .imp id fun h _ t => h _ (t.mono (sub.trans s))
  rw [e φ t.1 fun x m => interior_subset (big (.inl m)), e ψ u.1 fun x m => interior_subset (big (.inr m))]
  refine integral_congr_ae (z.mono fun x z => ?_)
  by_cases n : φ x = ψ x
  · simp only [n]
  have : x ∈ interior K := big (by_contra fun k => n <| by
    rw [image_eq_zero_of_notMem_tsupport (not_or.1 k).1, image_eq_zero_of_notMem_tsupport (not_or.1 k).2])
  simp only [z ⟨this, h x (s (interior_subset this)) n⟩, smul_zero]

variable (H) in
structure IsAdditive (A : (φ f : X → ℝ) → F) (U : Set X) : Prop where
  measure (f : X → ℝ) : IsMeasureOn (A · f) {x ∈ U | SmoothAt H f x}
  sum {κ : Type} [Fintype κ] {φ f : X → ℝ} (h : κ → X → ℝ) : TestOn U φ → (∀ a, SmoothOn H (h a) (tsupport φ)) →
    (∀ x ∈ tsupport φ, f =ᶠ[boxes H x] fun y => ∑ a, h a y) → A φ f = ∑ a, A φ (h a)

namespace IsAdditive
variable {A : (φ f : X → ℝ) → F} (a : IsAdditive H A U)
include a

theorem zero (t : TestOn U φ) (h : ∀ x ∈ tsupport φ, f =ᶠ[boxes H x] 0) : A φ f = 0 := a.sum (κ := Empty) nofun t nofun h

theorem parts (m : IsMeasureOn L U) (k : Carries H φ f) (s : tsupport φ ⊆ U)
    (h : ∀ x ∈ U, ∃ V ∈ boxes H x, ∀ φ f, Carries H φ f → tsupport φ ⊆ U ∩ V → A φ f = L f) : A φ f = L f := by
  choose! V box h using h
  obtain ⟨t, χ, b, one⟩ := exists_partition k.compact fun x m => isRegion_interior x (box x (s m))
  have S (i : t) : SmoothOn H (f * χ i) (tsupport φ) := fun x m => (k.smooth x m).mul ((b i i.2).2.smooth x)
  have T (i : t) := ((testOn_carries k).mono s).mul_test (b i i.2).2.isTest
  have e x (m : x ∈ tsupport φ) : f =ᶠ[boxes H x] fun y => ∑ i : t, (f * χ i) y := (one x m).mono fun y e => by
    simp only [Pi.mul_apply, ← Finset.mul_sum, t.sum_coe_sort (χ · y), e, mul_one]
  rw [a.sum _ ⟨k.1, s⟩ S e]
  nth_rw 2 [← mul_eq_of_one (φ := f) (ψ := ∑ i ∈ t, χ i) fun x m => by simpa using mem_of_mem_boxes (one x (k.tsupport_subset m))]
  rw [← t.sum_coe_sort, Finset.mul_sum, m.apply_sum fun i _ => ⟨(T i).1, (T i).2⟩]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨K, sub, c, r, l⟩ := (b i i.2).2.compact
  obtain ⟨ρ, bump, one⟩ := exists_bump c sub
  have z {x} (n : x ∉ K) : f * χ i =ᶠ[boxes H x] 0 := mem_of_superset (r x n) fun y n => by simp [image_eq_zero_of_notMem_tsupport (mt (@l y) n)]
  have u := (testOn_self k.1).mul_test bump.isTest
  have w := (testOn_self k.1).diff u
  rw [← h i (s (b i i.2).1) (φ * ρ) _ ⟨u.1, fun x m => S i x (u.2 m), fun {x} n => ?_⟩
    (subset_inter (u.2.trans s) (tsupport_mul_subset_right.trans bump.tsupport_subset))]
  · nth_rw 1 [← add_sub_cancel (φ * ρ) φ]
    rw [((a.measure _).mono fun x m => ⟨s m, S i x m⟩).apply_add u.1 w.1 u.2 w.2, a.zero (w.mono s) fun x m => z fun n => ?_, add_zero]
    exact notMem_tsupport_iff_eventuallyEq.2 (nhds_le_boxes ((one x n).mono fun y e => by simp [e])) m
  by_cases m : x ∈ K
  · exact (k.zero (by simpa [show ρ x = 1 from eq_at (one x m)] using n)).mono fun y e => by simp [e]
  · exact z m

theorem parts_support [CompleteSpace F] (m : IsMeasureOn L U) (o : IsRegion H U) (h : ∀ φ f, Carries H φ f → tsupport φ ⊆ U → A φ f = L f)
    (t : TestOn U φ) (s : SmoothOn H f U) (z : ∀ x ∈ U, φ x ≠ 1 → ¬f =ᶠ[boxes H x] 0 →
      ∃ V ∈ 𝓝 x, ∀ ψ, TestOn U ψ → tsupport ψ ⊆ V → L ψ = 0 ∧ ∀ f, SmoothOn H f (tsupport ψ) → A ψ f = 0) : A φ f = L (φ * f) := by
  have := Boxed.locallyCompact H
  obtain ⟨χ, b, one⟩ := exists_bump t.1.compact fun x m => o x (t.2 m)
  have S : SmoothOn H (χ * f) U := fun x m => (b.smooth x).mul (s x m)
  have u := TestOn.mul ⟨b.isTest, b.tsupport_subset⟩ (continuousOn s)
  obtain ⟨ρ, c, k⟩ := exists_carries u.1.compact (fun x m => S x (u.2 m)) fun x m => o x (u.2 m)
  rw [a.sum (fun _ : Unit => χ * f) t (fun _ x m => S x (t.2 m)) fun x m => (one x m).mono fun y e => by simp [e], Fintype.sum_unique]
  have e {x} (n : φ x = 1) : χ =ᶠ[boxes H x] 1 := one x (subset_tsupport _ (by simp [n]))
  refine (eq_of_support ((a.measure _).mono fun x m => ⟨m, S x m⟩) o.isOpen t ⟨k.1, c.tsupport_subset⟩ fun x m n => ?_).trans
    ((h _ _ k c.tsupport_subset).trans (eq_of_support m o.isOpen u (t.mul (continuousOn s)) fun x m n => ?_))
  · by_cases w : χ * f =ᶠ[boxes H x] 0
    · exact ⟨_, nhds_le_boxes (isRegion_interior x w), fun ψ => a.zero⟩
    obtain ⟨V, v, z⟩ := z x m (not_not.1 (mt k.zero w) ▸ n) fun e => w (e.mono fun y e => by simp [e])
    exact ⟨V, v, fun ψ t l => (z ψ t l).2 _ fun x m => S x (t.2 m)⟩
  obtain ⟨V, v, z⟩ := z x m (fun w => n (by simp [w, show χ x = 1 from eq_at (e w)]))
    fun w => n (by simp [show f x = 0 from eq_at w])
  exact ⟨V, v, fun ψ t l => (z ψ t l).1⟩

end IsAdditive
end QuaternionForms.Walls.Brackets
