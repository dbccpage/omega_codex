import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Products

noncomputable section
namespace QuaternionForms.Walls.Circles
open Finset Function Filter Topology MeasureTheory Variety

variable {B J : Type} [NRing B] [DecidableEq J] {y : Pt B} [y.IsAnchored]

instance (V : Var y) : Nonempty V.X :=
  have : IsProbabilityMeasure (V.Z.gauss y 1) := ⟨gauss_univ (by simp)⟩
  let ⟨x, m⟩ := (show ∀ᵐ x ∂V.Z.gauss y 1, x ∈ V.Z.space y from ae_mem_space).exists
  ⟨x, m⟩

theorem map_finsetSum {α β : Type} (f : α → β) (s : Finset J) (c : J → Multiset α) : (∑ j ∈ s, c j).map f = ∑ j ∈ s, (c j).map f :=
  map_sum (Multiset.mapAddMonoidHom f) c s

variable (y J) in
structure Family : Type 1 where
  V : J → Var y
  c (j) : Multiset (Form (V j).X)
  φ (j) : (V j).X → ℝ
  testsFamily (j) : Tests (V j).H (φ j) (c j)

abbrev Family.Smooth (F : Family J y) (j) (f : (F.V j).X → ℝ) : Prop := SmoothOn (F.V j).H f (tsupport (F.φ j))

structure Part (F : Family J y) (s : Finset J) (P : Var y) (p : ∀ j, P.X → (F.V j).X) (Φ : P.X → ℝ) (C : Multiset (Form P.X)) : Prop where
  dim : P.dim = ∑ j ∈ s, (F.V j).dim
  maps : ∃ π : ∀ j ∈ s, Map (F.V j) P, (∀ j m, p j = π j m) ∧ ∀ j m k n, j ≠ k → (π j m).hom.Indep (π k n).hom
  test : Φ = ∏ j ∈ s, F.φ j ∘ p j
  forms : C = ∑ j ∈ s, (F.c j).map (.comap (p j))
  testsPart : Tests P.H Φ C

variable {F : Family J y} {s s' : Finset J} {P P' Q : Var y}

theorem Part.smooth {p Φ C j f} (h : Part F s P p Φ C) (m : j ∈ s) (a : F.Smooth j f) : SmoothOn P.H (f ∘ p j) (tsupport Φ) := by
  obtain ⟨π, e, -⟩ := h.maps
  rw [h.test, ← mul_prod_erase _ _ m, e j m]
  exact (π j m).left a

variable (F) in
theorem Part.single (j) : ∃ p, Part F {j} (F.V j) p (F.φ j) (F.c j) ∧ p j = id := by
  obtain ⟨p, e⟩ : ∃ p : ∀ k, (F.V j).X → (F.V k).X, p j = id := ⟨update (fun _ _ => Classical.arbitrary _) j id, update_self ..⟩
  refine ⟨p, ⟨by simp, ⟨fun k m => mem_singleton.1 m ▸ ⟨.id _, rfl, rfl⟩, fun k m => ?_,
    fun _ a _ b n => (n ((mem_singleton.1 a).trans (mem_singleton.1 b).symm)).elim⟩, by simp [e], ?_, F.testsFamily j⟩, e⟩
  · obtain rfl := mem_singleton.1 m
    exact e
  · rw [sum_singleton, e]
    exact (Multiset.map_id' _).symm.trans (Multiset.map_congr rfl (by rintro (_ | _) _ <;> rfl))

theorem Part.union {p Φ C p' Φ' C'} {u : Map P Q} {u' : Map P' Q} (h : Part F s P p Φ C) (h' : Part F s' P' p' Φ' C') (d : Disjoint s s')
    (k : IsPair u u') : ∃ q, Part F (s ∪ s') Q q (Φ ∘ u * Φ' ∘ u') (C.map (.comap u) + C'.map (.comap u')) ∧
      (∀ j ∈ s, q j = p j ∘ u) ∧ ∀ j ∈ s', q j = p' j ∘ u' := by
  obtain ⟨q, e, e'⟩ : ∃ q : ∀ j, Q.X → (F.V j).X, (∀ j ∈ s, q j = p j ∘ u) ∧ ∀ j ∈ s', q j = p' j ∘ u' :=
    ⟨fun j => if j ∈ s then p j ∘ u else p' j ∘ u', fun j m => ite_eq_left m, fun j m => ite_eq_right (disjoint_right.1 d m)⟩
  refine ⟨q, ⟨by rw [sum_union d, k.dim, h.dim, h'.dim], ?_, ?_, ?_, k.tests_mul_comp h.testsPart h'.testsPart⟩, e, e'⟩
  · obtain ⟨π, a, b⟩ := h.maps
    obtain ⟨π', a', b'⟩ := h'.maps
    refine ⟨fun j m => if n : j ∈ s then (π j n).trans u else (π' j ((mem_union.1 m).resolve_left n)).trans u', fun j m => ?_, fun j m l n z => ?_⟩ <;>
      dsimp only <;> split_ifs with i
    · rw [e j i, a j i, MapOver.coe_trans]
    · rw [MapOver.coe_trans, ← a', e' j ((mem_union.1 m).resolve_left i)]
    · exact (b _ _ _ _ z).enlarge _
    · exact ((k.indep.restrict _).symm.restrict _).symm
    · exact (k.indep.restrict _).symm.restrict _
    · exact (b' _ _ _ _ z).enlarge _
  · ext x
    simp +contextual [prod_union d, e, e', h.test, h'.test]
  · simp +contextual only [sum_union d, e, e', h.forms, h'.forms, map_finsetSum, map_comap]

theorem Part.empty [HasConst B] : ∃ P p, Part F ∅ P p 1 0 ∧ P.I 1 0 = 1 := by
  obtain ⟨Q, r, h, d, -⟩ := exists_prod (Empty.elim : _ → Var y)
  exact ⟨Q, fun _ _ => Classical.arbitrary _, ⟨d, ⟨fun j m => (notMem_empty j m).elim, by simp, by simp⟩, rfl, rfl,
    tests_zero_iff_isTest.2 (h.isTest (fun j => (r j).point) (φ := 0) nofun).1⟩, h.inter_prod (fun j => (r j).point) (φ := 0) (c := 0) nofun⟩

variable [Fintype J]

variable (F) in
theorem Part.of_isProduct (π : ∀ j, Map (F.V j) P) (h : IsProduct fun j => (π j).hom) :
    Part F univ P (π ·) (∏ j, F.φ j ∘ π j) (∑ j, (F.c j).map (.comap (π j))) := by
  obtain ⟨t, m⟩ := h.isTest (fun j => (π j).point) fun j => (F.testsFamily j).1
  refine ⟨?_, ⟨fun j _ => π j, fun _ _ => rfl, fun _ _ _ _ n => h.indep n⟩, rfl, rfl, t, fun q n x k => ?_⟩
  · refine (Fintype.card_of_bijective (f := fun i : Σ j, (F.V j).ι => (π i.1).hom.line i.2) ⟨?_, by simpa [Surjective] using h.line⟩).symm.trans
      Fintype.card_sigma
    rintro ⟨j, a⟩ ⟨k, b⟩ e
    obtain rfl : j = k := by_contra fun n => (h.indep n).line a b e
    exact congrArg _ ((π j).hom.line.injective e)
  · obtain ⟨j, -, n⟩ := Multiset.mem_sum.1 n
    obtain ⟨q, i, rfl⟩ := Multiset.mem_map.1 n
    exact ((F.testsFamily j).smooth q i _ (m x k j)).comap (π j).pulls

variable (F) in
theorem Part.universal [HasConst B] : ∃ Q r Ψ E, Part F univ Q r Ψ E ∧ ∀ {P p Φ C}, Part F univ P p Φ C →
    ∃ u : Map Q P, P.dim = Q.dim ∧ p = (r · ∘ u) ∧ Φ = Ψ ∘ u ∧ C = E.map (.comap u) := by
  obtain ⟨Q, r, h, d, k⟩ := exists_prod F.V
  refine ⟨Q, _, _, _, .of_isProduct F r h, fun {P p Φ C} h => ?_⟩
  obtain ⟨π, a, b⟩ := h.maps
  obtain ⟨u, e⟩ := k (fun j => π j (mem_univ j)) rfl fun j k => b j _ k _
  obtain rfl : p = fun j => r j ∘ u := funext fun j => (a j _).trans (e j)
  exact ⟨u, h.dim.trans d.symm, rfl, by ext; simp [h.test], by simp only [h.forms, map_finsetSum, map_comap]⟩

end QuaternionForms.Walls.Circles
