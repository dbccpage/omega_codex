import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Label
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent Finset MeasureTheory Filter Topology

variable {R : Type} [OpField R] {T J J' : Type*} [MeasurableSpace T] {S : Set Site} {s : Finset J} {e x y : J → R} {ε : ℝ}

structure IsWeights (S : Set Site) (s : Finset J) (e : J → R) : Prop where
  orth : OrthogonalIdempotents e
  sum : ∑ j ∈ s, e j = 1
  lies (j) : Lies Sᶜ (e j)

theorem IsWeights.mul (h : IsWeights S s e) (l : ∀ j, Lies S (x j)) :
    ∑ j ∈ s, e j * (x j * y j) = (∑ j ∈ s, e j * x j) * ∑ j ∈ s, e j * y j := by
  have c i j : e i * x i * (e j * y j) = e i * e j * (x i * y j) := (Apart.commute ⟨S, l i, h.lies j⟩).mul_mul_mul_comm ..
  simp only [sum_mul_sum, c]
  exact sum_congr rfl fun j m => by rw [sum_eq_single_of_mem j m fun i _ n => by simp [h.orth.ortho n.symm], (h.orth.idem j).eq]

structure IsCells (s : Finset J) (c : T → J) : Prop where
  mem (t) : c t ∈ s
  measurable (j) : MeasurableSet (c ⁻¹' {j})

variable {u : Label R T} {c : T → J}

theorem IsCells.isWeights (h : IsCells s c) (o : ∀ B, Lies Sᶜ (u B)) : IsWeights S s fun j => u (c ⁻¹' {j}) := by
  refine ⟨⟨fun _ => u.idem _, fun i j n => ?_⟩, ?_, fun _ => o _⟩
  · exact (u.mul (h.2 i) (h.2 j)).trans ((congrArg u (by grind)).trans u.empty)
  · rw [u.sum (fun j _ => h.2 j) (Set.pairwiseDisjoint_fiber ..), ← u.univ]; congr 1; ext; simp [h.1]

theorem IsCells.norm_sub_le {s' : Finset J'} {c' : T → J'} {x' : J' → R} (h : IsCells s c) (h' : IsCells s' c') (o : ∀ B, Lies Sᶜ (u B))
    (l : ∀ j, Lies S (x j)) (l' : ∀ j, Lies S (x' j)) (near : ∀ t, ‖x (c t) - x' (c' t)‖ ≤ ε) :
    ‖∑ j ∈ s, u (c ⁻¹' {j}) * x j - ∑ j ∈ s', u (c' ⁻¹' {j}) * x' j‖ ≤ ε := by
  have f (p : J × J') : (fun t => (c t, c' t)) ⁻¹' {p} = c ⁻¹' {p.1} ∩ c' ⁻¹' {p.2} := by grind
  have m p := f p ▸ (h.2 p.1).inter (h'.2 p.2)
  have : ∑ j ∈ s, u (c ⁻¹' {j}) * x j - ∑ j ∈ s', u (c' ⁻¹' {j}) * x' j =
      ∑ p ∈ s ×ˢ s', u ((fun t => (c t, c' t)) ⁻¹' {p}) * (x p.1 - x' p.2) := by
    simp only [f, ← u.mul (h.2 _) (h'.2 _), mul_sub, sum_sub_distrib]
    rw [sum_product, sum_product_right]
    simp only [← sum_mul, ← mul_sum, (h.isWeights o).sum, (h'.isWeights o).sum, mul_one, one_mul]
  rw [this]
  refine (norm_sum_le_of_le _ (n := fun p => u.law.real ((fun t => (c t, c' t)) ⁻¹' {p}) * ε) fun p _ => ?_).trans ?_
  · rw [Apart.rank_mul (Apart.symm ⟨S, (lying R S).sub_mem (l _) (l' _), o _⟩), u.rank (m p)]
    obtain z | ⟨t, rfl⟩ := ((fun t => (c t, c' t)) ⁻¹' {p}).eq_empty_or_nonempty
    exacts [by simp [z], mul_le_mul_of_nonneg_left (near t) measureReal_nonneg]
  · rw [← sum_mul, sum_measureReal_preimage_singleton _ fun p _ => m p, Set.eq_univ_of_forall (s := _ ⁻¹' _) (by simp [h.1, h'.1])]; simp

theorem exists_cells [MetricSpace T] [CompactSpace T] [BorelSpace T] [Nonempty J] {π : J → T} {Δ : Set J} (d : Dense (π '' Δ)) (pos : 0 < ε) :
    ∃ (s : Finset J) (c : T → J), ↑s ⊆ Δ ∧ IsCells s c ∧ ∀ t, dist (π (c t)) t < ε := by
  obtain ⟨s, cover⟩ := isCompact_univ.elim_finite_subcover (fun g : Δ => Metric.ball (π g) ε) (fun _ => Metric.isOpen_ball) fun t _ => by
    simpa using d.exists_dist_lt t pos
  obtain ⟨c, h⟩ : ∃ c : SimpleFunc T J, ∀ t ∈ ⋃ g ∈ s, Metric.ball (π g) ε, c t ∈ Δ ∧ dist t (π (c t)) < ε := by
    clear cover
    classical induction s using Finset.induction with
    | empty => exact ⟨.const _ (Classical.arbitrary J), by simp⟩
    | insert g s _ h =>
      obtain ⟨c, h⟩ := h
      refine ⟨.piecewise (Metric.ball (π g) ε) measurableSet_ball (.const _ g) c, fun t m => ?_⟩
      rw [set_biUnion_insert] at m
      rw [SimpleFunc.piecewise_apply]; split_ifs with k
      exacts [⟨g.2, k⟩, h t (m.resolve_left k)]
  exact ⟨c.range, c, by simpa [Set.range_subset_iff] using fun t => (h t (cover trivial)).1, ⟨c.mem_range_self, c.measurableSet_fiber⟩,
    fun t => dist_comm t _ ▸ (h t (cover trivial)).2⟩

end FormsAsCovers.Labels
