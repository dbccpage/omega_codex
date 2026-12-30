import Mathlib

noncomputable section
namespace Weights.Field
open Filter Topology IntermediateField

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem dense_algebraic : Dense {y : PadicAlgCl ℓ | IsAlgebraic ℚ y} := by
  refine Metric.dense_iff.2 fun x r hr => ?_
  have hx : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  set n := (minpoly ℚ_[ℓ] x).natDegree with hn
  have ε0 : 0 < (r / max ‖x‖ 1) ^ n / (n + 1) := by positivity
  obtain ⟨g, hg, deg, close⟩ := Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
    (K := ℚ) (Padic.denseRange_ratCast ℓ) (minpoly.monic hx) ε0
  obtain ⟨y, hy, lt⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt ε0 (minpoly.aeval ℚ_[ℓ] x)
    (minpoly.monic hx) (hg.map (algebraMap ℚ ℚ_[ℓ])) (by rw [Polynomial.natDegree_map, deg]) close (IsAlgClosed.splits _)
  rw [← hn, mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) (minpoly.natDegree_pos hx).ne',
    div_mul_cancel₀ _ (by positivity)] at lt
  refine ⟨y, mem_ball_iff_norm'.2 lt, g, hg.ne_zero, ?_⟩
  rw [← Polynomial.aeval_map_algebraMap ℚ_[ℓ]]
  exact (Polynomial.mem_aroots.1 hy).2

theorem exists_algebraic_generator (x : PadicAlgCl ℓ) : ∃ y : PadicAlgCl ℓ, IsAlgebraic ℚ y ∧ x ∈ ℚ_[ℓ]⟮y⟯ := by
  have hx : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  have : ∀ᶠ y in 𝓝 x, ∀ x' ∈ (minpoly ℚ_[ℓ] x).rootSet (PadicAlgCl ℓ), x ≠ x' → ‖x - y‖ < ‖x - x'‖ :=
    (Polynomial.rootSet_finite _ _).eventually_all.2 fun x' _ => eventually_imp_distrib_left.2 fun ne =>
      mem_of_superset (Metric.ball_mem_nhds x (norm_sub_pos_iff.2 ne)) fun y => mem_ball_iff_norm'.1
  obtain ⟨y, hy, h⟩ := dense_algebraic.inter_nhds_nonempty this
  exact ⟨y, hy, IsKrasner.krasner (Algebra.IsSeparable.isSeparable _ x) (IsAlgClosed.splits _)
    (Algebra.IsIntegral.isIntegral y) fun x' c => h x' ((isConjRoot_iff_mem_minpoly_rootSet hx).1 c)⟩

theorem exists_larger {I : Type} [Finite I] (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E]
    (f : I → PadicAlgCl ℓ) :
    ∃ E' : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E' ∧ E ≤ E' ∧ ∀ i, f i ∈ E' :=
  have := finiteDimensional_adjoin (K := ℚ_[ℓ]) (S := Set.range f) fun x _ => Algebra.IsIntegral.isIntegral x
  ⟨E ⊔ adjoin ℚ_[ℓ] (Set.range f), inferInstance, le_sup_left,
    fun i => le_sup_right (a := E) (subset_adjoin _ _ ⟨i, rfl⟩)⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem exists_entries {I : Type} [Fintype I] [DecidableEq I] (A : G →* Matrix I I (PadicAlgCl ℓ))
    (h : ∀ i j, Continuous fun g => A g i j) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧ ∀ g i j, A g i j ∈ E := by
  have := (Algebraic.countable ℚ (PadicAlgCl ℓ)).to_subtype
  let E (y : I × I → {y : PadicAlgCl ℓ | IsAlgebraic ℚ y}) := adjoin ℚ_[ℓ] (Set.range fun i => (y i).val)
  have fin (y) : FiniteDimensional ℚ_[ℓ] (E y) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨y, hy⟩ := nonempty_interior_of_iUnion_of_closed (f := fun y => ⋂ i : I × I, {g | A g i.1 i.2 ∈ E y})
    (fun y => isClosed_iInter fun i =>
      have : FiniteDimensional ℚ_[ℓ] (Subalgebra.toSubmodule (E y).toSubalgebra) := fin y
      (Subalgebra.toSubmodule (E y).toSubalgebra).closed_of_finiteDimensional.preimage (h _ _))
    (Set.iUnion_eq_univ_iff.2 fun g => by
      choose y h1 h2 using fun i : I × I => exists_algebraic_generator (A g i.1 i.2)
      exact ⟨fun i => ⟨y i, h1 i⟩, Set.mem_iInter.2 fun i =>
        adjoin.mono _ _ _ (Set.singleton_subset_iff.2 (Set.mem_range_self i)) (h2 i)⟩)
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates isCompact_univ hy
  obtain ⟨E', fin', le, mem⟩ := exists_larger (E y) fun x : t × I × I => A x.1.val⁻¹ x.2.1 x.2.2
  refine ⟨E', fin', fun g i j => ?_⟩
  obtain ⟨a, ha, hg⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ g))
  rw [← inv_mul_cancel_left a g, map_mul, Matrix.mul_apply]
  exact sum_mem fun m _ => mul_mem (mem (⟨a, ha⟩, i, m)) (le (Set.mem_iInter.1 hg (m, j)))

end Weights.Field
