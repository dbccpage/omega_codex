import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open Polynomial Filter Topology IntermediateField

namespace CDescent
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem dense_algebraic : Dense {y : PadicAlgCl ℓ | IsAlgebraic ℚ y} := by
  refine fun x => Metric.mem_closure_iff.2 fun δ hδ => ?_
  have hx : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  have hd := (minpoly.natDegree_pos hx).ne'
  have hε : 0 < (δ / max ‖x‖ 1) ^ (minpoly ℚ_[ℓ] x).natDegree / ((minpoly ℚ_[ℓ] x).natDegree + 1) := by positivity
  obtain ⟨g, hg, hdeg, hc⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ)
    (Padic.denseRange_ratCast ℓ) (minpoly.monic hx) hε
  obtain ⟨y, hy, hxy⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε (minpoly.aeval ℚ_[ℓ] x) (minpoly.monic hx)
    (hg.map _) ((g.natDegree_map _).trans hdeg.symm) hc (IsAlgClosed.splits _)
  refine ⟨y, ⟨g, hg.ne_zero, (aeval_map_algebraMap ℚ_[ℓ] y g).symm.trans (mem_aroots.1 hy).2⟩, ?_⟩
  rwa [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) hd, div_mul_cancel₀ _ (by positivity),
    ← dist_eq_norm] at hxy

theorem eventually_mem_adjoin (x : PadicAlgCl ℓ) : ∀ᶠ y in 𝓝 x, x ∈ ℚ_[ℓ]⟮y⟯ := by
  have hx : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ (minpoly ℚ_[ℓ] x).rootSet (PadicAlgCl ℓ), x ≠ z → ‖x - y‖ < ‖x - z‖ := by
    refine (rootSet_finite _ _).eventually_all.2 fun z _ => eventually_imp_distrib_left.2 fun hz => ?_
    filter_upwards [Metric.ball_mem_nhds x (norm_sub_pos_iff.2 hz)] with y hy using mem_ball_iff_norm'.1 hy
  filter_upwards [h] with y hy
  exact IsKrasner.krasner (minpoly.irreducible hx).separable (IsAlgClosed.splits _) (Algebra.IsIntegral.isIntegral y)
    fun z hz => hy z ((isConjRoot_iff_mem_minpoly_rootSet hx).1 hz)

theorem exists_restrictScalars (k L : Type) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] (n : ℕ) :
    ∃ (r : ℕ) (φ : Mat n L →ₐ[k] Mat r k), ∀ A, (φ A).trace = Algebra.trace k L A.trace := by
  let b := Module.finBasis k L
  refine ⟨_, ((Matrix.compAlgEquiv _ _ k k).trans (Matrix.reindexAlgEquiv k k finProdFinEquiv)).toAlgHom.comp
    (Algebra.leftMulMatrix b).mapMatrix, fun A => ?_⟩
  simp only [Matrix.trace, map_sum]
  simp only [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
  rfl

end CDescent

theorem countable : St_countable := by
  classical
  intro ℓ _
  let A := {y : PadicAlgCl ℓ | IsAlgebraic ℚ y}
  have : Countable A := (Algebraic.countable ℚ (PadicAlgCl ℓ)).to_subtype
  obtain ⟨t, ht⟩ := exists_surjective_nat (Finset A)
  have h (x : PadicAlgCl ℓ) : ∃ y : A, x ∈ ℚ_[ℓ]⟮y.1⟯ := by
    obtain ⟨y, hy, hxy⟩ := CDescent.dense_algebraic.inter_nhds_nonempty (CDescent.eventually_mem_adjoin x)
    exact ⟨⟨y, hy⟩, hxy⟩
  choose y hy using h
  refine ⟨fun i => adjoin ℚ_[ℓ] (Subtype.val '' (t i : Set A)),
    fun i => finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun s => ?_⟩
  obtain ⟨i, hi⟩ := ht (s.image y)
  refine ⟨i, fun x hx => adjoin_simple_le_iff.2 (subset_adjoin _ _ ?_) (hy x)⟩
  rw [hi]
  exact ⟨y x, Finset.mem_image_of_mem y hx, rfl⟩

theorem entries : St_entries := by
  classical
  intro G _ _ _ _ _ ℓ n _ ρ
  obtain ⟨M, hM, hs⟩ := countable ℓ
  have hfin (t : Finset G) : ∃ a, ∀ g ∈ t, ∀ i j, ρ g i j ∈ M a := by
    obtain ⟨a, ha⟩ := hs (Finset.univ.image fun p : t × Fin n × Fin n => ρ p.1 p.2.1 p.2.2)
    exact ⟨a, fun g hg i j => ha _ (Finset.mem_image.2 ⟨(⟨g, hg⟩, i, j), Finset.mem_univ _, rfl⟩)⟩
  have hcl (a) : IsClosed {g | ∀ i j, ρ g i j ∈ M a} := by
    have : FiniteDimensional ℚ_[ℓ] (M a).toSubalgebra.toSubmodule := hM a
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      (M a).toSubalgebra.toSubmodule.closed_of_finiteDimensional.preimage ((map_continuous ρ).matrix_elem i j)
  obtain ⟨a, ha⟩ := nonempty_interior_of_iUnion_of_closed hcl
    (Set.iUnion_eq_univ_iff.2 fun g => (hfin {g}).imp fun _ h => h g (Finset.mem_singleton_self g))
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates isCompact_univ ha
  obtain ⟨b, hb⟩ := hfin (t.image (·⁻¹))
  refine ⟨M b ⊔ M a, inferInstance, fun g i j => ?_⟩
  obtain ⟨h, hh, hg⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ g))
  rw [← inv_mul_cancel_left h g, map_mul, Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (le_sup_left (a := M b) (hb _ (Finset.mem_image_of_mem _ hh) i k))
    (le_sup_right (b := M a) (hg k j))

theorem restriction : St_restriction := by
  intro G _ _ ℓ n _ ρ M _ hM
  let f (g : G) : Mat n M := .of fun i j => ⟨ρ g i j, hM g i j⟩
  have hf (g) : M.val.mapMatrix (f g) = ρ g := rfl
  have hinj : Function.Injective (M.val.mapMatrix (m := Fin n)) := Matrix.map_injective Subtype.val_injective
  have hone (g) (h : ρ g = 1) : f g = 1 := hinj (by rw [hf, h, map_one])
  have hmul (g h) : f (g * h) = f g * f h := hinj (by simp only [map_mul, hf])
  have hc : Continuous f := continuous_matrix fun i j => ((map_continuous ρ).matrix_elem i j).subtype_mk _
  obtain ⟨r, φ, hφ⟩ := CDescent.exists_restrictScalars ℚ_[ℓ] M n
  refine ⟨r, Module.finrank ℚ_[ℓ] M, ⟨φ.toMonoidHom.comp ⟨⟨f, hone 1 (map_one ρ)⟩, hmul⟩,
    φ.toLinearMap.continuous_of_finiteDimensional.comp hc⟩, Module.finrank_pos, fun g h => ?_, fun g a h => ?_⟩
  · change φ (f g) = 1
    rw [hone g h, map_one]
  · have ha : (f g).trace = algebraMap ℚ_[ℓ] M a := by
      rw [map_intCast]
      exact Subtype.ext ((AddMonoidHom.map_trace M.val (f g)).trans h)
    change (φ (f g)).trace = _
    rw [hφ, ha, Algebra.trace_algebraMap, nsmul_eq_mul]

end MainClauses.IntegralRep
