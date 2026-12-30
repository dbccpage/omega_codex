import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian MvPolynomial

namespace RadicalIdealBaseChange
variable {k K σ : Type} [Field k] [Field K] [Algebra k K]

theorem exists_sum {B : Set K} (hB : Submodule.span k B = ⊤) (G : MvPolynomial σ K) : ∃ c : K →₀ MvPolynomial σ k,
    ↑c.support ⊆ B ∧ G = c.sum fun b p => C b * map (algebraMap k K) p := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial u a =>
    have ha : a ∈ Submodule.span k (id '' B) := by rw [Set.image_id, hB]; trivial
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 ha
    refine ⟨l.mapRange (monomial u) (map_zero _), (Finset.coe_subset.2 Finsupp.support_mapRange).trans hl, ?_⟩
    rw [Finsupp.sum_mapRange_index (by simp), Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_monomial, C_mul_monomial, Algebra.smul_def, mul_comm, id]
  | add p q hp hq =>
    obtain ⟨c, hc, rfl⟩ := hp
    obtain ⟨e, he, rfl⟩ := hq
    refine ⟨c + e, (Finset.coe_subset.2 Finsupp.support_add).trans ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hc he
    · rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add])]

theorem indep_fixed [IsGalois k K] {s : Finset K} (hs : LinearIndepOn k id (s : Set K)) :
    LinearIndepOn (FixedPoints.subfield Gal(K/k) K) id (s : Set K) := by
  refine linearIndepOn_finset_iff.2 fun f hf b hb => ?_
  have ex (b : K) : ∃ r : k, algebraMap k K r = (f b : K) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (f b : K)).2 fun τ => (f b).2 τ
  choose r hr using ex
  have e (b : K) : r b • id b = f b • id b := by
    rw [Algebra.smul_def, hr, Subfield.smul_def, smul_eq_mul]
  have := linearIndepOn_finset_iff.1 hs r ((Finset.sum_congr rfl fun b _ => e b).trans hf) b hb
  have z : (f b : K) = 0 := by rw [← hr, this, map_zero]
  exact ZeroMemClass.coe_eq_zero.1 z

theorem eq_zero [IsGalois k K] {s : Finset K} (hs : LinearIndepOn k id (s : Set K)) {y : K → K}
    (h : ∀ τ : Gal(K/k), ∑ b ∈ s, y b * τ b = 0) : ∀ b ∈ s, y b = 0 := by
  have li := FixedPoints.linearIndependent_smul_of_linearIndependent Gal(K/k) K (indep_fixed hs)
  refine linearIndepOn_finset_iff.1 li y (funext fun τ => ?_)
  simpa only [Finset.sum_apply, Pi.smul_apply, MulAction.toFun_apply, smul_eq_mul, AlgEquiv.smul_def, Pi.zero_apply]
    using h τ

theorem mem_map [IsGalois k K] [IsAlgClosed K] [Finite σ] {I : Ideal (MvPolynomial σ k)} (hI : I.IsRadical)
    {G : MvPolynomial σ K} (h : ∀ z ∈ zeroLocus K I, eval z G = 0) : G ∈ I.map (map (algebraMap k K)) := by
  obtain ⟨B, -, hB, li⟩ := exists_linearIndependent k (Set.univ : Set K)
  obtain ⟨c, hc, rfl⟩ := exists_sum (hB.trans Submodule.span_univ) G
  refine Ideal.sum_mem _ fun b hb => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hI ?_))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  intro z hz
  refine eq_zero (LinearIndepOn.mono (v := id) (s := B) li hc) (y := fun b => aeval z (c b)) (fun τ => ?_) b hb
  have e (p : MvPolynomial σ k) : aeval (fun i => τ.symm (z i)) p = τ.symm (aeval z p) :=
    (comp_aeval_apply z (τ.symm : K →ₐ[k] K) p).symm
  have := h (fun i => τ.symm (z i)) fun p hp => by rw [e, hz p hp, map_zero]
  rw [Finsupp.sum, map_sum] at this
  rw [← map_zero τ, ← this, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, eval_C, eval_map, ← aeval_def, e, map_mul, AlgEquiv.apply_symm_apply, mul_comm]
end RadicalIdealBaseChange

theorem radical : StRadical := by
  intro m I e G hI
  constructor
  · intro hG z hz
    have : I.map (map (algebraMap ℚ Qbar)) ≤ RingHom.ker (eval₂Hom e z) := by
      refine Ideal.map_le_iff_le_comap.2 fun p hp => ?_
      rw [Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map,
        Subsingleton.elim (e.comp (algebraMap ℚ Qbar)) (algebraMap ℚ ℂ)]
      exact hz p hp
    exact this hG
  · intro h
    refine RadicalIdealBaseChange.mem_map hI fun z hz => e.injective ?_
    have := h (e ∘ z) fun p hp => by
      have := comp_aeval_apply z e.toRatAlgHom p
      rw [hz p hp, map_zero] at this
      exact this.symm
    rw [map_zero, ← this, eval₂_comp]

end AbelianMotives.ClassicalResults₂.SiegelFamily
