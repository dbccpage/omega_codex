import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.RayRelation
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SphericalDiscriminantGeneration
open SphericalHeckeProperties HeckeFiniteGenerationBernstein IdealizerQuotientRelation EichlerShimuraIwahori.IwahoriHeckeStatements

theorem q_unit {K : Type} [Field K] (ld : DiscretelyValuedFieldData K) : IsUnit (ld.q : ℚ) := by
  obtain ⟨r, ⟨hr, -⟩, -⟩ := ld.rep_uniq 0 ld.O.zero_mem
  refine isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 ?_)
  rw [← ld.rep_card]
  exact Finset.card_ne_zero.2 ⟨r, hr⟩

theorem idx_unit (q m : ℕ) : IsUnit ((∏ i ∈ Finset.range m, ∑ k ∈ Finset.range (i + 1), q ^ k : ℕ) : ℚ) := by
  refine isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ h => ?_))
  have := (Finset.sum_eq_zero_iff.1 h) 0 (by simp)
  simp at this

theorem offDiag_eq (N : ℕ) : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2) = Finset.univ.offDiag := by
  ext p; simp [Finset.mem_offDiag]

theorem eK_eq_finsum_single {L : Fld} [NumberField L] {v : Pl L} {N : ℕ} :
    elt (fun g : GLv (Fin N) v => open Classical in if g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) then (1 : ℚ) else 0) =
      ∑ᶠ x ∈ {x : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N | x.out ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)}, MonoidAlgebra.single x.out (1 : ℚ) := by
  unfold elt
  rw [finsum_mem_def]
  congr 1; funext x
  by_cases h : x.out ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) <;> simp [Set.indicator, h]

end SphericalDiscriminantGeneration

open SphericalHeckeProperties HeckeFiniteGenerationBernstein IdealizerQuotientRelation SphericalDiscriminantGeneration EichlerShimuraIwahori.IwahoriHeckeStatements in
set_option maxHeartbeats 800000 in
theorem twistedDiscriminantPowMemSphericalIdeal_holds (hR : IdealizerIwahoriHeckeModule) (hS : EichlerShimuraIwahori.IwahoriHeckeStatements.IwahoriHeckeSphericalGeneration) : SphericalHeckeProperties.TwistedDiscriminantPowMemSphericalIdeal := by
  intro L _ v N a ha
  obtain ⟨ld, hI, hK, hq, R, hf, ⟨hKm, hKr⟩, hth⟩ := hR L v N a ha
  obtain ⟨Nn, hN⟩ := hS (Fv L v) ld N ℚ (IwahoriHeckeQuotientModule L v N) R (q_unit ld) (idx_unit ld.q N)
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 (hN (mk 1))
  choose f x' hfG hfe using fun i => (g i).2
  choose y' hy' using fun i => Submodule.Quotient.mk_surjective (levelIdealInIdealizer L v N) (x' i)
  have e1 : elt (fun g : GLv (Fin N) v => open Classical in if g ∈ integralGL₂ ld N then (1 : ℚ) else 0) =
      ∑ᶠ x ∈ {x : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N | x.out ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)}, MonoidAlgebra.single x.out (1 : ℚ) := by
    rw [← eK_eq_finsum_single]; congr 1; funext g; rw [hK]
  rw [e1] at hKm hKr
  generalize (∑ᶠ x ∈ {x : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N | x.out ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)}, MonoidAlgebra.single x.out (1 : ℚ)) = eK at hKm hKr ⊢
  have m1 : ∀ i, eK * (y' i : MonoidAlgebra ℚ (GLv (Fin N) v)) ∈ (lev L v N).hecke := fun i => mul_mem hKm (y' i).2
  have m2 : ∀ i, elt (f i) * (eK * (y' i : MonoidAlgebra ℚ (GLv (Fin N) v))) ∈ (lev L v N).hecke :=
    fun i => mul_mem (hf _ (hfG i)).1 (m1 i)
  have hgi : ∀ i, ((g i : IwahoriHeckeQuotientModule L v N)) = mk ⟨_, m2 i⟩ := fun i => by
    rw [hfe i, ← hy' i, hKr (y' i) ⟨_, m1 i⟩ rfl]
    exact (hf _ (hfG i)).2 _ _ rfl
  refine ⟨n, fun i => c i • elt (f i), fun i => (y' i : MonoidAlgebra ℚ (GLv (Fin N) v)), Nn,
    fun k => ⟨Subalgebra.smul_mem _ (hf _ (hfG k)).1 _, (y' k).2⟩, ?_⟩
  have hrel : Rel a (((Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).toList.map fun p =>
      thM ld R p.1 - (ld.q : ℚ) • thM ld R p.2).prod ^ Nn)
      ((((Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).toList.map fun p =>
      (MvPolynomial.X (Sum.inl p.1) : MvPolynomial (Fin N ⊕ Fin N) ℚ) -
        (Ideal.absNorm v.asIdeal : ℚ) • (MvPolynomial.X (Sum.inl p.2) : MvPolynomial (Fin N ⊕ Fin N) ℚ)).prod) ^ Nn) := by
    refine rel_pow (rel_list (fun p : Fin N × Fin N => thM ld R p.1 - (ld.q : ℚ) • thM ld R p.2)
      (fun p : Fin N × Fin N => (MvPolynomial.X (Sum.inl p.1) : MvPolynomial (Fin N ⊕ Fin N) ℚ) -
        (Ideal.absNorm v.asIdeal : ℚ) • (MvPolynomial.X (Sum.inl p.2) : MvPolynomial (Fin N ⊕ Fin N) ℚ)) _
      fun p _ => ?_) Nn
    have h1 : Rel a (thM ld R p.1) (MvPolynomial.X (Sum.inl p.1)) := rel_of_eq (hth p.1)
    have h2 : Rel a (thM ld R p.2) (MvPolynomial.X (Sum.inl p.2)) := rel_of_eq (hth p.2)
    have h3 := rel_sub h1 (rel_smul (Ideal.absNorm v.asIdeal : ℚ) h2)
    rw [hq]
    exact h3
  rw [Finset.prod_map_toList] at hrel
  have key := rel_app hrel 1
  rw [← hg] at key
  have hsum : (∑ i, c i • (g i : IwahoriHeckeQuotientModule L v N)) =
      mk (∑ i, c i • (⟨_, m2 i⟩ : (lev L v N).hecke)) := by
    simp only [hgi]
    change ∑ i, c i • (levelIdealInIdealizer L v N).mkQ _ = (levelIdealInIdealizer L v N).mkQ _
    rw [map_sum]
    simp only [map_smul]
  rw [hsum, mk_eq] at key
  have := (lev L v N).ideal.neg_mem key
  rw [neg_sub] at this
  convert this using 2
  · simp only [pm, OneMemClass.coe_one, mul_one, offDiag_eq]
  · refine ((map_sum (lev L v N).hecke.val _ _).trans (Finset.sum_congr rfl fun i _ => ?_)).symm
    rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
    rfl
end Classicality
end
end
section

end
