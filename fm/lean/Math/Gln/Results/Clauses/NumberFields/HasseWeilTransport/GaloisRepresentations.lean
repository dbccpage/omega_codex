import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Steps
import Gln.Results.Clauses.NumberFields.ReciprocityModels.AdicTransport
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.SerreFactors

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Topology Polynomial

noncomputable section
namespace MainClauses.ArithmeticGeometry.Field.Galois
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)

theorem _root_.MainClauses.ArithmeticGeometry.Field.st_galois : St_galois := fun F _ _ k _ σ => by
  haveI : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  haveI : IsAlgClosure k Qb := ⟨inferInstance, inferInstance⟩
  refine ⟨fun v => ⟨absNorm_plE σ v, natCast_mem_plE σ v⟩, isEquidistributed_comp_plE σ,
    fun θ (t : Along σ θ) ℓ r _ ρ => ⟨fun w m => and_congr Iff.rfl (forall_congr' fun j => imp_congr Iff.rfl ?_), t.law⟩, ?_,
    fun θ (t : Along σ θ) => ⟨fun c => ?_, fun v _ => t.prime (mem_plE σ v), fun ℓ r _ ρ => ⟨t.continuous_iff,
      fun ι w => frequently_equiv (plE σ) fun v => t.forall_primes v fun _ _ p => ?_,
      fun m ρ' => θ.surjective.forall.trans (forall_congr' fun g => ?_), t.hasPolynomial, serre_iff t⟩⟩⟩
  · rw [occurs_comp θ, show tateCharacter F ℓ j ∘ θ = tateCharacter k ℓ j from
      funext fun g => congrArg (fun u : ℤ_[ℓ]ˣ => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u ^ (-j)) (t.cyclotomic g)]
  · obtain ⟨θ, J, h, e⟩ := Model.exists_transport σ
    let c : Qb ≃ₐ[k] AlgebraicClosure k := IsAlgClosure.equiv k Qb (AlgebraicClosure k)
    exact ⟨c.autCongr.trans θ, c.toRingEquiv.trans J, fun a => (congrArg J (c.commutes a)).trans (h a),
      fun g z => (e _ _).trans (congrArg (fun y => J (c (g y))) (c.symm_apply_apply z))⟩
  · obtain ⟨J, h, e⟩ := t
    exact ⟨c.symm.toRingEquiv.trans J, fun a => (congrArg J (c.symm.commutes a)).trans (h a),
      fun g z => (e _ _).trans (congrArg (fun y => J (c.symm (g y))) (c.apply_symm_apply z))⟩
  · rw [absNorm_plE]
    exact p.forall_frobenius _ fun M => ∀ α, M.val.charpoly.IsRoot α → ‖ι α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ w
  · rw [show tateCharacter F ℓ m (θ g) = (ReciprocityAllWeights.LocalGlobalCompatibility.kappa ℓ (g.restrictScalars ℚ))⁻¹ ^ m from
      (congrArg (fun u : ℤ_[ℓ]ˣ => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u ^ (-m)) (t.cyclotomic g)).trans (inv_zpow' _ _).symm]
    rfl

end MainClauses.ArithmeticGeometry.Field.Galois
