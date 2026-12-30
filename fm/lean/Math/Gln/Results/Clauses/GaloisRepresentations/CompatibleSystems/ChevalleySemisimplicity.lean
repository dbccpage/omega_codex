import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.KroneckerProduct
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Main

set_option autoImplicit false

open Matrix Kronecker TensorProduct

namespace MainClauses.ArithmeticGeometry.System

open Science.ChevalleyTensorSemisimple FontaineMazurTheory.Local.Periods.Range in
theorem isSemisimple_tensor {G : Type} [Group G] {ℓ r r' : ℕ} [Fact ℓ.Prime] {ρ : G →* GL (Fin r) (PadicAlgCl ℓ)}
    {ρ' : G →* GL (Fin r') (PadicAlgCl ℓ)} {τ : G →* GL (Fin (r * r')) (PadicAlgCl ℓ)} (h : IsTensor ρ ρ' τ) (s : IsSemisimple ρ)
    (s' : IsSemisimple ρ') : IsSemisimple τ := by
  have ss : (ofMatrix ((Units.coeHom _).comp ρ)).IsSemisimpleRepresentation := semisimple_iff.2 s
  have ss' : (ofMatrix ((Units.coeHom _).comp ρ')).IsSemisimpleRepresentation := semisimple_iff.2 s'
  suffices t : (ofMatrix ((Units.coeHom _).comp τ)).IsSemisimpleRepresentation from semisimple_iff.1 t
  let e := (((Pi.basisFun (PadicAlgCl ℓ) (Fin r)).tensorProduct (Pi.basisFun (PadicAlgCl ℓ) (Fin r'))).reindex finProdFinEquiv).equivFun
  have he (x y) : e (x ⊗ₜ y) = pureTensor x y := by
    funext i
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [e, pureTensor, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, smul_eq_mul]
    exact mul_comm _ _
  refine semisimple_of_equiv (Semisimple.tprod ss ss') e Function.surjective_id 1 fun g z => ?_
  induction z with
  | zero => simp only [map_zero, smul_zero]
  | add y z hy hz => simp only [map_add, hy, hz, smul_add]
  | tmul x y =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, he, he, MonoidHom.one_apply, one_smul]
    change (τ g).val *ᵥ pureTensor x y = pureTensor ((ρ g).val *ᵥ x) ((ρ' g).val *ᵥ y)
    rw [h g, mulVec_pureTensor]

end MainClauses.ArithmeticGeometry.System
