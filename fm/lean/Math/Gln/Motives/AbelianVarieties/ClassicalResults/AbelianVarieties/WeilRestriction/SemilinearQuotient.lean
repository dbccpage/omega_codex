import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.WeilRestriction
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GaloisDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.GaloisDescentQuotient

noncomputable section
namespace AbelianMotives.ClassicalResults₂.WeilRes
open CategoryTheory AlgebraicGeometry TensorProduct

theorem bijective_graphs (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    Function.Bijective fun x : L ⊗[K] L => fun σ : Gal(L/K) =>
      Algebra.TensorProduct.lmul' (S := L) K (Algebra.TensorProduct.map (AlgHom.id K L) (σ : L →ₐ[K] L) x) := by
  let Φ : L ⊗[K] L →ₗ[K] Gal(L/K) → L := LinearMap.pi fun σ =>
    ((Algebra.TensorProduct.lmul' (S := L) K).comp (Algebra.TensorProduct.map (AlgHom.id K L) (σ : L →ₐ[K] L))).toLinearMap
  have hi : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun w hw =>
    MainClauses.AbelianCuspForms.HomomorphismGaloisDescent.eq_zero_of_graphs (AlgHom.id K L) w fun σ => by
      have e : MainClauses.AbelianCuspForms.HomomorphismGaloisDescent.graph (AlgHom.id K L) σ = (Algebra.TensorProduct.lmul' (S := L) K).comp
          (Algebra.TensorProduct.map (AlgHom.id K L) (σ : L →ₐ[K] L)) := by
        ext x <;> simp
      rw [e]
      exact congrFun hw σ
  have hd : Module.finrank K (L ⊗[K] L) = Module.finrank K (Gal(L/K) → L) := by
    rw [Module.finrank_tensorProduct, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hi⟩

theorem quotient : StQuotient := by
  intro K L _ _ _ _ _ M π r hsep hF hr
  let ρ : Gal(L/K) → (M ≅ M) := fun σ =>
    ⟨r σ, r σ⁻¹, by rw [← hr.mul, mul_inv_cancel, hr.one], by rw [← hr.mul, inv_mul_cancel, hr.one]⟩
  have : Finite Gal(L/K)ᵐᵒᵖ := .of_equiv _ MulOpposite.opEquiv
  let ρ' : Gal(L/K)ᵐᵒᵖ →* Aut M :=
    { toFun := fun σ => ρ σ.unop
      map_one' := Iso.ext hr.one
      map_mul' := fun σ τ => Iso.ext (hr.mul τ.unop σ.unop) }
  obtain ⟨N, q, hq, -, isAffineOpen_coverInter, -, -, hinj, hrange, -, huniv⟩ :=
    Scheme.exists_quotient_of_finite_of_forall_exists_isAffineOpen_invariant ρ'
      (Scheme.forall_exists_isAffineOpen_invariant_of_isSeparated_of_finset π hsep hF ρ')
  obtain ⟨ν, hν, -⟩ := huniv _ (π ≫ spec (algebraMap K L)) fun σ => by
    change r σ.unop ≫ _ = _
    rw [← Category.assoc, hr.comm, Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    exact σ.unop.commutes x
  refine ⟨N, ν, q, fun σ => hq (.op σ), Scheme.isPullback_of_quotient_of_galois_of_finite_action K L Gal(L/K)
    (MonoidHom.id _) (bijective_graphs K L) M π ρ hr.one hr.mul hr.comm N ν q (fun σ => hq (.op σ)) hν isAffineOpen_coverInter hinj fun V => ?_⟩
  rw [hrange]
  exact Set.ext fun t => ⟨fun h σ => h (.op σ), fun h σ => h σ.unop⟩

end AbelianMotives.ClassicalResults₂.WeilRes
