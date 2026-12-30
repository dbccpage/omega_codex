import Gln.Results.Clauses.GaloisRepresentations.Artin.Statement
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.ArtinDedekind

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.Formal
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)

theorem euler_conj {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {n : ℕ} {v : ArtinSatoTate.Pl F} (Φ : ArtinSatoTate.FrobAt L v) {τ τ' : Gal(L/F) →* GL (Fin n) ℂ}
    (a : GL (Fin n) ℂ) (e : ∀ g, τ' g = a * τ g * a⁻¹) (x : ℂ) : Φ.euler τ x = Φ.euler τ' x :=
  (ArtinSatoTate.form F L v Φ _ (ArtinSatoTate.rep τ) x).1 _ (ArtinSatoTate.rep τ') (toLin'OfInv a.inv_mul a.mul_inv) fun g y => by
    show a.val *ᵥ ((τ g).val *ᵥ y) = (τ' g).val *ᵥ (a.val *ᵥ y)
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, e, inv_mul_cancel_right]

theorem galois (k : Fld) : IsGalois k Qb :=
  have : IsGalois ℚ CharactersWithLocalConditions.Qb := inferInstance
  IsGalois.tower_top_of_isGalois ℚ k CharactersWithLocalConditions.Qb

variable {k : Fld} [NumberField k] {n : ℕ} {τ : Gal(Qb/k) →* GL (Fin n) ℂ}

omit [NumberField k] in
theorem finite_range (h : IsArtin (ArtinSatoTate.dualI τ)) : Finite τ.range := by
  obtain ⟨-, N, fin, triv⟩ := h
  have : IsGalois ℚ CharactersWithLocalConditions.Qb := inferInstance
  have : Finite (CharactersWithLocalConditions.G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ N.fixingSubgroup_isOpen
  have : (Gal N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let f : Gal k →* GL (Fin n) ℂ := τ.comp k.fixingSubgroupEquiv.toMonoidHom
  have : f.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf (Gal k)) fun g m =>
    inv_eq_one.1 (Units.ext (transpose_injective ((triv g m).trans transpose_one.symm)))
  refine Finite.of_surjective (fun x : Gal k ⧸ f.ker => (⟨QuotientGroup.kerLift f x, x.induction_on fun g => ⟨_, rfl⟩⟩ : τ.range)) ?_
  rintro ⟨_, g, rfl⟩
  obtain ⟨g, rfl⟩ := k.fixingSubgroupEquiv.surjective g
  exact ⟨g, rfl⟩

theorem atPlace_linv_eq_euler (h : IsArtin (ArtinSatoTate.dualI τ)) (v : AutomorphicTensorProduct.Pl k) (Φ : ArtinSatoTate.FrobAt Qb v) (s : ℂ) :
    (Artin.atPlace h v).InverseLFactor₂ s = Φ.euler τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have := galois k
  obtain ⟨Ψ, e⟩ := ArtinSatoTate.frobeniusContragredientCompat₂ k n τ (finite_range h) v (Artin.atPlace h v) rfl fun w g e => congrArg (ArtinSatoTate.dualI τ) (Subtype.ext e.symm)
  exact (e s).trans (ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds k Qb _ (ArtinSatoTate.rep τ) v Ψ Φ _)

end MainClauses.ArithmeticGeometry.Formal
