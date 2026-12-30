import Gln.Reciprocity.FontaineMazur.SatoTate.Statement
import Gln.Results.Clauses.GaloisRepresentations.IsobaricSums.Defs
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

def Geometric : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ) (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
    IsGeometric ρ → FontaineMazurTheory.SatoTate.Law ι ρ

def Cohomology : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
    (∃ (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R) ∧ Nonempty (PadicAlgCl ℓ →+* ℂ) ∧
    ∀ (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R → ReciprocityAllWeights.EtaleCohomologyOfVarieties.HasWeight R i ∧ ∀ ι : PadicAlgCl ℓ →+* ℂ, FontaineMazurTheory.SatoTate.Law ι R

def Isobaric : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (A : AutomorphicTensorProduct.Isob F), IsLAlgebraic A →
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ), ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin (AutomorphicTensorProduct.rank A)) (PadicAlgCl ℓ),
      IsGeometric ρ ∧ MainClauses.ArithmeticGeometry.IsSemisimple ρ ∧ Matches σ ρ A ∧ FontaineMazurTheory.SatoTate.Law σ.toRingHom ρ) ∧
    ∃ K : Subgroup (Matrix.unitaryGroup (Fin (AutomorphicTensorProduct.rank A)) ℂ), IsClosed (K : Set (Matrix.unitaryGroup (Fin (AutomorphicTensorProduct.rank A)) ℂ)) ∧
      ∃ x : HeightOneSpectrum (𝓞 F) → K, FontaineMazurTheory.SatoTate.IsEquidistributed x ∧
        ∀ᶠ v in cofinite, (x v).val.val.charpoly.roots = (AutomorphicTensorProduct.satI A v).map fun α : ℂ => α / ‖α‖

def Result : Prop :=
  FontaineMazurTheory.SatoTateForPureRepresentations ∧ FontaineMazurTheory.SatoTateForIntegralRepresentations ∧ FontaineMazurTheory.SatoTateForPolynomials ∧ Geometric ∧ Cohomology ∧ Isobaric

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
