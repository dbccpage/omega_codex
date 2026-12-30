import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Defs
import Gln.Results.Clauses.LFunctions.SerreFactors.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements

set_option autoImplicit false

open NumberField AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry

structure IsAutomorphic {F : CharactersWithLocalConditions.Fld} [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {ℓ r : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
    (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ) : Prop where
  form : ∃ A, IsLAlgebraic A ∧ Matches σ (R.comp c.autCongr.symm.toMonoidHom) A ∧ IsExact σ R A (fun _ => w) ∧
    ∀ B, Matches σ (R.comp c.autCongr.symm.toMonoidHom) B ∨ (∃ wt, IsExact σ R B wt) → B = A
  serre : HasSerreLFunction σ R w

def PureRepresentations : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ), IsGeometric (R.comp c.autCongr.symm.toMonoidHom) → IsPure σ R w → IsAutomorphic c σ R w

def EtaleCohomology : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (i : ℕ),
      (∃ (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R) ∧
      ∀ (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R →
        IsGeometric (R.comp c.autCongr.symm.toMonoidHom) ∧ IsAutomorphic c σ R i ∧
        ∀ m : ℤ, (∃ R', ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m R R') ∧ ∀ R', ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m R R' →
          ∀ (n : ℕ) (T : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsSubquotient T R' →
            IsGeometric (T.comp c.autCongr.symm.toMonoidHom) ∧ IsAutomorphic c σ T (i + 2 * m)

def GeometricRepresentations : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsGeometric ρ → ∃ A, IsLAlgebraic A ∧ Matches σ ρ A ∧ ∀ B, Matches σ ρ B → B = A

def PureMotives : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ LocalConstantsAreDeligne ∧
  (∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (π : AutomorphicTensorProduct.CF F),
    (∀ v, π.f.IsLoc v (π.f.loc v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.f.1 (π.f.parR v)) ∧ ∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.f.1 (π.f.parC v)) ∧
  PureRepresentations ∧ EtaleCohomology ∧ GeometricRepresentations

end MainClauses.ArithmeticGeometry
