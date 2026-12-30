import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.Statement

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper

def IsSmoothProper (d : ℕ) {X S : Scheme.{0}} (f : X ⟶ S) : Prop := SmoothOfRelativeDimension d f ∧ IsProper f

def WeightMonodromyOverPadicFields : Prop :=
  ∀ (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime], ℓ ≠ p → ∀ (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsSmoothProper d f → ∀ i : ℕ,
    (∃ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ) ∧
    ∀ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → IsLocallyPure F ρ i

def JannsenWeightMonodromyPadic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsSmoothProper d f → ∀ i : ℕ,
    (∃ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)) (L : PadicHodge.LRep p r),
      IsCohomology f i ρ ∧ ∀ g : Gal(PadicAlgCl p/F), L (g.restrictScalars ℚ_[p]) = ρ g) ∧
    ∀ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)) (L : PadicHodge.LRep p r),
      IsCohomology f i ρ → (∀ g : Gal(PadicAlgCl p/F), L (g.restrictScalars ℚ_[p]) = ρ g) →
      IsPureAtP F.fixingSubgroup L i ∧ ∃ H ≤ F.fixingSubgroup, PadicHodge.SSt H L

def PureAtAllPlaces : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
    (∃ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ) ∧
    ∀ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → IsPureAway ρ i ∧ IsPureAbove ρ i ∧
      (∀ ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k, FontaineMazurTheory.IsDeRham (ρ.comp ι.autCongr.symm.toMonoidHom)) ∧
      ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, IsPureAtP ((CharactersWithLocalConditions.Gal k).comap (PadicHodge.res e)) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep ρ e) i

def WeightMonodromy : Prop := WeightMonodromyOverPadicFields ∧ JannsenWeightMonodromyPadic ∧ PureAtAllPlaces ∧
  ∀ (K : Type) [Field K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) (d : ℕ), IsVariety d f → IsSmoothProper d f

end MainClauses.ArithmeticGeometry.Proper
