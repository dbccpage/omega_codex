import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.Defs
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.PlacesDefs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.WeilDeligneStatement

set_option maxHeartbeats 200000

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

def PureAlongEmbeddings : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (p : ℕ) [Fact p.Prime] (i r : ℕ)
    (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl p)), IsCohomology f i ρ →
    ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl p, IsPureAtP ((CharactersWithLocalConditions.Gal k).comap (PadicHodge.res e)) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep ρ e) i

def JannsenOverNumberFields : Prop :=
  (∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (p : ℕ) [Fact p.Prime] (i : ℕ),
    (∃ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl p)), IsCohomology f i ρ) ∧
    ∀ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl p)), IsCohomology f i ρ →
      (∀ ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k, FontaineMazurTheory.IsDeRham (ρ.comp ι.autCongr.symm.toMonoidHom)) ∧ IsPureAbove ρ i) ∧
  PureAlongEmbeddings

def JannsenOverPAdicFields : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ i : ℕ,
    (∃ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)) (L : PadicHodge.LRep p r),
      IsCohomology f i ρ ∧ ∀ g : Gal(PadicAlgCl p/F), L (g.restrictScalars ℚ_[p]) = ρ g) ∧
    ∀ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)) (L : PadicHodge.LRep p r),
      IsCohomology f i ρ → (∀ g : Gal(PadicAlgCl p/F), L (g.restrictScalars ℚ_[p]) = ρ g) → IsPureAtP F.fixingSubgroup L i

def JannsenWeightMonodromy : Prop := DelignePurity → JannsenOverNumberFields ∧ JannsenOverPAdicFields

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
