import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Statement
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Statement

set_option autoImplicit false

noncomputable section

open Matrix NumberField

namespace MainClauses.ArithmeticGeometry.Ring

def AlongEmbeddings {F : CharactersWithLocalConditions.Fld} {ℓ r : ℕ} [Fact ℓ.Prime] (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (C : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) → ℕ → Prop) : Prop :=
  Nonempty (CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) ∧ ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ,
    let K := completion F e
    let ρ := ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e
    let f := Module.finrank ℚ_[ℓ] (unramifiedPart K)
    IsRep K ρ ∧ IsDeRham K ρ ∧ (∃ D N, IsFontaineWeilDeligne K ρ D N) ∧ (∃ Φ ∈ K.fixingSubgroup, HasDegree Φ 0 f) ∧
      ∀ D N, IsFontaineWeilDeligne K ρ D N → ∀ Φ ∈ K.fixingSubgroup, HasDegree Φ 0 f → C (D Φ) N (ℓ ^ f)

def Weights : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous R →
    (∀ C, (∀ (T : GL (Fin r) (PadicAlgCl ℓ)) Φ N q, C Φ N q → C (T.val * Φ * T⁻¹.val) (T.val * N * T⁻¹.val) q) →
      WeightMonodromyEveryPrime.AtEveryPrime R C → AlongEmbeddings R C) ∧
    Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) ∧ Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ ∀ c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F,
      let ρ := R.comp c.autCongr.symm.toMonoidHom
      (∀ (σ : PadicAlgCl ℓ ≃+* ℂ) (w : ℤ), IsGeometric ρ → MainClauses.ArithmeticGeometry.IsPure σ R w → AlongEmbeddings R (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · w)) ∧
      (IsGeometric ρ → IsSemisimple ρ → AlongEmbeddings R fun Φ _ _ => Module.End.IsSemisimple Φ.mulVecLin) ∧
      ∀ w : ℕ, WeightMonodromyEveryPrime.IsArithmetic ρ w → IsSemisimple ρ → AlongEmbeddings R (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · w)

end MainClauses.ArithmeticGeometry.Ring
