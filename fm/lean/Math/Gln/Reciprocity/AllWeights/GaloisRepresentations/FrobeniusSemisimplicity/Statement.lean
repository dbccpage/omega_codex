import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Statement

open NumberField IsDedekindDomain FontaineMazurTheory.Automorphy.CMFields

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

def IsWeilDeligne {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (v : HeightOneSpectrum (𝓞 F)) (V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r) : Prop :=
  ((ℓ : 𝓞 F) ∉ v.asIdeal ∧ WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V) ∨ ((ℓ : 𝓞 F) ∈ v.asIdeal ∧ IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V)

def FrobeniusSemisimplicity : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), 0 < r → GaloisAwayFromEll.IsIrreducibleGeometric ρ →
    ∀ v V, IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V → V.IsFrobeniusSemisimple

def ForTateTwists : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), 0 < r → GaloisAwayFromEll.IsIrreducibleGeometric ρ →
    ∀ (m : ℕ) (ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)),
      (∀ g, (ρ' (i.autCongr.symm g)).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) →
      ∀ v V, IsWeilDeligne ρ' v V → V.IsFrobeniusSemisimple

def StrongCompatibility : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), GaloisAwayFromEll.IsIrreducibleGeometric ρ → GaloisAwayFromEll.IsCompatible i σ ρ P →
    ∀ v, (∃ V, IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V) ∧
      (∃ U : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P ℂ r, U.IsFrobeniusSemisimple ∧ U.par = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P) ∧
      ∀ V (U : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P ℂ r), IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V → U.IsFrobeniusSemisimple →
        U.par = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P → (V.map σ.toRingHom).Iso U

def StrongIndependence : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ ℓ₁ : ℕ) [Fact ℓ.Prime] [Fact ℓ₁.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
    (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)),
    GaloisAwayFromEll.IsIrreducibleGeometric ρ → GaloisAwayFromEll.IsIrreducibleGeometric ρ₁ → GaloisAwayFromEll.IsCompatible i σ ρ P → GaloisAwayFromEll.IsCompatible i σ₁ ρ₁ P →
    ∀ v V V₁, IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V → IsWeilDeligne (ρ₁.comp i.autCongr.toMonoidHom) v V₁ →
      (V.map σ.toRingHom).Iso (V₁.map σ₁.toRingHom)

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
