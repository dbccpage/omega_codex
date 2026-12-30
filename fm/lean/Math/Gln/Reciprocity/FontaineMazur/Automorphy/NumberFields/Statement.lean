import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Defs

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Automorphy.CMFields
open FontaineMazurTheory.Automorphy.Parameters (rationals)

namespace FontaineMazurTheory

def InducesExactly (F : CharactersWithLocalConditions.Fld) [NumberField F] : Prop :=
  ∀ π : AutomorphicRepresentationsGL.UC F, ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum rationals, TotallyRealAndCMFunctoriality.Unitary S ∧ TotallyRealAndCMFunctoriality.IsInd (show rationals ≤ F from bot_le) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.isobaricLocalParameters S)

def GeometricRepresentationsHaveTheirFormsOver (F : CharactersWithLocalConditions.Fld) [NumberField F] : Prop :=
  ∀ (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ →
    0 < r → (∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite →
    IsDeRham ρ →
    ∃ (m w : ℕ) (ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (π : AutomorphicRepresentationsGL.UC F),
      (∀ g, (ρ' (i.autCongr.symm g)).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) ∧
      π.1.1 = r ∧ (∀ v, π.1.2.IsLoc v (π.1.2.loc v)) ∧
      (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.1.2.1 (π.1.2.parR v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.1.2.1 (π.1.2.parC v)) ∧
      TotallyRealAndCMFunctoriality.Tempered π ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → MatchesAway σ.toRingHom ρ' w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → MatchesAbove σ.toRingHom ρ' w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) ∧
      IsAlgebraicAtInfinity σ.toRingHom ρ' w π ∧ MatchesWeights σ.toRingHom ρ' w π

example : GeometricRepsOfCMFieldsAutomorphic ↔
    AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F], IsTotallyReal F ∨ IsCMField F → GeometricRepresentationsHaveTheirFormsOver F := .rfl

structure TransfersOverEveryField : Prop where
  exact : ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F], InducesExactly F
  induction : ∀ (F : Type) [Field F] [NumberField F], RamanujanSelberg.C1 ℚ F
  baseChange : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], RamanujanSelberg.BaseChangeExists F K
  tensor : ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.TensorProductWithTemperedFactor F

def EveryPlaceFromTransfers : Prop :=
  AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧
  (TransfersOverEveryField → ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F], EllipticCurvesAreModular F → GeometricRepresentationsHaveTheirFormsOver F)

end FontaineMazurTheory
