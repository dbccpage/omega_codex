import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.AwayFromEllStatement
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.CompatibilityAtEllStatement

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Automorphy.CMFields

namespace ReciprocityAllWeights.AdmissibleFields₃

open ReciprocityAllWeights.GaloisAwayFromEll

def AwayFromEllOver (F : CharactersWithLocalConditions.Fld) [NumberField F] : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), 0 < r → IsLAlgebraic P →
    ∃ (m : ℤ) (w : ℕ) (ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (π₀ : AutomorphicRepresentationsGL.Cusp F (Fin r)) (h : 0 < r ∧ π₀.Unitary),
      let π : AutomorphicRepresentationsGL.UC F := ⟨⟨r, π₀⟩, h⟩
      Continuous ρ' ∧ (∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ' g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      P.1 = π₀.1.map (AutomorphicRepresentationsGL.mulFn fun g => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet g) : ℂ) ^ ((m : ℂ) - w / 2)) ∧ TotallyRealAndCMFunctoriality.Tempered π ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → MatchesAway σ.toRingHom ρ' w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) ∧
      IsAlgebraicAtInfinity σ.toRingHom ρ' w π

structure Over (F : CharactersWithLocalConditions.Fld) [NumberField F] : Prop where
  reciprocity : ∀ (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ), 0 < r → ReciprocityFor r i σ
  away : AwayFromEllOver F
  arithmetic : ∀ (r : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), 0 < r → IsLAlgebraic P → GaloisConjugates.IsArithmeticForm P
  pairs : ∀ (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), 0 < r → IsIrreducibleGeometric ρ → Matches σ ρ P →
    (∃ w, LocalGlobalCompatibility.IsExact σ (ρ.comp i.autCongr.toMonoidHom) P w) ∧
    (LocalGlobalCompatibility.UnramifiedAway σ (ρ.comp i.autCongr.toMonoidHom) P ∧ LocalGlobalCompatibility.CrystallineAbove σ (ρ.comp i.autCongr.toMonoidHom) P) ∧
    LocalGlobalCompatibility.MatchesAtEll σ (ρ.comp i.autCongr.toMonoidHom) P
  forms : FontaineMazurTheory.GeometricRepresentationsHaveTheirFormsOver F
  pure : FontaineMazurTheory.PureRepresentationsAreAutomorphic F RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces

def LanglandsReciprocityTotallyRealCM : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F], IsTotallyReal F ∨ IsCMField F → Over F

def LanglandsReciprocityAdmissibleFields : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F], SolubleTowers.Admissible F → Over F

theorem control (recs : AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec') (h : ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F], Over F) :
    Reciprocity ∧ AwayFromEll ∧ GaloisConjugates.AlgebraicFormsAreArithmetic ∧ ReciprocityAllWeights.EveryField ∧ (LocalGlobalCompatibility.ForMatchingPairs fun σ R P => ∃ w, LocalGlobalCompatibility.IsExact σ R P w) ∧
    (LocalGlobalCompatibility.ForMatchingPairs fun σ R P => LocalGlobalCompatibility.UnramifiedAway σ R P ∧ LocalGlobalCompatibility.CrystallineAbove σ R P) ∧ LocalGlobalCompatibility.ForMatchingPairs LocalGlobalCompatibility.MatchesAtEll :=
  ⟨⟨recs, fun F _ => (h F).reciprocity⟩, ⟨recs, fun F _ => (h F).away⟩, fun F _ => (h F).arithmetic, ⟨recs, fun F _ => (h F).forms⟩,
    fun F _ i ℓ _ σ r ρ P a b c => ((h F).pairs i ℓ σ r ρ P a b c).1, fun F _ i ℓ _ σ r ρ P a b c => ((h F).pairs i ℓ σ r ρ P a b c).2.1,
    fun F _ i ℓ _ σ r ρ P a b c => ((h F).pairs i ℓ σ r ρ P a b c).2.2⟩

end ReciprocityAllWeights.AdmissibleFields₃
