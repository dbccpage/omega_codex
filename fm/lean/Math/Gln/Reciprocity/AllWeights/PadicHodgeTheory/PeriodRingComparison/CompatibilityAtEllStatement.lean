import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.WeilDeligneStatement

open NumberField IsDedekindDomain

namespace ReciprocityAllWeights.LocalGlobalCompatibility

def MatchesAtEll {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
    (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)) : Prop :=
  ∃ w : ℤ, ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ,
    let Γ := (CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e)
    (∃ h : Multiset ℤ, h.card = r ∧ PadicHodge.HasHT Γ (localRep R e) 1 h ∧
      P.parameterAtEmbedding (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb))) = h.map fun a => (w - 2 * a, -(w : ℂ) / 2)) ∧
    ∀ v : HeightOneSpectrum (𝓞 F), PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P →
      (∃ V : WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r, IsFontaineWeilDeligneAt R e V) ∧
      (∀ V : WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r, IsFontaineWeilDeligneAt R e V → WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P) ∧
      ((P.loc v).Sph ↔ PadicHodge.Crys Γ (localRep R e))

def FontaineLocalGlobalCompatibility : Prop :=
  (∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (v : HeightOneSpectrum (𝓞 F)), (ℓ : 𝓞 F) ∈ v.asIdeal →
    ∃ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P) ∧
  (GaloisAwayFromEll.Reciprocity → ForMatchingPairs MatchesAtEll)

end ReciprocityAllWeights.LocalGlobalCompatibility
