import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.Statement
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global

open NumberField IsDedekindDomain Polynomial Matrix Filter Topology FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.LocalGlobalCompatibility

def TrivialOnInertia {k : CharactersWithLocalConditions.Fld} {𝔓 : Ideal CharactersWithLocalConditions.Zb} {E : Type} [Field E] {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ k 𝔓 E n) : Prop :=
  ∀ g : WeilDeligneTheory.WW k 𝔓, (g : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup k 𝔓 → V.ρ g = 1

section

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
  (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r))

def IwahoriSpherical (v : HeightOneSpectrum (𝓞 F)) : Prop := AutomorphicRepresentationsGL.Fixes (P.loc v) (AutomorphicRepresentationsGL.Iw v r)

def HasExponents (v : HeightOneSpectrum (𝓞 F)) (α : Multiset ℂ) : Prop := ∃ Z : Multiset ℂ,
  LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass P v) = (Z.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV F v) z)) ∧ α = Z.map fun z => (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)

def IsOver (v : HeightOneSpectrum (𝓞 F)) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) : Prop := ∀ z : 𝓞 F, z ∈ v.asIdeal ↔ ‖e (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1

def IsSemistable (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) : Prop :=
  Submodule.span (PeriodRing ℓ) {d : Fin r → PeriodRing ℓ |
    ∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal F → weilAction (fun g => matrixOf R (Periods.restrict e g)) 0 g d = d} = ⊤

def SemistableAway : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
    (IwahoriSpherical P v ↔ ∀ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F), IsNilpotent ((R g).val - 1)) ∧
    (IwahoriSpherical P v → ∃ α, HasExponents P v α ∧ ∀ g : Gal(CharactersWithLocalConditions.Qb/F),
      (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ((R g⁻¹).val.charpoly.map σ.toRingHom).roots = α)

def SemistableAbove : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
    (∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, IsOver v e → (IwahoriSpherical P v ↔ IsSemistable R e)) ∧
    (IwahoriSpherical P v → ∃ α, HasExponents P v α ∧ ∀ V, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V → ∀ Φ : (WeilDeligneTheory.ptV F v).W,
      WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 → ((V.ρ Φ).charpoly.map σ.toRingHom).roots = α)

end

def SemistablePlaces : Prop := GaloisAwayFromEll.Reciprocity → ForMatchingPairs fun σ R P => SemistableAway σ R P ∧ SemistableAbove σ R P

end ReciprocityAllWeights.LocalGlobalCompatibility
