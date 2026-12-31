import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.Defs

open NumberField IsDedekindDomain Polynomial Matrix Filter Topology FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.LocalGlobalCompatibility

section

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
  (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r))

structure IsExact (w : ℤ) : Prop where
  tempered : ∃ (π : AutomorphicRepresentationsGL.Cusp F (Fin r)) (h : 0 < r ∧ π.Unitary),
    π.1 = P.1.map (AutomorphicRepresentationsGL.mulFn fun g => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet g) : ℂ) ^ ((w : ℂ) / 2)) ∧ TotallyRealAndCMFunctoriality.Tempered (⟨⟨r, π⟩, h⟩ : AutomorphicRepresentationsGL.UC F)
  away : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → (∃ V, WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V) ∧
    ∀ V, WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V → WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P
  above : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → (∃ V, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V) ∧
    ∀ V, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V → WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P
  weights : ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, (∃! h, HasWeights R e h) ∧ ∀ h, HasWeights R e h →
    P.parameterAtEmbedding (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb))) = h.map fun a => (w - 2 * a, -(w : ℂ) / 2)
  sign : ∀ (v : AutomorphicRepresentationsGL.RP F) (e : CharactersWithLocalConditions.Qb →+* ℂ) (c : Gal(CharactersWithLocalConditions.Qb/F)), InfinitePlace.mk (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) = v.1 →
    ComplexEmbedding.IsConj e c → σ (R c).val.trace = Complex.I ^ w * ((P.parR v).map traceOfJ).sum

def UnramifiedAway : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
    ((P.loc v).Sph ↔ ∀ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F), R g = 1) ∧ ((P.loc v).Sph → ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α ∧ ∀ g : Gal(CharactersWithLocalConditions.Qb/F),
      (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ((R g⁻¹).val.charpoly.map σ.toRingHom).roots = AutomorphicRepresentationsGL.ms α)

def CrystallineAbove : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
    (∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, (∀ z : 𝓞 F, z ∈ v.asIdeal ↔ ‖e (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1) → ((P.loc v).Sph ↔ IsCrystalline R e)) ∧
    ((P.loc v).Sph → ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α ∧ ∀ V, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V → ∀ Φ : (WeilDeligneTheory.ptV F v).W,
      WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 → ((V.ρ Φ).charpoly.map σ.toRingHom).roots = AutomorphicRepresentationsGL.ms α)

end

def ForMatchingPairs (C : ∀ {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime], (PadicAlgCl ℓ ≃+* ℂ) →
    (Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) → AutomorphicRepresentationsGL.Cusp F (Fin r) → Prop) : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), 0 < r →
    GaloisAwayFromEll.IsIrreducibleGeometric ρ → GaloisAwayFromEll.Matches σ ρ P → C σ (ρ.comp i.autCongr.toMonoidHom) P

def Untwisted : Prop := GaloisAwayFromEll.Reciprocity → ForMatchingPairs fun σ R P => ∃ w, IsExact σ R P w

def GoodPlaces : Prop := GaloisAwayFromEll.Reciprocity → ForMatchingPairs fun σ R P => UnramifiedAway σ R P ∧ CrystallineAbove σ R P

end ReciprocityAllWeights.LocalGlobalCompatibility
