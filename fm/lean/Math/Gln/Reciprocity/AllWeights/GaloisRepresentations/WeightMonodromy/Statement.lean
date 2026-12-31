import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurityDefs
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Statement
import Gln.Reciprocity.FontaineMazur.DeRham.Statement

open NumberField IsDedekindDomain Matrix Filter FontaineMazurTheory.Automorphy.CMFields

namespace ReciprocityAllWeights.WeightMonodromy₂

def IsPureWeilDeligne {ℓ r : ℕ} [Fact ℓ.Prime] {x : WeilDeligneTheory.Pt} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r) (w : ℕ) : Prop :=
  ∀ Φ : x.W, WeilDeligneTheory.deg x.k x.P Φ = -1 → IsPure (V.ρ Φ) V.N (Ideal.absNorm x.v.asIdeal) w

def WeightMonodromy : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ → 0 < r →
    {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧ ∃ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F), ρ g ≠ 1}.Finite →
    FontaineMazurTheory.IsDeRham (ρ.comp i.autCongr.symm.toMonoidHom) →
    ((∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∨
      ∃ σ : PadicAlgCl ℓ →+* ℂ, ∃ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        ∀ g : Gal(CharactersWithLocalConditions.Qb/F), (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        ∀ α β, (ρ g⁻¹).val.charpoly.IsRoot α → (ρ g⁻¹).val.charpoly.IsRoot β → ‖σ α‖ = ‖σ β‖) →
    ∃ (m w : ℕ) (ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)),
      (∀ g, (ρ' g).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) ∧
      ∀ v : HeightOneSpectrum (𝓞 F),
        ((ℓ : 𝓞 F) ∉ v.asIdeal → (∃ V, WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf ρ') V) ∧
          ∀ V, WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf ρ') V → IsPureWeilDeligne (x := WeilDeligneTheory.ptV F v) V w) ∧
        ((ℓ : 𝓞 F) ∈ v.asIdeal → (∃ V, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf ρ') V) ∧
          ∀ V, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf ρ') V → IsPureWeilDeligne V w)

end ReciprocityAllWeights.WeightMonodromy₂
