import Gln.Results.Clauses.LFunctions.SerreFactors.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain Polynomial Matrix Filter Complex FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.Factor

def St_away : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (v : HeightOneSpectrum (𝓞 F)) (V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r), WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V →
    ∃ Q : (PadicAlgCl ℓ)[X],
    (∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(CharactersWithLocalConditions.Qb/F),
      (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
      FontaineMazurTheory.HasCharpolyOn (R g⁻¹).val (FontaineMazurTheory.fixedVectors R (𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F))) Q) ∧
    ∀ s, (V.map σ.toRingHom).InverseLFactor₂ s = ((Q.map σ.toRingHom).roots.map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod

def St_involution : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] (r p m : ℕ) (M : Matrix (Fin r) (Fin r) E) (u : E), u * u = 1 → M * M = 1 → p + m = r →
    M.trace = u * (p - m) →
    Module.finrank E (Module.End.eigenspace M.mulVecLin u) = p ∧ Module.finrank E (Module.End.eigenspace M.mulVecLin (-u)) = m

def St_embeddings : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F],
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (τ : F →+* ℂ),
      ∃ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) = τ) ∧
    (∀ v : AutomorphicRepresentationsGL.RP F, ∃ (e : CharactersWithLocalConditions.Qb →+* ℂ) (c : Gal(CharactersWithLocalConditions.Qb/F)), InfinitePlace.mk (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) = v.1 ∧ ComplexEmbedding.IsConj e c) ∧
    ∀ (e : CharactersWithLocalConditions.Qb →+* ℂ) (c : Gal(CharactersWithLocalConditions.Qb/F)), ComplexEmbedding.IsConj e c → c * c = 1

def St_unique : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (D D' : LocalFactors F) (w w' : ℤ), IsSerreFactors σ R D w → IsSerreFactors σ R D' w' → (0 < r → w = w') ∧ (w = w' → D = D')

end MainClauses.ArithmeticGeometry.Factor
