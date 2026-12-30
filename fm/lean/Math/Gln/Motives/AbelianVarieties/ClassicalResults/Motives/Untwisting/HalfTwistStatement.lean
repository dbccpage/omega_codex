import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open MainClauses.AbelianCuspForms NumberField

def along {K : Type} [Field K] (P : Pair K ℂ) (φ : P.E →+* ℂ) : Pair K ℂ :=
  { P with
    φ := fun e => φ (P.toImageField e)
    map_one := fun e h => by rw [show P.toImageField e = 1 from Subtype.ext (P.map_one e h), map_one]
    map_add := fun a b c h => by
      rw [show P.toImageField c = P.toImageField a + P.toImageField b from Subtype.ext (P.map_add a b c h), map_add]
    map_mul := fun a b c h => by
      rw [show P.toImageField c = P.toImageField a * P.toImageField b from Subtype.ext (P.map_mul a b c h), map_mul] }

def HalfTwist (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e : AlgebraicClosure K →+* ℂ) (P : Pair K ℂ) (κ : PadicAlgCl ℓ →+* ℂ)
    (ψ : P.E →+* PadicAlgCl ℓ) (n d : ℕ) (t : Rep K ℓ n) (F : Subfield ℂ) [NumberField F] [IsCMField F] (le : P.E ≤ F)
    (k : (F →+* ℂ) → ℤ) (r r' : (F →+* ℂ) → ℕ),
    κ.comp ψ = P.E.subtype → Constituent P.A (P.lam ψ) d t →
    (∀ U : OpenSubgroup (GaloisGroup K), MainClauses.AbelianCuspForms.Irreducible fun σ : U => t σ) →
    (∀ φ, k (ComplexEmbedding.conjugate φ) = -k φ) →
    (∀ φ, (along P (φ.comp (Subfield.inclusion le))).LieDim (e.comp (algebraMap K (AlgebraicClosure K))) (d * r φ) ∧
      (r' φ : ℤ) = r φ + n * k φ ∧ r' φ ≤ n) →
    ∃ (K' : IntermediateField K (AlgebraicClosure K)) (_ : NumberField K')
      (ι : AlgebraicClosure K ≃ₐ[K'] AlgebraicClosure K') (P' : Pair K' ℂ) (le' : P'.E ≤ F)
      (ψ' : P'.E →+* PadicAlgCl ℓ) (d' : ℕ) (t' : Rep K' ℓ n) (χ : GaloisGroup K' → PadicAlgCl ℓ),
      κ.comp ψ' = P'.E.subtype ∧ Constituent P'.A (P'.lam ψ') d' t' ∧
      (∀ (σ' : GaloisGroup K') (σ : GaloisGroup K), (∀ x, σ' (ι x) = ι (σ x)) → (t' σ').val = χ σ' • (t σ).val) ∧
      ∀ φ, (along P' (φ.comp (Subfield.inclusion le'))).LieDim (e.comp (algebraMap K' (AlgebraicClosure K))) (d' * r' φ)

end AbelianMotives.ClassicalResults₂.Hodge
