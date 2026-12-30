import Gln.Results.AllFields.ClassicalForms.Statement

set_option autoImplicit false

open NumberField Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (Pl)
open GeneralLinearForms.MainStatements₂ (GaloisRep GaloisGroup)

variable {F : Type} [Field F] [NumberField F]

def HasFactors (r : GaloisRep F ℂ 2) (a : Pl F → ℕ) (β : Pl F → Multiset ℂ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (_ : IsGalois F E) (ι : E →ₐ[F] AlgebraicClosure F) (R : Gal(E/F) →* GL (Fin 2) ℂ) (A : GL (Fin 2) ℂ),
    (∀ (σ : GaloisGroup F) (s : Gal(E/F)), (∀ x, ι (s x) = σ (ι x)) → r σ = A * R s * A⁻¹) ∧ GeneralLinearForms.MainStatements₂.Least2.IsArtin (fun s => (R s).val) a β

def Conductor : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : GaloisRep F ℂ 2), FiniteCoverTheory.Statement.IsIrreducible r → ∃ a β, HasFactors r a β ∧ ∀ k,
  (∀ 𝔫 χ f b, IsEigenform 𝔫 χ k quarter f b → IsArtinOf 𝔫 χ k f b r →
    ∀ v, a v ≤ multiplicity v.asIdeal 𝔫 ∧ (a v = multiplicity v.asIdeal 𝔫 → hecke χ f v = (β v).sum • f)) ∧
  ((∀ w c, IsConjugation w c → (r c).val.det = (-1) ^ k w) →
    ∃ 𝔫 χ f b, IsEigenform 𝔫 χ k quarter f b ∧ IsArtinOf 𝔫 χ k f b r ∧ (∀ v, a v = multiplicity v.asIdeal 𝔫) ∧
      ∀ χ' f' b', IsEigenform 𝔫 χ' k quarter f' b' → IsArtinOf 𝔫 χ' k f' b' r → ∃ c : ℂ, f' = c • f)

end MainClauses.ArithmeticGeometry.Congruence
