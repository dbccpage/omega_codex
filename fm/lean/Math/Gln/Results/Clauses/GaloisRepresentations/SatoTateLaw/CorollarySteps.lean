import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.ArithmeticSteps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain FontaineMazurTheory.SatoTate

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

def St_Unitary : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] (ℓ r : ℕ) [Fact ℓ.Prime]
    (ι : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)), Law ι ρ →
    ∃ K : Subgroup (Matrix.unitaryGroup (Fin r) ℂ), IsClosed (K : Set (Matrix.unitaryGroup (Fin r) ℂ)) ∧
      ∃ x : HeightOneSpectrum (𝓞 F) → K, IsEquidistributed x ∧ ∀ 𝔭, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal → IsUnramified ρ 𝔭 → ∀ φ, IsFrobenius 𝔭 φ →
        (x 𝔭).val.val.charpoly.roots = ((ρ φ).val.charpoly.map ι).roots.map fun α : ℂ => α / ‖α‖

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
