import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Steps
import Gln.Reciprocity.FontaineMazur.SatoTate.Arithmetic

set_option autoImplicit false

noncomputable section

open Matrix Filter NumberField IsDedekindDomain FontaineMazurTheory.SatoTate
open FontaineMazurTheory.Character (IsSummand IsTrace IsIrreducibleTrace)

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

def IsMixed {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] {ℓ : ℕ} [Fact ℓ.Prime] (τ : Gal(Ω/F) → PadicAlgCl ℓ) : Prop :=
  IsTrace ⊤ τ ∧ ∀ θ, IsIrreducibleTrace ⊤ θ → IsSummand ⊤ θ τ → ∃ m w : ℕ, IsArithmeticTrace w (⇑(tate F Ω ℓ ^ m) * θ)

def St_Arith : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : PadicAlgCl ℓ →+* ℂ) (τ : Gal(Ω/F) → PadicAlgCl ℓ), IsMixed τ →
    ∀ (a b d : ℕ) (T : Gal(Ω/F) →* Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ), Submodule.span ℂ (Set.range T) = ⊤ →
      IsSummand ⊤ (fun σ => (T σ).trace) (fun σ => ι (τ σ + cyclotomic ℓ σ) ^ a * ι (τ σ⁻¹ + cyclotomic ℓ σ⁻¹) ^ b) →
      ∃ c : HeightOneSpectrum (𝓞 F) → ℝ, (∀ᶠ 𝔭 in cofinite, ∀ α ∈ (T (frob Ω 𝔭)).charpoly.roots, ‖α‖ = c 𝔭) ∧
        ((∃ k m : ℕ, ∀ σ, (T σ).trace * ι (cyclotomic ℓ σ) ^ k = ι (cyclotomic ℓ σ) ^ m) ∨
          HasNaturalMean (fun 𝔭 => (T (frob Ω 𝔭)).trace / c 𝔭) 0)

def St_Law : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] (ℓ r : ℕ) [Fact ℓ.Prime]
    (ι : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)), (IsMixed fun σ => (ρ σ).val.trace) → Law ι ρ

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
