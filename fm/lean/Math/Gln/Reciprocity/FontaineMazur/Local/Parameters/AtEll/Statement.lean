import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.PeriodRing
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Statement

noncomputable section

open PeriodRingTheory NumberField Matrix

namespace FontaineMazurTheory.Local.Parameters

namespace AtEll

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] (ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ))

def weilAction (j : ℕ) (g : GalK ℚ_[ℓ]) : Module.End (PadicAlgCl ℓ) (n → PeriodRing ℓ) :=
  .pi fun a => ∑ b, ρ g a b • (act g * frob ℓ ^ j).toLinearMap ∘ₗ .proj b

variable (ℓ n) in
def monodromy : Module.End (PadicAlgCl ℓ) (n → PeriodRing ℓ) := (der ℓ).compLeft n

def weilDeligne (H : Subgroup (GalK ℚ_[ℓ])) (ι : PeriodRing ℓ → PadicAlgCl ℓ) : Submodule (PadicAlgCl ℓ) (n → PeriodRing ℓ) :=
  .span _ {d | (∀ g ∈ H, weilAction ρ 0 g d = d) ∧ ∀ c, (∀ g ∈ H, act g c = c) → c • d = ι c • d}

end AtEll

open AtEll in
structure Parameter.MatchesAtEll {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ r : ℕ} [Fact ℓ.Prime]
    {𝔔 : ∀ p, PrimeAbove Ω p} (σ : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ)
    (P : Parameter 𝔔) (p : Nat.Primes) : Prop where
  tempered : ∀ a ∈ P.finite p, a.shift.re = 0
  trace_eq : ∃ (e : Ω →+* PadicAlgCl ℓ) (H : OpenNormalSubgroup (GalK ℚ_[ℓ])) (ι : PeriodRing ℓ → PadicAlgCl ℓ),
    let V g := (ρ (Periods.restrict e g)).val
    let D := weilDeligne V H.toSubgroup ι
    (∀ x : 𝓞 Ω, x ∈ (𝔔 p).ideal ↔ ‖e x‖ < 1) ∧ Module.finrank (PadicAlgCl ℓ) D = r ∧
    ∀ (k j : ℕ) (φ : (𝔔 p).group), 0 < j → HasDegree j φ → ∃ g, Periods.restrict e g = φ ∧
      let kernel := D ⊓ LinearMap.ker (monodromy ℓ (Fin r) ^ k)
      ∃ keeps : ∀ d ∈ kernel, weilAction V j g d ∈ kernel,
        P.traceOn p k j φ = σ (LinearMap.trace _ _ ((weilAction V j g).restrict keeps)) / (√(p : ℕ) : ℝ) ^ (j * w)

def MatchAtEll : Prop :=
  haveI : @IsGalois ℚ _ (AlgebraicClosure ℚ) _ DivisionRing.toRatAlgebra :=
    (fun (F : Type) [Field F] [CharZero F] => (inferInstance : IsGalois F (AlgebraicClosure F))) ℚ
  ∀ (𝔔 : ∀ p, PrimeAbove (AlgebraicClosure ℚ) p) (𝒮 : Set (Parameter 𝔔)) (ℓ : ℕ) [prime : Fact ℓ.Prime]
    (σ : PadicAlgCl ℓ →+* ℂ), IsSystem 𝒮 → MatchesAll σ 𝒮 →
    ∀ (r w : ℕ) (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)), IsIrreducibleArithmetic ρ w → IsDeRham (F := ℚ) ρ →
    ∀ P ∈ 𝒮, P.MatchesAlmostEverywhere σ ρ w → P.MatchesAtEll σ ρ w ⟨ℓ, prime.out⟩

end FontaineMazurTheory.Local.Parameters
