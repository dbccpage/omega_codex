import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Defs
import Gln.Reciprocity.FontaineMazur.Local.Transport.LogarithmicConductor
import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Main
import Gln.Reciprocity.FontaineMazur.Windows.Defs

open MeasureTheory FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] {p : Nat.Primes} (σ : PadicAlgCl ℓ →+* ℂ)

def WeilDeligne.IsTransported {𝔓 : PrimeAbove Ω p} {n : Type} [Fintype n] [DecidableEq n] (W : WeilDeligne 𝔓 (PadicAlgCl ℓ) n)
    (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) : Prop :=
  ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} [Registers G] (T : Tower K Ω G) {X r}
    {U : K → Matrix (Fin r) (Fin r) ℂ}, Window.HasWindows G T.places X → T.LogConductor → T.Realises σ ⊤ w τ U →
    ∀ {α ω μ}, σ α = (√(p : ℕ) : ℝ) ^ w * ω → ‖ω‖ = 1 → W.HasMultiplicity α μ →
      ∀ᵐ v, T.prime v = p → μ ≤ Module.finrank ℂ (localEigenspace (T.kernel v) p U ω)

structure LocalFunctor (𝔓 : PrimeAbove Ω p) where
  domain : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)
  trace : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ → 𝔓.group → PadicAlgCl ℓ
  add : ∀ {τ τ'}, IsTrace ⊤ τ → IsTrace ⊤ τ' → τ + τ' ∈ domain → τ ∈ domain ∧
    ∀ j φ, 0 < j → HasDegree j φ → trace (τ + τ') j φ = trace τ j φ + trace τ' j φ
  mul : ∀ {τ τ'}, τ ∈ domain → τ' ∈ domain → τ * τ' ∈ domain ∧
    ∀ j φ, 0 < j → HasDegree j φ → trace (τ * τ') j φ = trace τ j φ * trace τ' j φ
  permutation : ∀ H : Subgroup Gal(Ω/ℚ), IsOpen (H : Set Gal(Ω/ℚ)) → (fun g => (fixedCount H g : PadicAlgCl ℓ)) ∈ domain ∧
    ∀ j φ, 0 < j → HasDegree j φ → trace (fun g => fixedCount H g) j φ = fixedCount H φ.val
  tate : ∃ ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ], Periods.IsCohomologyOf ⟨1, 0, 0, 0, (p : ℕ)⟩ ρ ∧
    (fun g => algebraMap _ (PadicAlgCl ℓ) (ρ g).trace) ∈ domain ∧ ∀ j φ, 0 < j → HasDegree j φ →
      trace (fun g => algebraMap _ _ (ρ g).trace) j φ = 1 + (p : ℕ) ^ j ∧ trace (fun g => algebraMap _ _ (ρ g).det) j φ = (p : ℕ) ^ j
  transport : ∀ {bad w τ}, IsArithmetic bad ⊤ w τ → IsIrreducibleTrace ⊤ τ → τ ∈ domain →
    ∃ (r : ℕ) (W : WeilDeligne 𝔓 (PadicAlgCl ℓ) (Fin r)), W.IsTransported σ w τ ∧
      ∀ j φ, 0 < j → HasDegree j φ → trace τ j φ = W.trace j φ

end FontaineMazurTheory.Local.Parameters
