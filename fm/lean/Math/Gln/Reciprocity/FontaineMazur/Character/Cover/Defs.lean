import Gln.Reciprocity.FontaineMazur.Character.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Curve

open MeasureTheory

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime] {Q K : Type} [Group Q] [Group K] [SheetGroup K]

def HasCurve (law : Cover.FrobeniusLaw K) : Prop :=
  ∃ (Λ : DepthSpace) (P : PrimeDepths Λ) (V : Cover.Places P law) (F : Cover.Form K) (G : Ground Λ), G.HasCurve V F

structure IsList (bad : Finset ℕ) (q : Gal(Ω/ℚ) →* Q) (w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ)
    (list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)) : Prop where
  ell_mem : ℓ ∈ bad
  onto : Function.Surjective q
  isOpen : IsOpen (q.ker : Set Gal(Ω/ℚ))
  inertia_le : inertiaOutside Ω bad ≤ q.ker
  finite : list.Finite
  member : ∀ τ ∈ list, ∃ H, q.ker ≤ H ∧ IsArithmetic bad H (w τ) τ ∧ IsIrreducibleTrace H τ
  conj_mem : ∀ τ ∈ list, ∀ γ, (fun g => τ (γ⁻¹ * g * γ)) ∈ list
  weight_conj : ∀ τ ∈ list, ∀ γ, w (fun g => τ (γ⁻¹ * g * γ)) = w τ

structure IsCover (σ : PadicAlgCl ℓ →+* ℂ) (bad : Finset ℕ) (q : Gal(Ω/ℚ) →* Q) (w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ)
    (list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)) (law : Cover.FrobeniusLaw K) (π : K →* Q)
    (f : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → K → ℂ) : Prop where
  onto : Function.Surjective π
  isOpen : IsOpen (π.ker : Set K)
  hasCurve : HasCurve law
  continuous : ∀ τ ∈ list, Continuous (f τ)
  finite : ∀ τ ∈ list, FiniteDimensional ℂ (translates (f τ))
  finrank_le : ∀ τ ∈ list, Module.finrank ℂ (translates (f τ)) ≤ Module.finrank (PadicAlgCl ℓ) (translates τ)
  conj : ∀ τ ∈ list, ∀ κ γ, π κ = q γ → ∀ k, f (fun g => τ (γ⁻¹ * g * γ)) k = f τ (κ⁻¹ * k * κ)
  frobenius : ∀ p, ∀ᵐ k ∂law.measure p, ∃ φ, IsGoodFrobenius bad p φ ∧ π k = q φ ∧
    ∀ τ ∈ list, ∀ i : ℕ, f τ (k ^ i) = σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w τ)

end FontaineMazurTheory.Character
