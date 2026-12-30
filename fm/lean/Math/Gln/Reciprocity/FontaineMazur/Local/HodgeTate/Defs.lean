import Gln.Reciprocity.FontaineMazur.Character.Galois

noncomputable section

open FontaineMazurTheory.Character
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Hodge

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime]

def Divides (m : ℕ) (H : Subgroup Gal(Ω/ℚ)) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) : Prop :=
  ∃ bad, ∀ p φ, IsGoodFrobenius bad p φ → ∀ i : ℕ, φ ^ i ∈ H → ∀ α ∈ eigenvalues τ (φ ^ i), IsIntegral ℤ (α / p ^ (i * m))

def exterior {G L : Type} [Group G] [Field L] (k : ℕ) (τ : G → L) (g : G) : L := (eigenvalues τ g).esymm k

structure IsPolygon (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (h : Multiset ℕ) : Prop where
  card : τ 1 = h.card
  divides_iff : ∀ k m, Divides m ⊤ (exterior k τ) ↔ ∀ s ∈ h.powersetCard k, m ≤ s.sum

def HasTracesIn (E : Subfield (PadicAlgCl ℓ)) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) : Prop :=
  ∃ bad, ∀ p φ, IsGoodFrobenius bad p φ → ∀ i : ℕ, τ (φ ^ i) ∈ E

def Covers {ι : Type} (E : Subfield (PadicAlgCl ℓ)) (σ : ι → PadicAlgCl ℓ →+* ℂ) : Prop :=
  ∀ σ' : PadicAlgCl ℓ →+* ℂ, ∃ j, (∀ x ∈ E, σ' x = σ j x) ∨ ∀ x ∈ E, σ' x = conj (σ j x)

variable (Ω) in
structure Hecke (E : Subfield (PadicAlgCl ℓ)) (σ₀ : PadicAlgCl ℓ →+* ℂ) where
  {ι κ : Type}
  [fintypeι : Fintype ι]
  [fintypeκ : Fintype κ]
  card_le : 2 * Fintype.card ι ≤ Fintype.card κ
  σ : ι → PadicAlgCl ℓ →+* ℂ
  base : ι
  σ_base : σ base = σ₀
  covers : Covers E σ
  bad : Finset ℕ
  H : Subgroup Gal(Ω/ℚ)
  w : ℕ
  χ : κ → Gal(Ω/ℚ) → PadicAlgCl ℓ
  arithmetic : ∀ t, IsArithmetic bad H w (χ t)
  one : ∀ t, χ t 1 = 1
  values : ∀ t, HasTracesIn E (χ t)
  conjugate : ∀ t t', ∃ γ, ∀ g, χ t' g = χ t (γ⁻¹ * g * γ)
  not_divides : ∀ t, ¬Divides 1 H (χ t)
  divides : ∀ {t t'}, t ≠ t' → Divides 1 H (χ t * χ t')

attribute [instance] Hecke.fintypeι Hecke.fintypeκ

end FontaineMazurTheory.Local.Hodge
