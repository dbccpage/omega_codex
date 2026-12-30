import Gln.GaussianModel.Foundations.Statement.Towers

noncomputable section
namespace GaussianFoundations.Motives
open Filter MeasureTheory NumberField Set
open Integers (PrimePlace placesOver HoldsForMostPlaces)
open Rules (IsOpenProfile comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {ℓ r : ℕ} [Fact ℓ.Prime]

namespace Curve

def colour (c : Curve D Z) (x : PrimePlace L) : Z.ker := ⟨Z.phase (c.frob x), Z.pos_phase _⟩

def HasAngles (c : Curve D Z) (S : System ℓ r) : Prop := ∃ (n : ℕ) (π : Z.ker →ₜ* Matrix.unitaryGroup (Fin n) ℂ),
  HoldsForMostPlaces D fun x => spectrum ℂ (π (c.colour x)).1 = {z | z ∈ S.angles x.1}

def HasTraces (c : Curve D Z) (S : System ℓ r) : Prop := ∃ (φ : Z.ker → ℂ) (s : Set ℕ), IsRationalCharacter φ ∧ Sparse s ∧
  ∀ p : Nat.Primes, p.1 ∉ s → ∀ᵐ v ∂placesOver D p, ∀ σ, IsFrobenius p σ → ∀ k : ℕ,
    ∃ t : ℤ, (S.ρ σ ^ k).trace = t ∧ t = (((p : ℝ) ^ (k * S.β) : ℝ) : ℂ) * φ (c.colour (p, v) ^ k)

def HasLFunctions (c : Curve D Z) : Prop := ∃ g : Nat.Primes → Z.ker, (∀ p ∈ c.good, ∀ᵐ v ∂placesOver D p, IsConj (g p) (c.colour (p, v))) ∧
  ∀ (n : ℕ) (π : Z.ker →ₜ* Matrix (Fin n) (Fin n) ℂ), ∃ (k : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f {s | 0 < s.re} ∧
    (∀ s, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
    ∀ s : ℂ, 1 < s.re → HasProd (fun p : c.good => (1 - (p.1.1 : ℂ) ^ (-s) • π (g p)).det⁻¹) (f s / (s - 1) ^ k)

structure OfField (c : Curve D Z) (F : Frobenii D) (bad : Finset Nat.Primes) (C : ℝ) (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E]
    (e : Z.ker ≃* (E ≃ₐ[ℚ] E)) : Prop where
  good (p : Nat.Primes) : p ∉ bad → ¬(p.1 : ℤ) ∣ discr E → p ∈ c.good
  frob (p : Nat.Primes) : p ∉ bad → ¬(p.1 : ℤ) ∣ discr E → ∀ᵐ v ∂placesOver D p, ∀ x : E, e (c.colour (p, v)) x = F (p, v) x
  energy (ξ g) : ∀ h > 0, ∀ ι ∈ Ioc (0 : ℝ) (1 / 2),
    c.energy (stripOf h ξ ι g) ≤ .ofReal (C * h * comass (stripOf h ξ ι g) * (genus E + Real.log ι⁻¹))

structure Covers (c : Curve D Z) (c' : Curve D Z') (q : Onto Z Z') : Prop where
  frob : ∀ p ∈ c.good ∩ c'.good, ∀ᵐ v ∂placesOver D p, q (c.frob (p, v)) = c'.frob (p, v)
  energy {ψ} : IsOpenProfile ψ → c.energy (ψ ∘ q) = c'.energy ψ

end Curve

variable (F : Frobenii D) (bad : Finset Nat.Primes) (𝒞 : ∀ Z : Flow, Set (Curve D Z))

def Frobenii.HasCurves : Prop := ∃ C : ℝ, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E], ∃ Z, ∃ c ∈ 𝒞 Z, ∃ e, c.OfField F bad C E e

structure Frobenii.EnoughCurves : Prop where
  lie {Z c} : c ∈ 𝒞 Z → Z.Lie
  numberFields : F.HasCurves bad 𝒞
  composita {Z₁ Z₂ c₁ c₂} : c₁ ∈ 𝒞 Z₁ → c₂ ∈ 𝒞 Z₂ → ∃ Z, ∃ c ∈ 𝒞 Z, ∃ q₁ q₂, c.Covers c₁ q₁ ∧ c.Covers c₂ q₂ ∧
    (∀ z, q₁ z = 1 → q₂ z = 1 → z = 1) ∧ c₁.good ∩ c₂.good ⊆ c.good
  recurrence {A} : Recurrent D A → ∃ (Z : Flow) (θ : PrimePlace L → Z) (x : Z → L.Sub Unit),
    Measurable θ ∧ (∀ ω, Z.pos (θ ω) = Real.log ω.1) ∧ Equidistributed D θ ∧ IsCode D θ x ∧
    (∃ z : ℝ → Z, Continuous z ∧ (∀ s t, z (s + t) = z s * z t) ∧ ∀ ξ, Z.pos (z ξ) = ξ ∧ A ξ = x (z ξ)) ∧
    (∀ ε > 0, ∃ (Z' : Flow) (q : Onto Z Z') (y : Z' → L.Sub Unit), Z'.Lie ∧ IsCode D (q ∘ θ) y ∧ ∀ z, dist (x z) (y (q z)) ≤ ε) ∧
    ∀ (Z' : Flow) (q : Onto Z Z'), Z'.Lie → ∃ c ∈ 𝒞 Z', ∀ ε > 0, HoldsForMostPlaces D fun ω => dist (c.frob ω) (q (θ ω)) ≤ ε

def System.HasCurve (S : System ℓ r) : Prop := ∃ (Z : Flow) (c : Curve D Z), Z.Lie ∧ c.HasAngles S ∧
  ((∀ Z, ∀ c ∈ 𝒞 Z, c.OneClass) → c.OneClass ∧ c.HasTraces S) ∧ ((∀ Z, ∀ c ∈ 𝒞 Z, c.HasLFunctions) → c.HasLFunctions ∧ S.ObeysRiemann)

end GaussianFoundations.Motives
