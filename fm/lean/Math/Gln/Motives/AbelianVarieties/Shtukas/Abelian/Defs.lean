import Gln.Motives.Shtukas.AbelianVarieties.Statement.Moduli

noncomputable section
namespace ShtukaTheory.Abelian
open Matrix Polynomial
open scoped Matrix.Norms.Elementwise

structure WeightOne (ℓ : ℕ) [Fact ℓ.Prime] where
  H : Subgroup GalQ
  isOpen : IsOpen (H : Set GalQ)
  d : ℕ
  pos : 0 < d
  ρ : H →* Matrix (Fin d) (Fin d) ℚ_[ℓ]
  continuous : Continuous ρ
  semisimple : IsSemisimpleRing (Algebra.adjoin ℚ_[ℓ] (Set.range ρ))
  p₀ : ℕ
  lt_p₀ : ℓ < p₀
  unramified {p v σ} : IsPrimeOver p v → p₀ ≤ p → IsFrob v 1 σ → ∃ h : σ ∈ H, ρ ⟨σ, h⟩ = 1
  weil {p v f} {σ : H} : IsPrimeOver p v → p₀ ≤ p → IsFrob v (p ^ f) σ →
    ∃ P : ℤ[X], (ρ σ).charpoly = P.map (Int.castRingHom _) ∧ ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = p ^ f

namespace WeightOne
variable {ℓ : ℕ} [Fact ℓ.Prime] (V : WeightOne ℓ)

abbrev E := Algebra.adjoin ℚ_[ℓ] (Set.range V.ρ)

def Connected : Prop := ∀ (P : MvPolynomial (Fin V.d × Fin V.d) ℚ_[ℓ]) (U : Set V.H), IsOpen U → U.Nonempty →
  (∀ σ ∈ U, P.eval (fun i => V.ρ σ i.1 i.2) = 0) → ∀ σ, P.eval (fun i => V.ρ σ i.1 i.2) = 0

def Occurs : Prop := ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra K Qbar) (A : AbelianVariety K) (n : ℕ)
  (τ : Representation ℚ_[ℓ] Gal(Qbar/K) (Fin n → ℚ_[ℓ])) (f : (Fin V.d → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin n → ℚ_[ℓ]),
  Nonempty (TateModule A τ) ∧ Function.Injective f ∧
    ∀ σ : Gal(Qbar/K), ∃ γ : V.H, (∀ a, σ a = γ.1 a) ∧ ∀ a, f (V.ρ γ *ᵥ a) = τ σ (f a)

structure Matches {g : ℕ} (X : Family ℓ g) (x : Fin X.m → Qbar) (K : IntermediateField ℚ Qbar) (S : Finset ℕ) (B δ : ℝ)
    (φ : V.E →ₗ[ℚ_[ℓ]] Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℚ_[ℓ]) : Prop where
  on : X.IsPointOfBase x
  mem (i) : x i ∈ K
  finite : FiniteDimensional ℚ K
  le : K.fixingSubgroup ≤ V.H
  degree : Module.finrank ℚ K ≤ B
  height : height x ≤ B
  conductor : ∑ p ∈ S, Real.log p ≤ B
  integral {p v} (i) : IsPrimeOver p v → p ∉ S → v (x i) ≤ 1
  unramified {p v σ} : IsPrimeOver p v → p ∉ S → IsFrob v 1 σ → σ ∈ K.fixingSubgroup
  bounded (a) : ‖φ a‖ ≤ B * ‖a.1‖
  faithful (a) : ‖a.1‖ ≤ B * ‖φ a‖
  one : ‖φ 1 - 1‖ ≤ δ
  mul (a b) : ‖φ (a * b) - φ a * φ b‖ ≤ δ * ‖a.1‖ * ‖b.1‖
  conj (σ : V.H) (a b : V.E) : σ.1 ∈ K.fixingSubgroup → V.ρ σ * a = b * V.ρ σ →
    ‖(X.gal σ x).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * φ a - φ b * (X.gal σ x).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])‖ ≤ δ * ‖a.1‖
  commutant (u : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℚ_[ℓ]) (ε : ℝ) : δ * ‖u‖ ≤ ε → (∀ a, ‖u * φ a - φ a * u‖ ≤ ε * ‖a.1‖) →
    ∀ σ ∈ K.fixingSubgroup,
      ‖(X.gal σ x).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * u - u * (X.gal σ x).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])‖ ≤ B * ε

def Glued (M : Moduli ℓ) : Prop := ∃ g, 0 < g ∧ ∀ κ : ℕ, ∃ x K S B φ, (κ : ℝ) + 2 ≤ B ∧
  V.Matches (M.family g) x K S B (B ^ κ)⁻¹ φ

end WeightOne
end ShtukaTheory.Abelian
