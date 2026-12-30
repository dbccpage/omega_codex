import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.HeightBound.GeometricDefs
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def GEOn : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 12 R₀ ∧
  ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (Tot (g + g) (Option d) e)) (Γ : Subgroup (Sp (g + g)))
  (ρ : Bool → Γ →* Sp g), 2 ≤ X → Size X h → MvPolynomial.X none ∣ h → IsCov (intPolynomialToComplex h) S Γ → InSiegelHalfSpace S → IsConnected S →
  Blk S Γ ρ → (∀ γ ∈ Γ, Cong 4 γ.1 1) → FibreOrbitsLe X S Γ → Ari c₀ X S →
  ∃ r y n β per T, PunctureBranches (intPolynomialToComplex h) S Γ ρ X r y n β per T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : MatrixTensorSquare₂ g ℤ) (K : ℕ) (κ : Fin n → Sp g),
      Adm' 𝔥 (sym (prV false s.2.1)) → IsProj 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      Small (sym (prV false s.2.1)) (X ^ c) ∨ ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → ∀ i,
          ((∃ b, Lim (fun u => prV false (β i u).1) b ∧ Lim (fun u => prV true (β i u).1) (actV (κ i) b)) →
            prV true s.2.1 ≠ actV (κ i) (prV false s.2.1) → ∀ v' : MatrixTensorSquare₂ g ℤ, Frac K c fun γ : Γ =>
              DvdEntries l (AdjointTensor (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * AdjointTensor (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → Frac K c fun γ : Γ =>
            DvdEntries l (adT ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * adT ((ρ false (γ * T i * γ⁻¹)).1 - 1)))

end SiegelZilberPink.SiegelHeightBound
