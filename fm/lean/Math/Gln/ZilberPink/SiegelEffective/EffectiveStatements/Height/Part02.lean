import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.HeightBound.PunctureStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def EffectiveEquivarianceBound : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ SiegelEffective.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ siegel g, (∀ (γ : Sp g) x, hq (act γ.1 τ) (spR ℝ γ *ᵥ x) = hq τ x) ∧
  (∀ B, 1 ≤ B → Bd B (cx τ) → Bd (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ siegel g,
    (∀ (B μ : ℝ) (A : Mat g ℝ), 0 ≤ μ → Bd B (cx τ) → Bd B (cx τ') → (∀ x, hq τ' (A *ᵥ x) ≤ μ ^ 2 * hq τ x) →
      Bd (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : Sp g, Eqv κ (act γ.1 τ) (act γ.1 τ')) ∧
      (∀ B, Bd B (cx τ) → Bd (κ * B) (cx τ')) ∧
      ∀ (B : ℝ) (γ : Sp g), τ' = act γ.1 τ → Bd B (cx τ) → Bd (C * B * κ) γ.1 ∧ Bd (C * B * κ) (γ⁻¹).1
def BPn : Prop := ∀ R₀ : ℕ, SiegelEffective.Big R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 0 R₀ ∧
  ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → Size X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := ray r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ UpperHalfPlaneSet₃, eval (ray r y u) (intPolynomialToComplex h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → Most (intPolynomialToComplex h) b o') ∧ eval o D ≠ 0 ∧ (zer (intPolynomialToComplex h) b o).Finite ∧
    (zer (intPolynomialToComplex h) b o).Nonempty ∧ ((zer (intPolynomialToComplex h) b o).ncard : ℝ) ≤ X ∧ IsSeparatedBounded (zer (intPolynomialToComplex h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → RatPt (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def EffectiveTopologicalBound : Prop := ∀ (g c₀ : ℕ), ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 4 R₀ ∧
  ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (Tot (g + g) (Option d) e)) (Γ : Subgroup (Sp (g + g)))
  (ρ : Bool → Γ →* Sp g), 2 ≤ X → Size X h → MvPolynomial.X none ∣ h → IsCov (intPolynomialToComplex h) S Γ → InSiegelHalfSpace S → IsConnected S →
  Blk S Γ ρ → (∀ γ ∈ Γ, Cong 4 γ.1 1) → FibreOrbitsLe X S Γ → Ari c₀ X S →
  ∃ r y n β per T A a τ₀, PunctureBranches (intPolynomialToComplex h) S Γ ρ X r y n β per T ∧ Gd c₀ ρ (projectionDatum S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : Sp g, Bd (Real.exp (X ^ c)) (cx (act α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (act (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, Lim (fun u => prV j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)

end SiegelZilberPink.SiegelHeightBound
