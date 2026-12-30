import Gln.GaussianModel.Foundations.Zeros.Energy
import Gln.GaussianModel.Foundations.Zeros.Statement

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set ArithmeticFunction
open Complex (I)
open scoped ContDiff
variable {Z : Flow}

def zetaOrder (t : ℝ) : ℕ := analyticOrderNatAt riemannZeta (1 / 2 + t * I)

def tilde (A : ℝ → ℝ) (t : ℝ) : ℂ := ∫ ξ : ℝ, A ξ * Complex.exp ((1 / 2 + t * I) * ξ)

def primeMeasure : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun ξ => .ofReal (1 - Real.exp (-2 * ξ))⁻¹) +
  .sum fun n : ℕ => ENNReal.ofReal (vonMangoldt n) • .dirac (Real.log n)

class Riemann : Prop where
  summable : Summable fun t : ℝ => zetaOrder t / (1 + t ^ 2)
  centre : zetaOrder 0 = 0
  explicit {A : ℝ → ℝ} : ContDiff ℝ ∞ A → HasCompactSupport A → tsupport A ⊆ Ioi 0 →
    HasSum (fun t => zetaOrder t * tilde A t) ((∫ ξ, A ξ) + (∫ ξ, Real.exp ξ * A ξ) - ∫ ξ, A ξ ∂primeMeasure : ℝ)
  narrow {χ : ℝ → ℝ} : ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ ε > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∑' t, zetaOrder t * ‖tilde (fun ξ => χ (ξ / r)) t‖ ^ 2 ≤ Real.log r⁻¹ * r * ((∫ ξ, χ ξ ^ 2) + ε)

def Periodic (κ : Measure Z) : Prop := ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → ∃ (ℓ : ℝ) (k : ℕ), Real.log p = k * ℓ ∧
  ∀ j : ℕ, 0 < j → .ofReal (ℓ * (1 - C * Real.exp (-(j * ℓ)))) ≤ κ {z | Z.pos z = j * ℓ}

def FiniteLoss (κ : Measure Z) : Prop :=
  Summable fun n : ℕ => max (vonMangoldt n - κ.real {z | Z.pos z = Real.log n}) 0 / √n

class LossIsFinite : Prop where
  out {Z : Flow} {𝓔 : Energy Z} {κ} : 𝓔.Crosses κ → Periodic κ → FiniteLoss κ

structure URep (Z : Flow) where
  ι : Type
  [fintype : Fintype ι]
  [dec : DecidableEq ι]
  hom : Z →* Matrix ι ι ℂ
  continuous : Continuous hom
  unitary (z) : hom z⁻¹ = star (hom z)
  real (t) : hom (Z.real t) = 1

attribute [instance] URep.fintype URep.dec

def URep.char (σ : URep Z) (z : Z) : ℂ := (σ.hom z).trace

def URep.Irreducible (σ : URep Z) : Prop := Nonempty σ.ι ∧ ∀ M, (∀ z, Commute M (σ.hom z)) → ∃ c : ℂ, M = c • 1

def Irr (Z : Flow) : Set (Z → ℂ) := URep.char '' {σ | σ.Irreducible}

def trace (χ : Z → ℂ) (t : ℝ) (A : Z → ℝ) : ℂ := ∫ z, A z * Complex.exp ((1 / 2 + t * I) * Z.pos z) * χ z

def normSq (χ : Z → ℂ) (t : ℝ) (A : Z → ℝ) : ℝ := (trace χ t (conv (transpose A) A)).re

structure Spectrum (Z : Flow) where
  m : (Z → ℂ) → ℝ → ℝ
  irr {χ t} : m χ t ≠ 0 → χ ∈ Irr Z
  one_le {χ t} : m χ t ≠ 0 → 1 ≤ m χ t
  conj (χ t) : m (star χ) (-t) = m χ t
  summable (χ) : Summable fun t => m χ t / (1 + t ^ 2)
  zeta (t) : m 1 t = zetaOrder t

def Spectrum.τ (S : Spectrum Z) (A : Z → ℝ) : ℝ := (∑' π : (Z → ℂ) × ℝ, S.m π.1 π.2 * (trace π.1 π.2 A).re) / 2

structure Spectrum.Gives (S : Spectrum Z) (𝓔 : Energy Z) : Prop where
  hasSum {A} : 𝓔.Fin A → HasSum (fun π : (Z → ℂ) × ℝ => S.m π.1 π.2 * normSq π.1 π.2 A) (2 * 𝓔.E A)
  fin {A} : IsOpenProfile A → Summable (fun π : (Z → ℂ) × ℝ => S.m π.1 π.2 * normSq π.1 π.2 A) → 𝓔.Fin A

class EnergyFormula : Prop where
  out {Z : Flow} {𝓔 : Energy Z} {κ} : 𝓔.Crosses κ → FiniteLoss κ → ∃ S : Spectrum Z, S.Gives 𝓔

def flowTestFunctions (Z : Flow) : Submodule ℝ (Z → ℝ) := .span ℝ {f | ∃ (φ : ℝ → ℝ) (σ : URep Z) (M : Matrix σ.ι σ.ι ℂ),
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ f = fun z => φ (Z.pos z) * (M * σ.hom z).trace.re}

def Spectrum.Integral (S : Spectrum Z) : Prop := ∀ χ t, ∃ n : ℕ, S.m χ t = n

def Full (κ : Measure Z) : Prop := (κ.map Z.pos).restrict (Ioi 0) = primeMeasure

class IsFull : Prop where
  out {Z : Flow} {𝓔 : Energy Z} {κ} {S : Spectrum Z} : 𝓔.Crosses κ → S.Gives 𝓔 → Full κ

def Frobenius (κ : Measure Z) (N : ℕ) (θ : ℕ → Z) : Prop := ∀ p : ℕ, p.Prime → N ≤ p →
  Z.pos (θ p) = Real.log p ∧ ∀ j : ℕ, 0 < j → .ofReal (Real.log p) ≤ κ (conjugatesOf (θ p ^ j))

structure EulerProducts (N : ℕ) (θ : ℕ → Z) : Prop where
  hasLFunctions₂ : Statement.HasLFunctions N fun p => (⟨Z.phase (θ p), Z.pos_phase _⟩ : Z.ker)
  chebotarev (f : Z → ℝ) : Continuous f → HasCompactSupport f → (∀ x y, f (x * y) = f (y * x)) →
    Tendsto (fun x => ∑' p : Nat.Primes, Real.log p.1 / p.1 * f (θ p.1 * Z.real (-x))) atTop (𝓝 (∫ z, f z))

class GivesEulerProducts : Prop where
  out {Z : Flow} {𝓔 : Energy Z} {κ} {S : Spectrum Z} {N} {θ : ℕ → Z} :
    𝓔.Crosses κ → S.Gives 𝓔 → S.Integral → Frobenius κ N θ → EulerProducts N θ

end GaussianFoundations.Zeros
