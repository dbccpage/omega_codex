import Mathlib
import Gln.ZilberPink.Siegel.AxSchanuel.Statements.Part04
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace HypothesesPart1.AS
open Matrix Complex Filter Topology Metric SiegelZilberPink SiegelZilberPink.AxSchanuelOnArc
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Lift {G : ℕ} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
    (β : ℂ → Tot G d e) : Prop where
  an : AnalyticOnNhd ℂ β UpperHalfPlaneSet₃
  mem : ∀ u ∈ UpperHalfPlaneSet₃, β u ∈ S
  tame : ∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
def Little (φ : ℂ → ℝ) : Prop := ∀ ε > 0, ∃ Y : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → Y ≤ u.im → φ u ≤ ε * u.im
def Expo (F : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)

def FINL : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f UpperHalfPlaneSet₃ →
    (∀ u ∈ UpperHalfPlaneSet₃, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → Fib G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ ∧ ∀ u ∈ UpperHalfPlaneSet₃, (f u, β u) ∈ S) ∧
      ∀ u ∈ UpperHalfPlaneSet₃, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = actF γ (β u)
def CoversAndMonodromyDef8 : Prop := J2g → C2e → FINL
def CoversAndMonodromyDef23 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → IsPreconnected S → ∀ φ : Tot G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, actF γ p.2) = φ p) →
    (∀ (β : ℂ → Tot G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ lap (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → Little fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def CoversAndMonodromyDef24 : Prop := C2b → C2c → K2 → FINL → CoversAndMonodromyDef23
def RAT : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (f : (d → ℂ) → ℂ), h ≠ 0 →
  AnalyticOnNhd ℂ f {w | MvPolynomial.eval w h ≠ 0} →
    (∀ a : ℂ → d → ℂ, AnalyticOnNhd ℂ a UpperHalfPlaneSet₃ → (∀ u ∈ UpperHalfPlaneSet₃, MvPolynomial.eval (a u) h ≠ 0) →
      (∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, ‖a u‖ ≤ C * Real.exp (C * u.im) ∧
        ‖MvPolynomial.eval (a u) h‖⁻¹ ≤ C * Real.exp (C * u.im)) → Expo fun u => f (a u)) →
    ∃ (N : ℕ) (P : MvPolynomial d ℂ), ∀ w, MvPolynomial.eval w h ≠ 0 →
      MvPolynomial.eval w h ^ N * f w = MvPolynomial.eval w P
def CoversAndMonodromyDef36 : Prop := C2o → RAT
def NashCoversAndMonodromyDef31 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → ∀ F : Tot G d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ F p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, actF γ p.2) = F p) → (∀ β, Lift h S β → Expo fun u => F (β u)) →
    AlgOn S Prod.fst F
def NashCoversAndMonodromyDef32 : Prop := J2g → C2o → FINL → RAT → NashCoversAndMonodromyDef31
def JUL : Prop := ∀ k : ℂ → ℂ, DifferentiableOn ℂ k UpperHalfPlaneSet₃ → (∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, |(k u).im| ≤ C * (1 + u.im)) →
  Little fun u => |(k u).re|
def CoversAndMonodromyDef20 : Prop := K3a → JUL
def K3s : Prop := ∀ (g : ℕ) (β : ℂ → SymmetricCoordinateSpace g), AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ → Set.MapsTo β UpperHalfPlaneSet₃ (HS g) →
  ∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, (∀ p, ‖β u p‖ ≤ C * kap u) ∧ ∀ i j, |SiegelComplexStructureOfCoords (β u) i j| ≤ C * kap u
def K3s_of : Prop := J1 → J2 → J3 → K3a → K3s
def SQ : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] (H K : ℂ → Matrix p p ℝ)
  (y q : ℂ → Matrix p r ℝ) (u0 : ℂ), MatrixAnalyticOnNhd ℝ H {u0} → MatrixAnalyticOnNhd ℝ K {u0} → MatrixAnalyticOnNhd ℝ y {u0} → MatrixAnalyticOnNhd ℝ q {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, entrywiseDirectionalDeriv ℝ H u w = H u * entrywiseDirectionalDeriv ℝ K u (I * w) ∧
      H u * entrywiseDirectionalDeriv ℝ y u w = entrywiseDirectionalDeriv ℝ q u (I * w)) →
    0 ≤ lap (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 ∧
    (lap (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 = 0 → entrywiseDirectionalDeriv ℝ y u0 1 = 0)
def SQ_of : Prop := U1 → SQ

end HypothesesPart1.AS
