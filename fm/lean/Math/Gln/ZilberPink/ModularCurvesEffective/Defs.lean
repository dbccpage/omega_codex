import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Statement
import Gln.ZilberPink.ModularCurves.Analysis.Statements
import Gln.ZilberPink.ModularCurves.LocalCount.Statements
import Gln.ZilberPink.ModularCurves.Counting.Statements
import Gln.ZilberPink.ModularCurves.GeneralField.ReductionStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective

open Metric Polynomial ZilberPinkModularCurves

noncomputable section

def Big (M : ℕ) : Prop := 65536 ≤ M
def T (k M : ℕ) : ℝ := (exponentialTower k M : ℝ)

def BiDeg (e : ℕ) (P : ℂ[X][X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ e ∧ ∀ l, (P.coeff l).natDegree ≤ e
def Alg (e : ℕ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball 0 1) ∧
    ∃ P, BiDeg e P ∧ ∀ t ∈ ball (0 : ℂ) 1, evalEval t (g t) P = 0
def cubicExponentConstant (e : ℕ) : ℝ := 2 ^ (10 * (e + 1) ^ 3)
def Far (S : Finset ℂ) (d : ℝ) (t : ℂ) : Prop := ∀ s ∈ S, d ≤ ‖t - s‖

def Z1a : Prop :=
  (∀ e e' g, e ≤ e' → Alg e g → Alg e' g) ∧
  (∀ e g g', (∀ t ∈ ball (0 : ℂ) 1, g' t = g t) → Alg e g → Alg e g') ∧
  (∀ c : ℂ, Alg 1 (fun _ => c)) ∧
  (∀ e g (c : ℂ), 1 ≤ e → Alg e g → Alg e (fun t => c * g t)) ∧
  (∀ e g, Alg e g → (∀ t ∈ ball (0 : ℂ) 1, g t ≠ 0) → Alg e (fun t => (g t)⁻¹)) ∧
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (c : ℂ) (ρ : ℝ), 0 < ρ → BiDeg e P →
    DifferentiableOn ℂ g (ball c ρ) → (∀ t ∈ ball c ρ, evalEval t (g t) P = 0) →
      Alg e (fun t => g (c + ρ * t))
def Z1b : Prop :=
  ∀ e f g, 2 ≤ e → Alg e f → Alg e g →
    Alg (e ^ 7) (fun t => f t + g t) ∧ Alg (e ^ 7) (fun t => f t - g t) ∧
      Alg (e ^ 7) (fun t => f t * g t) ∧ Alg (e ^ 7) (deriv f)
def Z2a : Prop :=
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (t : ℂ) (d : ℝ), 0 < d → BiDeg e P →
    DifferentiableOn ℂ g (ball t d) → (∀ w ∈ ball t d, evalEval w (g w) P = 0) →
    (∀ l, P.coeff l ≠ 0 → ∀ w ∈ ball t d, (P.coeff l).eval w ≠ 0) →
      ‖deriv g t‖ ≤ cubicExponentConstant e / d * ‖g t‖
def Z2b : Prop :=
  ∀ e g, Alg e g → ∃ S : Finset ℂ, S.card ≤ e * (e + 1) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → Far S d t → ‖deriv g t‖ ≤ cubicExponentConstant e / d * ‖g t‖

def FractionFreeSchurComplement {ι κ : Type} (U : ι → κ → ℂ → ℂ) (i : ι) (j : κ) : ι → κ → ℂ → ℂ :=
  fun a b t => U a b t * U i j t - U a j t * U i b t
def GoodAt {ι κ : Type} (C : ℝ) (t : ℂ) : ℕ → (ι → κ → ℂ → ℂ) → Prop
  | 0, U => ∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖
  | k + 1, U => (∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖) ∧
      ∀ i j, GoodAt C t k (FractionFreeSchurComplement U i j)
def Z3 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k : ℕ) (C : ℝ) (t : ℂ) (U : ι → κ → ℂ → ℂ) (d : ι → ℂ),
    0 ≤ C → Fintype.card ι ≤ k → Fintype.card κ ≤ n → GoodAt C t k U →
      ∃ (B₁ : ι → ι → ℂ) (B₂ : κ → κ → ℂ),
        (∀ a, ∑ a', ‖B₁ a a'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        (∀ b, ∑ b', ‖B₂ b b'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        ∀ a b, d a * deriv (U a b) t =
          ∑ a', B₁ a a' * (d a' * U a' b t) + ∑ b', d a * U a b' t * B₂ b' b
def Z4 : Prop :=
  ∀ (κ : Type) [Fintype κ] (n r : ℕ) (v : ℕ → κ → ℂ → ℂ) (N : κ → κ → ℂ) (t : ℂ) (C : ℝ)
    (h : Fin r → ℂ), Fintype.card κ ≤ n → r ≤ n → 1 ≤ C → (∀ a b, ‖N a b‖ ≤ C) →
    (∀ i < r, ∀ b, v (i + 1) b t = deriv (v i b) t + ∑ a, v i a t * N a b) →
    GoodAt C t r (fun i : Fin r => v i) →
    LinearIndependent ℂ (fun i : Fin r => fun b => v i b t) →
    (∀ b, v r b t = ∑ i, h i * v i b t) →
      ∀ i, ‖h i‖ ≤ (2 ^ (10 * (n + 1) ^ 2) * C) ^ n
def Z5a : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k e : ℕ) (U : ι → κ → ℂ → ℂ), 2 ≤ e →
    Fintype.card ι ≤ n → Fintype.card κ ≤ n → (∀ a b, Alg e (U a b)) →
      ∃ S : Finset ℂ, S.card ≤ (n ^ 2 + 1) ^ (k + 1) * (e ^ 49 ^ k + 1) ^ 2 ∧
        ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → Far S d t →
          GoodAt (cubicExponentConstant (e ^ 49 ^ k) / d) t k U
def Sol {κ : Type} [Fintype κ] (N : κ → κ → ℂ → ℂ) (Y : κ → ℂ → ℂ) : Prop :=
  ∀ a, DifferentiableOn ℂ (Y a) (ball 0 1) ∧
    ∀ t ∈ ball (0 : ℂ) 1, deriv (Y a) t = ∑ b, N a b t * Y b t
def ScalarDifferentialInequality (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 3 / 4 → Far S d t →
    ‖iteratedDeriv r f t‖ ≤ ((M : ℝ) / d) ^ M * ∑ i ∈ Finset.range r, ‖iteratedDeriv i f t‖
def IsBoundedAlgebraicSystem {κ : Type} [Fintype κ] (M : ℕ) (N : κ → κ → ℂ → ℂ) : Prop :=
  Fintype.card κ ≤ M ∧ (∀ a b, Alg M (N a b)) ∧ ∃ S : Finset ℂ, S.card ≤ M ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → Far S d t → ∀ a b, ‖N a b t‖ ≤ M / d
def Z5 : Prop :=
  ∀ (M : ℕ) (κ : Type) [Fintype κ] (N : κ → κ → ℂ → ℂ) (a₀ : κ), Big M → IsBoundedAlgebraicSystem M N →
    ∃ (r : ℕ) (S : Finset ℂ), 1 ≤ r ∧ r ≤ M ∧ S.card ≤ exponentialTower 6 M ∧
      ∀ Y, Sol N Y → ScalarDifferentialInequality (exponentialTower 6 M) r S (Y a₀)
def Dbl (K q : ℝ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ m : ℝ, (∀ t ∈ closedBall c (ρ / q), ‖f t‖ ≤ m) → ∀ t ∈ closedBall c ρ, ‖f t‖ ≤ K * m
def Z6 : Prop :=
  ∀ (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ), Big M → 1 ≤ r → r ≤ M → S.card ≤ M →
    DifferentiableOn ℂ f (ball 0 1) → ScalarDifferentialInequality M r S f → Dbl (T 3 M) 32 f 0 (1 / 2)
def dC (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)
def N2 (a b : ℂ) : Fin 2 → Fin 2 → ℂ := ![![0, a], ![-b / 144, a / 3 - b / 2]]
def Z7a : Prop :=
  ∀ β : ℂ → ℂ, DifferentiableOn ℂ β (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, β t ∈ UpperHalfPlaneSet₅) →
    (∀ t ∈ ball (0 : ℂ) 1, modularJComplex₂ (β t) ≠ 0 ∧ modularJComplex₂ (β t) ≠ 1728) →
      ∃ Y Y' : Fin 2 → ℂ → ℂ,
        Sol (fun a b t => N2 (deriv (fun s => modularJComplex₂ (β s)) t / modularJComplex₂ (β t))
          (deriv (fun s => modularJComplex₂ (β s)) t / (modularJComplex₂ (β t) - 1728)) a b) Y ∧
        Sol (fun a b t => N2 (deriv (fun s => modularJComplex₂ (β s)) t / modularJComplex₂ (β t))
          (deriv (fun s => modularJComplex₂ (β s)) t / (modularJComplex₂ (β t) - 1728)) a b) Y' ∧
        ∀ t ∈ ball (0 : ℂ) 1, Y 0 t ^ 12 = dC (β t) ∧ Y' 0 t = β t * Y 0 t
def Z7b : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (N : ι → Fin 2 → Fin 2 → ℂ → ℂ), Big M →
    Fintype.card ι ≤ M → (∀ j, IsBoundedAlgebraicSystem M (N j)) →
      ∃ N' : (ι → Fin 2) → (ι → Fin 2) → ℂ → ℂ, IsBoundedAlgebraicSystem (exponentialTower 3 M) N' ∧
        ∀ Y : ι → Fin 2 → ℂ → ℂ, (∀ j, Sol (N j) (Y j)) → Sol N' (fun a t => ∏ j, Y j (a j) t)
def IsUpperHalfPlaneBranchLift (G : ℂ[X][X]) (Tm : ℂ → ℂ) (Ω : Set ℂ) (β : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ β Ω ∧ (∀ u ∈ Ω, β u ∈ UpperHalfPlaneSet₅) ∧ ∀ u ∈ Ω, evalEval (Tm u) (modularJComplex₂ (β u)) G = 0
def fQ {ι : Type} [Fintype ι] (E : ℕ) (Q : MvPolynomial ι ℂ) (β : ι → ℂ → ℂ) (u : ℂ) : ℂ :=
  MvPolynomial.eval (fun k => β k u) Q * ∏ k, dC (β k u) ^ E
def Z7 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (G : ι → ℂ[X][X]) (β : ι → ℂ → ℂ) (c : ℂ) (ρ : ℝ)
    (Q : MvPolynomial ι ℂ), Big M → Fintype.card ι ≤ 4 → 0 < ρ → (∀ k, BiDeg M (G k)) →
    (∀ k, IsUpperHalfPlaneBranchLift (G k) id (ball c ρ) (β k)) →
    (∀ k, ∀ t ∈ ball c ρ, modularJComplex₂ (β k t) ≠ 0 ∧ modularJComplex₂ (β k t) ≠ 1728) → (∀ k, Q.degreeOf k ≤ M) →
      Dbl (T 14 M) 32 (fQ M Q β) c (ρ / 2)
def Z8 : Prop :=
  ∀ (M : ℕ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ), Big M → 0 < ρ → DifferentiableOn ℂ f (ball c (2 * ρ)) →
    (∃ t ∈ closedBall c ρ, f t ≠ 0) → Dbl M 4 f c ρ → ZilberPinkModularCurves.A.TaylorDomination M ((M : ℝ) ^ 3) ρ f c

def V1 : Prop :=
  ∀ (M μ : ℕ) (κ : ℝ), Big M → μ ≤ M → 1 ≤ κ → κ ≤ M →
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (ζ0 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball ζ0 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball ζ0 (ZilberPinkModularCurves.A.theta μ κ * ρ), ZilberPinkModularCurves.A.TaylorDomination μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball ζ0 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      Cov c r η (ball ζ0 (ZilberPinkModularCurves.A.theta μ κ * ρ / 2)) (T 3 M * r⁻¹ ^ 2 * Real.log (1 / η))
def V2 : Prop :=
  (∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (P : ∀ a, J a → ℂ[X])
      (R r η : ℝ), Big M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
      (∀ a α, (P a α).natDegree ≤ M) → (∀ a, ∃ α, P a α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      Cov (fun a u α => (P a α).eval u) r η (ball 0 R) (T 4 M * r⁻¹ ^ 2 * Real.log (1 / η))) ∧
  (∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), r ≤ 1 / 4 → 0 ≤ η → η ≤ 1 / 4 →
      (∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - F a u‖ ≤ η / 8 * ‖F a u‖) →
      Cov F r (η / 2) U N → Cov c r η U N) ∧
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), (∀ u ∈ U, ∀ a, ∃ l : ℂ, F a u = l • c a u) →
      Cov F r η U N → Cov c r η U N
def HorizontalStrip (α β : ℝ) : Set ℂ := {u | α < u.im ∧ u.im < β}
def Deep (α β L : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ α + L ≤ u.im ∧ u.im ≤ β - L}
def Per (α β : ℝ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (HorizontalStrip α β) ∧ ∀ u ∈ HorizontalStrip α β, φ (u + 1) = φ u
def fc (φ : ℂ → ℂ) (y : ℝ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, φ (x + y * Complex.I) * ee (-(k : ℂ) * (x + y * Complex.I))
def V3 : Prop :=
  ∀ (α β : ℝ) (φ : ℂ → ℂ), Per α β φ → ∀ y, α < y → y < β →
    (∀ y', α < y' → y' < β → ∀ k, fc φ y' k = fc φ y k) ∧
    (∀ u ∈ HorizontalStrip α β, HasSum (fun k : ℤ => fc φ y k * ee ((k : ℂ) * u)) (φ u)) ∧
    ∀ (k : ℤ) (w : ℂ) (m : ℝ), (k ≠ 0 ∨ w = 0) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖φ (x + y * Complex.I) - w‖ ≤ m) →
        ‖fc φ y k‖ * Real.exp (-2 * Real.pi * k * y) ≤ m
def IsQuasiPeriodicPolynomial (d : ℕ) (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ φ : Fin (d + 1) → ℂ → ℂ, (∀ i, Per α β (φ i)) ∧ ∀ u ∈ HorizontalStrip α β, f u = ∑ i : Fin (d + 1), u ^ (i : ℕ) * φ i u
def DblSt (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, α + 1 ≤ u.im → u.im ≤ β - 1 → Dbl M 4 f u ρ
def CubicIndexInterval (M : ℕ) : Finset ℤ := Finset.Icc (-((M : ℤ) ^ 3)) ((M : ℤ) ^ 3)
def exponentialPolynomialSum (M : ℕ) (P : ℤ → ℂ[X]) (u : ℂ) : ℂ := ∑ k ∈ CubicIndexInterval M, (P k).eval u * ee ((k : ℂ) * u)
def V4a : Prop :=
  ∀ (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ), Big M → 1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → IsQuasiPeriodicPolynomial M α β f →
    DblSt M α β ρ f → ∃ P : ℤ → ℂ[X], (∀ k, (P k).natDegree ≤ M) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ u ∈ Deep α β ((M : ℝ) ^ 5 + Real.log (1 / η)), ∀ m : ℝ,
        (∀ w ∈ closedBall u (ρ / 4), ‖f w‖ ≤ m) →
          ∀ w ∈ closedBall u (ρ / 4), ‖f w - exponentialPolynomialSum M P w‖ ≤ η * m
def V4b : Prop :=
  ∀ (M : ℕ) (J : Type) [Fintype J] (P : J → ℤ → ℂ[X]) (η : ℝ), Big M → Fintype.card J ≤ M →
    (∀ α k, (P α k).natDegree ≤ M) → (∃ α, ∃ k ∈ CubicIndexInterval M, P α k ≠ 0) → 0 < η → η ≤ 1 →
      ∃ Y : Finset ℝ, Y.card ≤ M ^ 8 ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 →
        (∀ y ∈ Y, (M : ℝ) ^ 5 + Real.log (1 / η) ≤ |u.im - y|) →
          ∃ k ∈ CubicIndexInterval M, (fun α => (P α k).eval u) ≠ 0 ∧
            (∀ α, ‖exponentialPolynomialSum M (P α) u - (P α k).eval u * ee ((k : ℂ) * u)‖ ≤
              η * (‖fun α => (P α k).eval u‖ * ‖ee ((k : ℂ) * u)‖)) ∧
            ∀ α, ∀ w ∈ closedBall u 1, ‖exponentialPolynomialSum M (P α) w‖ ≤
              Real.exp ((M : ℝ) ^ 4) * (‖fun α => (P α k).eval u‖ * ‖ee ((k : ℂ) * u)‖)
def V5 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (Ω U : Set ℂ) (z : ℂ) (R ρ r η : ℝ), Big M → Fintype.card ι ≤ M →
    (∀ a, Fintype.card (J a) ≤ M) → IsOpen Ω → IsPreconnected Ω → 0 < ρ → 0 ≤ R →
    (∀ a α, DifferentiableOn ℂ (fun u => c a u α) Ω) → (∀ a, ∃ α, ∃ u ∈ Ω, c a u α ≠ 0) →
    U ⊆ closedBall z R → (∀ u ∈ U, ball u (3 * ρ) ⊆ Ω) →
    (∀ u ∈ U, ∀ ζ ∈ ball u ρ, ∀ a α, Dbl M 4 (fun w => c a w α) ζ ρ) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      Cov c r η U ((R / ρ + 1) ^ 2 * T 5 M * r⁻¹ ^ 2 * Real.log (1 / η))
def V4 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (α β ρ r η : ℝ), Big M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
    1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → (∀ a i, IsQuasiPeriodicPolynomial M α β (fun u => c a u i)) →
    (∀ a i, DblSt M α β ρ (fun u => c a u i)) → (∀ a, ∃ i, ∃ u ∈ HorizontalStrip α β, c a u i ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      Cov c r η (Deep α β 2) (T 7 M * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)

end

end ModularCurvesEffective
