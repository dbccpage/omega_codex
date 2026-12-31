import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective

open Metric Polynomial ZilberPinkModularCurves ZilberPinkModularCurves.H

noncomputable section

def InClosedFundamentalDomain (z : ℂ) : Prop := 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖
def W0 : Prop :=
  (∀ z : ℂ, 2 ≤ z.im → 2 * Real.pi * z.im - 10 ≤ Real.log ‖modularJComplex₂ z‖) ∧
  (∀ z : ℂ, 2 ≤ z.im → ‖modularJComplex₂ z‖ ≤ ‖deriv modularJComplex₂ z‖) ∧
  (∀ z ∈ UpperHalfPlaneSet₅, modularJComplex₂ z ≠ 0 → modularJComplex₂ z ≠ 1728 → deriv modularJComplex₂ z ≠ 0) ∧
  (∀ x : ℂ, ∃ z, InClosedFundamentalDomain z ∧ modularJComplex₂ z = x) ∧
  (∀ z ∈ UpperHalfPlaneSet₅, dC z ≠ 0) ∧ DifferentiableOn ℂ dC UpperHalfPlaneSet₅ ∧ ∀ z ∈ UpperHalfPlaneSet₅, ∀ e : ℤ, dC (z + e) = dC z
def Reg (G : ℂ[X][X]) (S : Finset ℂ) : Prop :=
  ∀ t, t ∉ S → (∀ l, G.coeff l ≠ 0 → (G.coeff l).eval t ≠ 0) ∧ evalEval t 0 G ≠ 0 ∧
    evalEval t 1728 G ≠ 0 ∧ ∀ y, evalEval t y G = 0 → evalEval t y (derivative G) ≠ 0
def toMv {n : ℕ} (i k : Fin n) (G : ℂ[X][X]) : MvPolynomial (Fin n) ℂ :=
  G.eval₂ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)).toRingHom (MvPolynomial.X k)
def W1 : Prop :=
  ∀ (n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i k : Fin n), p.IsPrime → DegLe δ p → i ≠ k →
    (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) →
      ∃ (G : ℂ[X][X]) (S : Finset ℂ), BiDeg δ G ∧ toMv i k G ∈ p ∧ S.card ≤ 5 * (δ + 1) ^ 2 ∧
        Reg G S ∧ ∀ t : ℂ, G.map (evalRingHom t) ≠ 0
def W2 : Prop :=
  ∀ (Ω : Set ℂ) (Z : ℂ → ℂ → Prop), IsOpen Ω → Convex ℝ Ω →
    (∀ a ∈ Ω, ∃ r > 0, ball a r ⊆ Ω ∧ ∀ u ∈ ball a r, ∀ v, Z u v →
      ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball a r) ∧ s u = v ∧ ∀ w ∈ ball a r, Z w (s w)) →
    (∀ (O : Set ℂ) (s s' : ℂ → ℂ), IsOpen O → IsPreconnected O → O ⊆ Ω →
      DifferentiableOn ℂ s O → DifferentiableOn ℂ s' O → (∀ w ∈ O, Z w (s w)) →
      (∀ w ∈ O, Z w (s' w)) → (∃ u ∈ O, s u = s' u) → ∀ w ∈ O, s w = s' w) →
    ∀ u ∈ Ω, ∀ v, Z u v → ∃ s : ℂ → ℂ, DifferentiableOn ℂ s Ω ∧ s u = v ∧ ∀ w ∈ Ω, Z w (s w)
def W3b : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (Tm : ℂ → ℂ) (Ω : Set ℂ) (β β' : ℂ → ℂ), Reg G S → IsOpen Ω →
    IsPreconnected Ω → DifferentiableOn ℂ Tm Ω → (∀ u ∈ Ω, Tm u ∉ S) → IsUpperHalfPlaneBranchLift G Tm Ω β →
    IsUpperHalfPlaneBranchLift G Tm Ω β' →
      ((∃ u ∈ Ω, β u = β' u) → ∀ u ∈ Ω, β u = β' u) ∧
      ((∃ u ∈ Ω, modularJComplex₂ (β u) = modularJComplex₂ (β' u)) →
        ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ u ∈ Ω, β' u = moebiusActionComplex γ (β u))
def W3a : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (Tm : ℂ → ℂ) (Ω : Set ℂ), Reg G S → IsOpen Ω → Convex ℝ Ω →
    DifferentiableOn ℂ Tm Ω → (∀ u ∈ Ω, Tm u ∉ S) → ∀ u ∈ Ω, ∀ z ∈ UpperHalfPlaneSet₅,
      evalEval (Tm u) (modularJComplex₂ z) G = 0 → ∃ β, IsUpperHalfPlaneBranchLift G Tm Ω β ∧ β u = z
def W4 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i : Fin n) (G : Fin n → ℂ[X][X]) (Ω : Set ℂ)
    (x : ℂ → Fin n → ℂ) (u₀ : ℂ), p.IsPrime → (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ k, k ≠ i → toMv i k (G k) ∈ p) → IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k, k ≠ i → ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ≠ i → evalEval (x u₀ i) (x u₀ k) (derivative (G k)) ≠ 0) → x u₀ ∈ ComplexZeroSet p →
      ∀ u ∈ Ω, x u ∈ ComplexZeroSet p
def W5a : Prop :=
  (∀ (β : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ β (ball c R) →
    (∀ u ∈ ball c R, β u ∈ UpperHalfPlaneSet₅) → ‖deriv β c‖ ≤ 2 * (β c).im / R ∧
      ∀ u, ‖u - c‖ ≤ R / 2 → ‖β u - β c‖ ≤ 4 * (‖u - c‖ / R) * (β c).im) ∧
  (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ), InClosedFundamentalDomain z → ‖moebiusActionComplex γ z - z‖ ≤ z.im / 100 →
    ∃ e : ℤ, ∀ w ∈ UpperHalfPlaneSet₅, moebiusActionComplex (γ ^ 12) w = w + e) ∧
  ∀ (m : ℕ) (s u₀ : ℂ), 1 ≤ m → ∃ L : ℂ → ℂ,
    DifferentiableOn ℂ L (ball (s + ee (m * u₀)) (‖ee (m * u₀)‖ / 2)) ∧
    (∀ t ∈ ball (s + ee (m * u₀)) (‖ee (m * u₀)‖ / 2), s + ee (m * L t) = t ∧
      ‖L t - u₀‖ ≤ ‖t - (s + ee (m * u₀))‖ / ‖ee (m * u₀)‖ / (4 * m)) ∧
    ∀ u, ‖u - u₀‖ ≤ 1 / (64 * m) → L (s + ee (m * u)) = u ∧
      ‖ee (m * u) - ee (m * u₀)‖ ≤ ‖ee (m * u₀)‖ / 4
def Sieg (M : ℕ) (z : ℂ) : Prop := 1 / 2 ≤ z.im ∧ |z.re| ≤ T 3 M
def W5d : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (c : ℂ) (ρ : ℝ) (β : ℂ → ℂ), Big M → BiDeg M G → Reg G S →
    0 < ρ → (∀ t ∈ ball c ρ, t ∉ S) → IsUpperHalfPlaneBranchLift G id (ball c ρ) β →
    (∃ t ∈ ball c (ρ / T 3 M), InClosedFundamentalDomain (β t)) → ∀ t ∈ ball c (ρ / T 3 M), Sieg M (β t)
def Tan (M : ℕ) (s : ℂ) (u : ℂ) : ℂ := s + ee (((12 * M.factorial : ℕ) : ℂ) * u)
def W5m : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ), Big M → BiDeg M G → Reg G S →
    (∀ u ∈ HorizontalStrip a b, Tan M s u ∉ S) → IsUpperHalfPlaneBranchLift G (Tan M s) (HorizontalStrip a b) β →
    (∃ u ∈ Deep a b 100, InClosedFundamentalDomain (β u)) → ∃ e : ℤ, ∀ u ∈ HorizontalStrip a b, β (u + 1) = β u + e
def W5s : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ) (e : ℤ), Big M → BiDeg M G →
    Reg G S → (∀ u ∈ HorizontalStrip a b, Tan M s u ∉ S) → IsUpperHalfPlaneBranchLift G (Tan M s) (HorizontalStrip a b) β →
    (∀ u ∈ HorizontalStrip a b, β (u + 1) = β u + e) → (∃ u ∈ Deep a b ((M : ℝ) ^ 4), InClosedFundamentalDomain (β u)) →
      ∀ u ∈ Deep a b ((M : ℝ) ^ 4), Sieg M (β u)
def W6 : Prop :=
  ∀ (M : ℕ) (S Sg : Finset ℂ), Big M → S.Nonempty → S.card ≤ M → (∀ t ∈ Sg, t ∉ S) →
    ∃ (D : Finset (ℂ × ℝ)) (A : Finset (ℂ × ℝ × ℝ)), D.card ≤ M ^ 7 ∧ A.card ≤ M ^ 7 ∧
      (∀ d ∈ D, 0 < d.2 ∧ ∀ t ∈ ball d.1 d.2, t ∉ S) ∧
      (∀ a ∈ A, 0 < a.2.1 ∧ ∀ t, a.2.1 < ‖t - a.1‖ → ‖t - a.1‖ < a.2.2 → t ∉ S) ∧
      ∀ t ∈ Sg, (∃ d ∈ D, t ∈ ball d.1 (d.2 / M)) ∨
        ∃ a ∈ A, a.2.1 * Real.exp M ≤ ‖t - a.1‖ ∧ ‖t - a.1‖ * Real.exp M ≤ a.2.2
def PolynomialCoverProperty (M : ℕ) {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  ∀ (M' : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
    (Q : ∀ a, J a → MvPolynomial S₀ ℂ) (r η : ℝ), M ≤ M' → Fintype.card ι ≤ M' →
    (∀ a, Fintype.card (J a) ≤ M') → (∀ a α s, (Q a α).degreeOf s ≤ M') → (∀ a, ∃ α, Q a α ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      Cov (fun a u α => MvPolynomial.eval (fun s : S₀ => β u s) (Q a α)) r η U
        (T 22 M' * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)
def IndepOn {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ Q : MvPolynomial S₀ ℂ, Q ≠ 0 → ∃ u ∈ Ω, MvPolynomial.eval (fun s : S₀ => β u s) Q ≠ 0
def W7d : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (c : ℂ) (ρ : ℝ),
    Big M → S₀.card ≤ 4 → 0 < ρ → (∀ k ∈ S₀, BiDeg M (G k)) →
    (∀ k ∈ S₀, IsUpperHalfPlaneBranchLift (G k) id (ball c ρ) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ ball c ρ, modularJComplex₂ (β u k) ≠ 0 ∧ modularJComplex₂ (β u k) ≠ 1728) → IndepOn S₀ β (ball c ρ) →
      PolynomialCoverProperty M S₀ β (ball c (ρ / 16))
def W7s : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (s : ℂ) (a b : ℝ)
    (e : Fin n → ℤ), Big M → S₀.card ≤ 4 → (∀ k ∈ S₀, BiDeg M (G k)) →
    (∀ k ∈ S₀, IsUpperHalfPlaneBranchLift (G k) (Tan M s) (HorizontalStrip a b) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ HorizontalStrip a b, β (u + 1) k = β u k + e k) →
    (∀ k ∈ S₀, ∀ u ∈ HorizontalStrip a b, modularJComplex₂ (β u k) ≠ 0 ∧ modularJComplex₂ (β u k) ≠ 1728) → IndepOn S₀ β (HorizontalStrip a b) →
      PolynomialCoverProperty M S₀ β (Deep a b 2)
def W8 : Prop :=
  ∀ (n : ℕ) (C : Curve n) (S₀ : Finset (Fin n)) (Ω : Set ℂ) (β : ℂ → Fin n → ℂ) (i : Fin n),
    (∀ P : Piece n, Over P C → Indep P S₀) → IsOpen Ω → IsPreconnected Ω →
    (∀ k, DifferentiableOn ℂ (fun u => β u k) Ω) → (∀ u ∈ Ω, ∀ k, β u k ∈ UpperHalfPlaneSet₅) →
    (∀ u ∈ Ω, modularJTuple₂ (β u) ∈ C.V) → (∀ k, k ∉ C.S → ∃ w, ∀ u ∈ Ω, β u k = w) →
    (∃ u ∈ Ω, ∃ u' ∈ Ω, modularJComplex₂ (β u i) ≠ modularJComplex₂ (β u' i)) → IndepOn S₀ β Ω
structure Model (M : ℕ) {n : ℕ} (C : Curve n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) :
    Prop where
  mem : i ∈ C.S
  GApplyEq : G i = X - Polynomial.C X
  bideg : ∀ k ∈ C.S, BiDeg M (G k)
  reg : ∀ k ∈ C.S, Reg (G k) S
  zero : ∀ k ∈ C.S, ∀ x ∈ C.V, evalEval (x i) (x k) (G k) = 0
  fib : ∀ k ∈ C.S, ∀ t : ℂ, (G k).map (evalRingHom t) ≠ 0
  ne : S.Nonempty
  card : S.card ≤ M ^ 4
  onv : ∀ (Ω : Set ℂ) (x : ℂ → Fin n → ℂ) (u₀ : ℂ), IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k ∈ C.S, ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ∉ C.S → ∀ u ∈ Ω, x u k = C.c k) → x u₀ i ∉ S → x u₀ ∈ C.V → ∀ u ∈ Ω, x u ∈ C.V
def W9m : Prop :=
  ∀ (M n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (C : Curve n) (i : Fin n), Big M → n ≤ M →
    δ ≤ M → p.IsPrime → DegLe δ p → C.V = ComplexZeroSet p →
    (∀ k, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) → i ∈ C.S →
      ∃ G S, Model M C i G S
def W9g : Prop :=
  ∀ (M n : ℕ) (C : Curve n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (Tm : ℂ → ℂ)
    (Ω U : Set ℂ), Big M → n ≤ M → Model M C i G S → IsOpen Ω → Convex ℝ Ω → U ⊆ Ω →
    DifferentiableOn ℂ Tm Ω → (∀ u ∈ Ω, Tm u ∉ S) →
      ∃ Bs : Finset (ℂ → Fin n → ℂ), Bs.card ≤ M ^ M ∧
        (∀ β ∈ Bs, (∀ k ∈ C.S, IsUpperHalfPlaneBranchLift (G k) Tm Ω (fun u => β u k)) ∧
          (∀ k, k ∉ C.S → ∃ w, ∀ u, β u k = w) ∧ (∀ u ∈ Ω, modularJTuple₂ (β u) ∈ C.V) ∧
          ∃ u ∈ U, ∀ k, InClosedFundamentalDomain (β u k)) ∧
        ∀ x ∈ C.V, ∀ u ∈ U, x i = Tm u → ∃ β ∈ Bs, x = modularJTuple₂ (β u)
def IsSiegelPiece (M : ℕ) {n : ℕ} (S S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  (∀ u ∈ U, ∀ k, Sieg M (β u k)) ∧ (∀ k, k ∉ S → ∃ w, ∀ u ∈ U, β u k = w) ∧ PolynomialCoverProperty M S₀ β U
def W9 : Prop :=
  ∀ (M n : ℕ) (C : Curve n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (S₀ : Finset (Fin n))
    (Sg : Finset (Fin n → ℂ)), Big M → n ≤ M → Model M C i G S → S₀ ⊆ C.S → S₀.card ≤ 4 →
    (∀ P : Piece n, Over P C → Indep P S₀) → (∀ x ∈ Sg, x ∈ C.V) →
      ∃ (V0 : Finset (Fin n → ℂ)) (Ps : Finset ((ℂ → Fin n → ℂ) × Set ℂ)),
        V0.card ≤ exponentialTower 5 M ∧ Ps.card ≤ exponentialTower 5 M ∧ (∀ P ∈ Ps, IsSiegelPiece M C.S S₀ P.1 P.2) ∧
        ∀ x ∈ Sg, x ∈ V0 ∨ ∃ P ∈ Ps, ∃ u ∈ P.2, x = modularJTuple₂ (P.1 u)

def H4n : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (Sg : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ Sg, τ u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (∀ u ∈ Sg, ∀ k₀, 0 < (τ u k₀).im) →
    (∀ u ∈ Sg, MobiusRel (matrixAtSlot 0 (x u)) (τ u i) (τ u k)) →
    (∀ u ∈ Sg, MobiusRel (matrixAtSlot 1 (x u)) (τ u i') (τ u k')) →
    (i = k → ∀ u ∈ Sg, NotScalar (matrixAtSlot 0 (x u))) → (i' = k' → ∀ u ∈ Sg, NotScalar (matrixAtSlot 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → State z δ (Sg : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (S0 S i k i' k') ℂ,
        (∃ α ∈ MonomialExponentsOn J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ Sg, ∑ α ∈ MonomialExponentsOn J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : S0 S i k i' k' => τ u s) (Q α) * intMonomial (x u) α = 0
def H6n : Prop :=
  ∀ (M δ' m : ℕ) (ε : ℝ), Big M → 1 ≤ δ' → δ' ≤ M → m ≤ M → 1 / (M : ℝ) ≤ ε →
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T₀ : ℕ) (U : Set ℂ)
      (c : (J' : IndexSubsets (z - 1)) → ℂ → MonomialType J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : IndexSubsets (z - 1), Fintype.card (MonomialType J'.1 δ') ≤ m) → exponentialTower 4 M ≤ T₀ →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T₀ : ℝ)) → RelOn z δ' c x U →
      Class c ((T₀ : ℝ) ^ (-ε) / T 3 M) ((T₀ : ℝ) ^ (-(2 * (EightfoldAuxiliaryExponent δ' ε : ℝ) + 2))) U →
        State (z - 1) (EightfoldAuxiliaryExponent δ' ε) U x
def MatrixEntryBound : Prop :=
  ∀ (B X : ℝ) (z w : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), 1 ≤ B → 1 ≤ X → 1 / 2 ≤ z.im → |z.re| ≤ B →
    1 / 2 ≤ w.im → |w.re| ≤ B → MobiusRel g z w → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ 100 * B ^ 2 * X ^ 2
def H8n : Prop :=
  ∀ (M n h : ℕ) (β : ℂ → Fin n → ℂ) (U : Set ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    Big M → 1 ≤ h → h ≤ M → IsSiegelPiece M S (S0 S i k i' k') β U →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ X : ℝ, 1 ≤ X → ∀ Sg : Finset ℂ, (∀ u ∈ Sg, u ∈ U ∧
      ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
        MobiusRel g (β u i) (β u k) ∧ MobiusRel g' (β u i') (β u k') ∧
        (i = k → NotScalar g) ∧ (i' = k' → NotScalar g')) →
      (Sg.card : ℝ) ≤ T 30 M * X ^ ((1 : ℝ) / h)
def E3n : Prop := W9m → W9 → H8n → DoublySpecialPointCount

def LargeGaloisOrbitBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x → IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) y →
          (minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x).natDegree ≤ m → (minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) y).natDegree ≤ m →
            ¬ IsCMValue x → ModRel N x y → (N : ℝ) ≤ (2 * A * m) ^ kap B) ∧
        ∀ x : ℂ, IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x → (minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x).natDegree ≤ m → IsCMValue x →
          IsCMValueDiscriminantLe ((2 * A * m) ^ kap B) x ∧
            ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ kap B ∧ ModRel N x x
def ZilberPinkAndreOortOfCount : Prop := DoublySpecialPointCount → LargeGaloisOrbitBound → ZPn ∧ EffectiveAndreOortCurvesOfAbc

end

end ModularCurvesEffective
