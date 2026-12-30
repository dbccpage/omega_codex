import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.TowerArithmetic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

structure KhovanskiiChain (X : Type) where
  U : Set X
  G : Set (X → ℝ)

inductive Pol {X : Type} (C : KhovanskiiChain X) : ℕ → (X → ℝ) → Prop
  | const (c : ℝ) : Pol C 0 (fun _ => c)
  | gen {g : X → ℝ} : g ∈ C.G → Pol C 1 g
  | add {d : ℕ} {f g : X → ℝ} : Pol C d f → Pol C d g → Pol C d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : X → ℝ} : Pol C d f → Pol C e g → Pol C (d + e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : X → ℝ} : d ≤ e → Pol C d f → Pol C e f
  | congr {d : ℕ} {f g : X → ℝ} : (∀ x ∈ C.U, g x = f x) → Pol C d f → Pol C d g

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def IsChainPolynomialMap {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (C : KhovanskiiChain X) (d : ℕ) (F : X → V) : Prop :=
  ∀ l : V →L[ℝ] ℝ, Pol C d (fun x => l (F x))
def IsRegularZero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X) (F : X → V) (x : X) : Prop :=
  x ∈ U ∧ F x = 0 ∧ Function.Bijective (fderiv ℝ F x)
def Cnt (C : KhovanskiiChain X) (d b : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (F : X → V),
    IsChainPolynomialMap C d F → ∀ Z : Finset X, (∀ x ∈ Z, IsRegularZero C.U F x) → Z.card ≤ b
def KhovanskiiChain.ext {X : Type} (C : KhovanskiiChain X) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] : KhovanskiiChain (X × W) :=
  ⟨C.U ×ˢ univ, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ l : W →L[ℝ] ℝ, h = fun p => l p.2}⟩
def HasKhovanskiiBound (C : KhovanskiiChain X) (b : ℕ → ℕ) : Prop :=
  ∀ (M : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    finrank ℝ X + finrank ℝ W ≤ M → Cnt (C.ext W) M (b M)
def KhovanskiiChain.loc {X : Type} (C : KhovanskiiChain X) (g : X → ℝ) : KhovanskiiChain X :=
  ⟨{x | x ∈ C.U ∧ g x ≠ 0}, insert (fun x => (g x)⁻¹) C.G⟩
def KhovanskiiChain.adj {X : Type} (C : KhovanskiiChain X) (r : X → ℂ) : KhovanskiiChain X :=
  ⟨C.U, insert (fun x => (r x).re) (insert (fun x => (r x).im) C.G)⟩
def KhovanskiiChain.prod {X Y : Type} (C : KhovanskiiChain X) (D : KhovanskiiChain Y) : KhovanskiiChain (X × Y) :=
  ⟨C.U ×ˢ D.U, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ g ∈ D.G, h = fun p => g p.2}⟩
def Smooth (C : KhovanskiiChain X) : Prop := IsOpen C.U ∧ ∀ g ∈ C.G, ContDiffOn ℝ 1 g C.U
structure Nice (C : KhovanskiiChain X) (α : ℕ) (ξ : X → X →L[ℝ] X) : Prop where
  smooth : Smooth C
  bij : ∀ x ∈ C.U, Function.Bijective (ξ x)
  frame : ∀ g ∈ C.G, ∀ e : X, Pol C α (fun x => fderiv ℝ g x (ξ x e))
  existsProperExhaustion : ∃ ρ, Pol C α ρ ∧ (∀ x ∈ C.U, 0 ≤ ρ x) ∧ ∀ R : ℝ, IsCompact {x | x ∈ C.U ∧ ρ x ≤ R}
  sep : ∀ x ∈ C.U, ∀ ζ : X, ζ ≠ 0 → ∃ g ∈ C.G, fderiv ℝ g x ζ ≠ 0
structure IsFirstIntegral (C : KhovanskiiChain X) (α : ℕ) (ξ : X → X →L[ℝ] X) (K : ℕ) (c : X → ℂ) : Prop where
  diff : ContDiffOn ℝ 1 c C.U
  ex : ∃ (μ : X → ℂ) (A : X → X →L[ℝ] ℂ) (k : ℕ) (g : Fin k → X → ℝ), k ≤ α ∧
    DifferentiableOn ℝ μ C.U ∧ (∀ x ∈ C.U, μ x ≠ 0 ∧ ∀ ζ, fderiv ℝ c x ζ = μ x * A x ζ) ∧
    (∀ e : X, IsChainPolynomialMap C α (fun x => A x (ξ x e))) ∧ (∀ i, Pol C α (g i) ∧ ∀ x ∈ C.U, |g i x| ≤ K) ∧
    ∀ x ∈ C.U, ∀ ζ, |(fderiv ℝ μ x ζ / μ x).im| ≤ ∑ i, |fderiv ℝ (g i) x ζ|
end

def K1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : KhovanskiiChain X),
    (Smooth C → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (F : X → V), IsChainPolynomialMap C d F → ContDiffOn ℝ 1 F C.U) ∧
    (∀ α ξ d f, Nice C α ξ → Pol C d f → ∀ e, Pol C (d + α) (fun x => fderiv ℝ f x (ξ x e))) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (L : X → X →L[ℝ] V), (∀ e, IsChainPolynomialMap C d (fun x => L x e)) →
      (finrank ℝ V = finrank ℝ X → ∃ J, Pol C (finrank ℝ X * d) J ∧
        ∀ x, J x ≠ 0 ↔ Function.Bijective (L x)) ∧
      (finrank ℝ V + 1 = finrank ℝ X → ∃ t : X → X, IsChainPolynomialMap C (finrank ℝ X * d) t ∧
        ∀ x, L x (t x) = 0 ∧ (Function.Surjective (L x) ↔ t x ≠ 0))) ∧
    (∀ d (f : X → ℂ), IsChainPolynomialMap C d f ↔ Pol C d (fun x => (f x).re) ∧ Pol C d (fun x => (f x).im)) ∧
    (∀ d (f : X → ℝ), IsChainPolynomialMap C d f ↔ Pol C d f) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (d e : ℕ) (L : X → X →L[ℝ] V) (t : X → X),
      (∀ v, IsChainPolynomialMap C d (fun x => L x v)) → IsChainPolynomialMap C e t → IsChainPolynomialMap C (d + e) (fun x => L x (t x))) ∧
    ∀ d e (f g : X → ℂ), IsChainPolynomialMap C d f → IsChainPolynomialMap C e g → IsChainPolynomialMap C (d + e) (fun x => f x * g x)
def K2a : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : KhovanskiiChain X) (D : KhovanskiiChain Y) (b : ℕ → ℕ),
    (∀ (φ : Y → X) (e : ℕ), 1 ≤ e → Smooth C → IsOpen D.U → MapsTo φ D.U C.U → InjOn φ D.U →
      (∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y)) →
      (∀ h ∈ D.G, ∃ f, Pol C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) → HasKhovanskiiBound C b → HasKhovanskiiBound D (fun M => b (e * M))) ∧
    (Smooth C → HasKhovanskiiBound C b → HasKhovanskiiBound (C.ext Y) b) ∧
    (Smooth C → HasKhovanskiiBound C b → ∀ M, finrank ℝ X ≤ M → Cnt C M (b M)) ∧
    ∀ (n : ℕ) (O : Fin n → Set X), C.U ⊆ ⋃ i, O i → (∀ i, HasKhovanskiiBound ⟨C.U ∩ O i, C.G⟩ b) →
      HasKhovanskiiBound C (fun M => n * b M)
def K2b : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : KhovanskiiChain X)
    (b : ℕ → ℕ) (e : ℕ), Smooth C →
    (∀ (r : X → ℂ) (p : X × ℂ → ℂ), ContDiffOn ℝ 1 r C.U → IsChainPolynomialMap (C.ext ℂ) e p →
      (∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x))) →
      HasKhovanskiiBound C b → HasKhovanskiiBound (C.adj r) (fun M => b (M + e + 2))) ∧
    (∀ g, Pol C e g → HasKhovanskiiBound C b → HasKhovanskiiBound (C.loc g) (fun M => b (M + e + 3))) ∧
    ∀ (r : X → ℂ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (F : X → V), IsChainPolynomialMap (C.adj r) e F →
      ∃ F' : X × ℂ → V, IsChainPolynomialMap (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x)
def K2c : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : KhovanskiiChain X) (α : ℕ)
    (ξ : X → X →L[ℝ] X), 2 ≤ α → Nice C α ξ →
    (∀ e g, Pol C e g → Nice (C.loc g) (α + e + 2) ξ ∧
      ∀ K c, IsFirstIntegral C α ξ K c → IsFirstIntegral (C.loc g) (α + e + 2) ξ K c) ∧
    Nice (C.ext Y) α (fun p => (ξ p.1).prodMap (ContinuousLinearMap.id ℝ Y)) ∧
    ∀ (D : KhovanskiiChain Y) (η : Y → Y →L[ℝ] Y), Nice D α η →
      Nice (C.prod D) α (fun p => (ξ p.1).prodMap (η p.2)) ∧
      ∀ K c, IsFirstIntegral D α η K c → IsFirstIntegral (C.prod D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2)
def K3 : Prop := HasKhovanskiiBound (⟨univ, ∅⟩ : KhovanskiiChain (Fin 0 → ℂ)) (fun M => (M + 2) ^ (4 * (M + 1) ^ 2))
def Lift {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X)
    (H : X → V) (v d : V) (a b : ℝ) (σ : ℝ → X) : Prop :=
  ContinuousOn σ (Icc a b) ∧ ∀ t ∈ Icc a b, σ t ∈ U ∧ H (σ t) = v + t • d
def IsLocalDiffeomorphismOn {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (U : Set X) (H : X → V) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, Function.Bijective (fderiv ℝ H x)
def K4a : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V),
    IsLocalDiffeomorphismOn U H →
    (∀ (a b : ℝ) (σ σ' : ℝ → X), ContinuousOn σ (Icc a b) → ContinuousOn σ' (Icc a b) →
      (∀ t ∈ Icc a b, σ t ∈ U ∧ σ' t ∈ U ∧ H (σ t) = H (σ' t)) → (∃ t ∈ Icc a b, σ t = σ' t) →
        ∀ t ∈ Icc a b, σ t = σ' t) ∧
    (∀ v d a b σ, Lift U H v d a b σ → ∀ t ∈ Ioo a b, ∃ ζ, HasDerivAt σ ζ t ∧ fderiv ℝ H (σ t) ζ = d) ∧
    ∀ Kc : Set X, IsCompact Kc → Kc ⊆ U → ∃ ε > 0, ∀ x ∈ Kc, ∃ s : V → X,
      ContinuousOn s (ball (H x) ε) ∧ s (H x) = x ∧ ∀ v ∈ ball (H x) ε, s v ∈ U ∧ H (s v) = v
def TransversalRayLifting : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V)
    (ρ : X → ℝ) (R₀ : ℝ) (ι : Type) [Fintype ι] (p : ι → X) (d : ι → V), IsLocalDiffeomorphismOn U H →
    ContDiffOn ℝ 1 ρ U → (∀ R : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ R}) →
    (∀ i, p i ∈ U ∧ ρ (p i) ≤ R₀ ∧ d i ≠ 0) →
      ∃ R, R₀ < R ∧ R < R₀ + 1 ∧ ∀ i, ∃ (τ : ℝ) (σ : ℝ → X), 0 < τ ∧ Lift U H (H (p i)) (d i) 0 τ σ ∧
        σ 0 = p i ∧ ρ (σ τ) = R ∧ ∃ ζ, fderiv ℝ H (σ τ) ζ = d i ∧ fderiv ℝ ρ (σ τ) ζ ≠ 0
def K5 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : KhovanskiiChain X) (M b : ℕ)
    (ξ : X → X →L[ℝ] X) (F : X → V) (u : X → ℝ) (E : Finset X), Nice C M ξ → Cnt C M b →
    IsChainPolynomialMap C M F → IsLocalDiffeomorphismOn C.U (fun x => (F x, u x)) → (∀ x ∈ E, x ∈ C.U ∧ F x = 0) →
      ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b ∧
        (∀ j, Lift C.U (fun x => (F x, u x)) (0, 0) (0, 1) (a j) (a' j) (σ j)) ∧
        ∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x
def K6 : Prop :=
  ∀ (a b V B ε : ℝ) (G : ℕ) (κ κ' κ'' : ℝ → ℂ) (Φ Φ' : ℝ → ℝ) (E : Fin G → Finset ℝ), 0 < ε → 0 ≤ V →
    0 ≤ B → (∀ t ∈ Ioo a b, HasDerivAt κ (κ' t) t ∧ HasDerivAt κ' (κ'' t) t ∧ κ' t ≠ 0 ∧
      HasDerivAt Φ (Φ' t) t ∧ |(κ'' t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ V ∧ ‖κ t‖ ≤ B) →
    (∀ g, ∀ t ∈ E g, t ∈ Ioo a b ∧ (κ t * Complex.exp (-((g : ℝ) / G : ℝ) * Complex.I)).im = 0) →
    (∀ g, ∀ t ∈ E g, ∀ t' ∈ E g, t < t' → ∃ s ∈ Icc t t', ε ≤ ‖κ s - κ t‖) →
      (∑ g, ((E g).card : ℝ)) ≤ (16 * V + 4) * (2 * G + 16 * B / ε + 8)
def K7 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : KhovanskiiChain X) (M K : ℕ) (b : ℕ → ℕ)
    (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V) (Z : Finset X), 10 ≤ M → 1 ≤ K → finrank ℝ X ≤ M →
    Monotone b → HasKhovanskiiBound C b → Nice C M ξ → IsFirstIntegral C M ξ K c → IsChainPolynomialMap C M F →
    (∀ x ∈ Z, IsRegularZero C.U (fun y => (F y, c y)) x) → Z.card ≤ K * M ^ 4 * b (M ^ 10)
def K8 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : KhovanskiiChain X) (D : KhovanskiiChain ℂ)
    (K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (η : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (r : ℂ → ℂ)
    (g : ℂ × ℂ → ℝ) (c : ℂ × ℂ → ℂ), 1 ≤ K → Monotone b → Nice C 30 ξ → Smooth D →
    ContDiffOn ℝ 1 r D.U → Pol (D.ext ℂ) 2 g →
    Nice ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).loc g).G⟩ 30 η →
    IsFirstIntegral ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).loc g).G⟩ 30 η K c →
    (∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0 ∧
      Function.Bijective (fderiv ℝ (fun y => c (z, y)) (r z))) →
    HasKhovanskiiBound (C.prod D) b → HasKhovanskiiBound (C.prod (D.adj r)) (fun M => K * (M + 30) ^ 4 * b ((M + 30) ^ 11))
def Base (D : KhovanskiiChain ℂ) (n : ℕ) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : KhovanskiiChain X) (b : ℕ → ℕ),
    Smooth C → Monotone b → HasKhovanskiiBound C b → HasKhovanskiiBound (C.prod D) (fun M => b (M + n))
def K2d : Prop :=
  (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : KhovanskiiChain X) (α : ℕ)
    (ξ : X → X →L[ℝ] X),
    (∀ α', α ≤ α' → Nice C α ξ → Nice C α' ξ) ∧
    (∀ r : X → ℂ, Nice C α ξ → ContDiffOn ℝ 1 r C.U →
      (∀ e, IsChainPolynomialMap (C.adj r) α (fun x => fderiv ℝ r x (ξ x e))) → Nice (C.adj r) α ξ) ∧
    ∀ e g, Smooth C → Pol C e g → Nice (C.loc g) α ξ → Nice ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.loc g).G⟩ α ξ) ∧
  (∀ (U : Set ℂ) (x : ℂ → ℂ), IsOpen U → DifferentiableOn ℂ x U → InjOn x U → (∀ z ∈ U, deriv x z ≠ 0) →
    Base ⟨U, {fun z => (x z).re, fun z => (x z).im}⟩ 0) ∧
  ∀ (D : KhovanskiiChain ℂ) (n e : ℕ), Smooth D → Base D n →
    (∀ n', n ≤ n' → Base D n') ∧
    (∀ (r : ℂ → ℂ) (p : ℂ × ℂ → ℂ), ContDiffOn ℝ 1 r D.U → IsChainPolynomialMap (D.ext ℂ) e p →
      (∀ z ∈ D.U, p (z, r z) = 0 ∧ ∃ w ≠ 0, HasDerivAt (fun y => p (z, y)) w (r z)) →
      Base (D.adj r) (n + e + 2)) ∧
    ∀ g, Pol D e g → (∀ z ∈ D.U, g z ≠ 0) → Base ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩ (n + e + 3)

def eP (z : ℂ) : ℂ := EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)
def eQ (z : ℂ) : ℂ := ModularForm.E₄ (UpperHalfPlane.ofComplex z)
def eR (z : ℂ) : ℂ := ModularForm.E₆ (UpperHalfPlane.ofComplex z)
def sS (z : ℂ) : ℂ := ModularForm.eta z ^ 4
def g2 (z : ℂ) : ℂ := eQ z / sS z ^ 2
def g3 (z : ℂ) : ℂ := eR z / sS z ^ 3
def rr (z : ℂ) : ℂ := eP z / sS z
def twoPiI₂ : ℂ := 2 * Real.pi * Complex.I
def xi0 (z : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (twoPiI₂ * sS z)⁻¹
def J0 : Prop :=
  (∀ z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, sS z ≠ 0 ∧ sS z ^ 6 = dC z ∧ g2 z ^ 3 - g3 z ^ 2 = 1728 ∧ ZilberPinkModularCurves.modularJComplex₂ z = g2 z ^ 3 ∧
    HasDerivAt sS (twoPiI₂ * sS z * (sS z * rr z / 6)) z ∧ HasDerivAt g2 (twoPiI₂ * sS z * (-g3 z / 3)) z ∧
    HasDerivAt g3 (twoPiI₂ * sS z * (-g2 z ^ 2 / 2)) z ∧
    HasDerivAt rr (twoPiI₂ * sS z * (-(rr z ^ 2 + g2 z) / 12)) z ∧
    HasDerivAt eP (twoPiI₂ * (eP z ^ 2 - eQ z) / 12) z ∧ HasDerivAt eQ (twoPiI₂ * (eP z * eQ z - eR z) / 3) z ∧
    HasDerivAt eR (twoPiI₂ * (eP z * eR z - eQ z ^ 2) / 2) z) ∧
  ∀ z : ℂ, 7 / 10 ≤ z.im → ‖eP z - 1‖ ≤ 120 * ‖ZilberPinkModularCurves.ee z‖ ∧ ‖eQ z - 1‖ ≤ 1200 * ‖ZilberPinkModularCurves.ee z‖ ∧
    ‖eR z - 1‖ ≤ 2520 * ‖ZilberPinkModularCurves.ee z‖ ∧ ‖sS z / ZilberPinkModularCurves.ee (z / 6) - 1‖ ≤ 10 * ‖ZilberPinkModularCurves.ee z‖
structure IsAlgebraicChainPiece (D : KhovanskiiChain ℂ) : Prop where
  sub : D.U ⊆ ZilberPinkModularCurves.UpperHalfPlaneSet₅
  base : Base D 100
  nice : Nice D 10 xi0
  p2 : IsChainPolynomialMap D 1 g2
  p3 : IsChainPolynomialMap D 1 g3
  ex : ∃ (y0 lam lam' : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), IsChainPolynomialMap D 2 y0 ∧ IsChainPolynomialMap D 2 lam ∧ IsChainPolynomialMap D 2 lam' ∧
    DifferentiableOn ℂ y0 D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, Pol D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * lam' z = 1 ∧ ‖(rr z - y0 z) * lam' z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * sS z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(twoPiI₂ * eP z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * sS w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * sS w * (rr w - y0 w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|
def J1 : Prop :=
  ∀ D : KhovanskiiChain ℂ, IsAlgebraicChainPiece D → ∃ D' : KhovanskiiChain ℂ, D'.U = D.U ∧ Nice D' 30 xi0 ∧ IsChainPolynomialMap D' 6 id ∧ IsChainPolynomialMap D' 6 eP ∧
    IsChainPolynomialMap D' 6 eQ ∧ IsChainPolynomialMap D' 6 eR ∧ IsChainPolynomialMap D' 6 (fun z => (dC z)⁻¹) ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : KhovanskiiChain X)
      (ξ : X → X →L[ℝ] X) (b : ℕ → ℕ), Monotone b → Nice C 30 ξ → HasKhovanskiiBound C b →
        HasKhovanskiiBound (C.prod D') (fun M => (M + 100) ^ 2000 * b ((M + 100) ^ 2000))
def J2 : Prop :=
  ∀ z₀ : ℂ, 3 / 4 ≤ z₀.im → z₀.im ≤ 20 → ∃ D, IsAlgebraicChainPiece D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U
def J3 : Prop := ∀ a : ℝ, ∃ D, IsAlgebraicChainPiece D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U
def JCh (N : ℕ) : KhovanskiiChain (Fin N → ℂ) :=
  ⟨{z | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im},
    {h | ∃ i, ∃ f ∈ ({id, eP, eQ, eR, fun z => (dC z)⁻¹} : Set (ℂ → ℂ)),
      (h = fun z => (f (z i)).re) ∨ h = fun z => (f (z i)).im}⟩
def KhovanskiiBoundEisenstein : Prop := ∀ N, HasKhovanskiiBound (JCh N) (fun M => exponentialTower 6 (M + 16))

end

end ModularCurvesEffective.K
