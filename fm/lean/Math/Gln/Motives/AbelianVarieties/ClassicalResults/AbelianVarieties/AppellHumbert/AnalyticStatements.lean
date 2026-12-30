import Gln.Motives.Shtukas.AbelianVarieties.Statement.Curves

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Matrix Complex Metric
open scoped Real

abbrev E (g : ℕ) := EuclideanSpace ℂ (Fin g)

abbrev Period (g : ℕ) := (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] E g

variable {g : ℕ}

def lat (Ω : Period g) (a : HomologyBasisIndex g → ℤ) : E g := Ω fun i => a i

def fac (T : E g →L[ℂ] E g) (w z : E g) : ℂ := exp (π * inner ℂ w (T z) + π / 2 * inner ℂ w (T w))

def Herm (T : E g →L[ℂ] E g) : Prop := ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)

def Quad (p : E g → ℂ) : Prop := ∃ (c : ℂ) (l : E g →L[ℂ] ℂ) (B : E g →L[ℂ] E g →L[ℂ] ℂ), ∀ v, p v = c + l v + B v v

structure IsFactor (Ω : Period g) (e : (HomologyBasisIndex g → ℤ) → E g → ℂ) : Prop where
  diff (a) : Differentiable ℂ (e a)
  ne (a v) : e a v ≠ 0
  add (a b v) : e (a + b) v = e a (v + lat Ω b) * e b v

def Doubles (Ω : Period g) (e : (HomologyBasisIndex g → ℤ) → E g → ℂ) (p : E g → ℂ) : Prop :=
  ∀ a v, e (2 • a) (2 • v) = exp (p (v + lat Ω a) - p v) * e a v ^ 3 * e (-a) (-v)

def Principal (Ω : Period g) : Prop := ∃ ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ψ.det = 1 ∧
  ∀ a b, (inner ℂ (Ω a) (Ω b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b

def Integral (Ω : Period g) (T : E g →L[ℂ] E g) : Prop := ∀ a b, ∃ m : ℤ, (inner ℂ (lat Ω a) (T (lat Ω b))).im = m

def Unimodular (Ω : Period g) (T : E g →L[ℂ] E g) : Prop := ∀ (n : ℕ) (b : HomologyBasisIndex g → ℤ), 0 < n →
  (∀ a, ∃ m : ℤ, (inner ℂ (lat Ω a) (T (lat Ω b))).im = n * m) → ∃ b', b = n • b'

def StOsgood : Prop := ∀ (g : ℕ) (U : Set (E g)) (f : E g → ℂ), IsOpen U → DifferentiableOn ℂ f U → AnalyticOnNhd ℂ f U

def StLog : Prop := ∀ (g : ℕ) (e : E g → ℂ), Differentiable ℂ e → (∀ v, e v ≠ 0) →
  ∃ f : E g → ℂ, Differentiable ℂ f ∧ ∀ v, e v = exp (f v)

def StLiouville : Prop := ∀ (g : ℕ) (Ω : Period g) (B : E g → ℂ), Differentiable ℂ B →
  (∀ a v, ‖B (v + lat Ω a)‖ = ‖B v‖) → ∀ v w, B v = B w

def StPositive : Prop := ∀ (g : ℕ) (Ω : Period g) (T : E g →L[ℂ] E g) (θ : E g → ℂ), Herm T → Differentiable ℂ θ → θ ≠ 0 →
  (∀ a v, ‖θ (v + lat Ω a)‖ = ‖fac T (lat Ω a) v * θ v‖) → ∀ v, 0 ≤ (inner ℂ v (T v)).re

def StLocal : Prop := ∀ (g : ℕ) (h : E g → ℂ), AnalyticAt ℂ h 0 → ∃ (r : ℝ) (φ p : E g → ℂ), 0 < r ∧ Quad p ∧
  DifferentiableOn ℂ φ (ball 0 r) ∧ ∀ v ∈ ball (0 : E g) (r / 2), φ (2 • v) - 3 * φ v - φ (-v) = h v + p v

def StGlobal : Prop := ∀ (g : ℕ) (ι : Type) (W : ι → Set (E g)) (γ : ι → ι → E g → ℂ) (u : ι → ι → ι → E g → ℂ),
  (∀ i, IsOpen (W i)) → (∀ v, ∃ i, v ∈ W i) → (∀ i j, DifferentiableOn ℂ (γ i j) (W i ∩ W j)) →
  (∀ i, ∀ v ∈ W i, γ i i v = 1) → (∀ i j k v, v ∈ W i → v ∈ W j → v ∈ W k → γ i j v * γ j k v = γ i k v) →
  (∀ i j k, DifferentiableOn ℂ (u i j k) {v | 2 • v ∈ W i ∧ v ∈ W j ∧ -v ∈ W k}) →
  (∀ i j k v, 2 • v ∈ W i → v ∈ W j → -v ∈ W k → u i j k v ≠ 0) →
  (∀ i j k i' j' k' v, 2 • v ∈ W i → v ∈ W j → -v ∈ W k → 2 • v ∈ W i' → v ∈ W j' → -v ∈ W k' →
    u i' j' k' v * γ j j' v ^ 3 * γ k k' (-v) = γ i i' (2 • v) * u i j k v) →
  ∃ (t : ι → E g → ℂ) (p : E g → ℂ), Quad p ∧ (∀ i, DifferentiableOn ℂ (t i) (W i)) ∧ (∀ i, ∀ v ∈ W i, t i v ≠ 0) ∧
    (∀ i j v, v ∈ W i → v ∈ W j → t j v = γ i j v * t i v) ∧
    ∀ i j k v, 2 • v ∈ W i → v ∈ W j → -v ∈ W k → t i (2 • v) = exp (p v) * u i j k v * t j v ^ 3 * t k (-v)

def StGrowth : Prop := ∀ (g : ℕ) (Ω : Period g) (e : (HomologyBasisIndex g → ℤ) → E g → ℂ) (p : E g → ℂ), IsFactor Ω e → Quad p →
  Doubles Ω e p → ∀ a, ∃ C : ℝ, ∀ (n : ℕ) (v : E g), ‖v‖ ≤ 2 ^ n → Real.log ‖e a v‖ ≤ C * 5 ^ n

def StQuad : Prop := ∀ (g : ℕ) (f : E g → ℂ) (C : ℝ), Differentiable ℂ f →
  (∀ (n : ℕ) (v : E g), ‖v‖ ≤ 2 ^ n → (f v).re ≤ C * 5 ^ n) → Quad f

def StAffine : Prop := ∀ (g : ℕ) (Ω : Period g) (e : (HomologyBasisIndex g → ℤ) → E g → ℂ) (p : E g → ℂ), IsFactor Ω e → Quad p →
  Doubles Ω e p → ∀ a, ∃ (c : ℂ) (l : E g →L[ℂ] ℂ), ∀ v, e a v = c * exp (l v)

def StNormal : Prop := ∀ (g : ℕ) (Ω : Period g) (e : (HomologyBasisIndex g → ℤ) → E g → ℂ), IsFactor Ω e →
  (∀ a, ∃ (c : ℂ) (l : E g →L[ℂ] ℂ), ∀ v, e a v = c * exp (l v)) →
  ∃ (T : E g →L[ℂ] E g) (χ : (HomologyBasisIndex g → ℤ) → ℂ) (q : E g → ℂ), Herm T ∧ (∀ a, ‖χ a‖ = 1) ∧ Differentiable ℂ q ∧
    ∀ a v, e a v * exp (q (v + lat Ω a)) = χ a * fac T (lat Ω a) v * exp (q v)

def StSemi : Prop := ∀ (g : ℕ) (Ω : Period g) (T : E g →L[ℂ] E g) (χ : (HomologyBasisIndex g → ℤ) → ℂ), Herm T →
  IsFactor Ω (fun a v => χ a * fac T (lat Ω a) v) → Integral Ω T ∧ ∀ a, χ a * χ (-a) = 1

def StPrincipal : Prop := ∀ (g : ℕ) (Ω : Period g) (T : E g →L[ℂ] E g), Herm T → (∀ v, 0 ≤ (inner ℂ v (T v)).re) →
  Integral Ω T → Unimodular Ω T → ∃ (S : E g ≃L[ℂ] E g) (Ω' : Period g), (∀ x y, inner ℂ (S x) (S y) = inner ℂ x (T y)) ∧
    (∀ a, Ω' a = S (Ω a)) ∧ Principal Ω'

def StSymplectic : Prop := ∀ (g : ℕ) (ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ), ψᵀ = -ψ → IsUnit ψ.det →
  ∃ Q : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, IsUnit Q.det ∧ Qᵀ * ψ * Q = J (Fin g) ℤ

def StFourier : Prop := ∀ (g d m : ℕ) (τ : Fin g → Fin g → ℂ) (c : Fin g → ℂ) (f : Fin m → (Fin g → ℂ) → ℂ), 0 < d →
  (∀ j, c j ≠ 0) → (∀ i, Differentiable ℂ (f i)) → (∀ i j z, f i (z + Pi.single j 1) = f i z) →
  (∀ i j z, f i (z + τ j) = c j * exp (-(2 * π * I * d * z j)) * f i z) → LinearIndependent ℂ f → m ≤ d ^ g

structure Theta (Ω : Period g) (T : E g →L[ℂ] E g) (χ : (HomologyBasisIndex g → ℤ) → ℂ) (θ : E g → ℂ) : Prop where
  diff : Differentiable ℂ θ
  shift (a v) : θ (v + lat Ω a) = χ a * fac T (lat Ω a) v * θ v

def StCount : Prop := ∀ (g : ℕ) (Ω : Period g) (d m : ℕ) (χ : (HomologyBasisIndex g → ℤ) → ℂ) (θ : Fin m → E g → ℂ), Principal Ω → 0 < d →
  (∀ a, χ a ≠ 0) → (∀ i, Theta Ω ((d : ℂ) • 1) χ (θ i)) → LinearIndependent ℂ θ → m ≤ d ^ g

def StIsTheta : Prop := ∀ (g : ℕ) (Ω : Period g) (N k : ℕ) (φ : E g → ℂ), 0 < N →
  (IsTheta Ω N k φ ↔ Theta Ω (((6 * k * N ^ 2 : ℕ) : ℂ) • 1) 1 fun v => φ (N • v))

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
