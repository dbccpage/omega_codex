import Gln.Motives.Shtukas.AbelianVarieties.Statement.Moduli

noncomputable section
namespace ShtukaTheory.Abelian
open Matrix Polynomial Filter Topology Real
open scoped LaurentSeries

variable (ℓ : ℕ) [Fact ℓ.Prime]

structure Tower (g r : ℕ) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra Qbar A]
  y : Fin (r + 1) → A
  taylor : A →ₐ[Qbar] PowerSeries Qbar
  deck : (HomologyBasisIndex g → ℤ_[ℓ]) → A ≃ₐ[Qbar] A

attribute [instance] Tower.ring Tower.algebra

variable {ℓ} {g r : ℕ}

def integers (v : AbsoluteValue Qbar ℝ) : Subring Qbar := .closure {a | v a ≤ 1}

namespace Tower
variable (C : Tower ℓ g r)

def t : C.A := C.y 0

def level (j : ℕ) : Subalgebra Qbar C.A := ⨅ a, AlgHom.equalizer (C.deck (ℓ ^ j • a)).toAlgHom (.id _ _)

def IsPole (b : C.A →+* Qbar⸨X⸩) : Prop := (∀ c, b (algebraMap Qbar C.A c) = HahnSeries.C c) ∧ b C.t = .single (-1) 1

def PoleLE (f : C.A) (k : ℕ) : Prop := ∀ b, C.IsPole b → ∀ n : ℤ, n < -k → (b f).coeff n = 0

def model (v : AbsoluteValue Qbar ℝ) (j : ℕ) : Subalgebra (integers v) C.A :=
  Algebra.adjoin _ {f | f ∈ C.level j ∧ ∀ n, v ((C.taylor f).coeff n) ≤ 1}

def value (a : HomologyBasisIndex g → ℤ_[ℓ]) (f : C.A) : Qbar := (C.taylor (C.deck a f)).constantCoeff

structure Generic (d : ℕ) (δ : Qbar[X]) : Prop where
  injective : Function.Injective C.taylor
  taylor_t : C.taylor C.t = .X
  origin (i) : (C.taylor (C.y i)).constantCoeff = 0
  deck_add (a b) : C.deck (a + b) = C.deck a * C.deck b
  exists_level (f) : ∃ j, f ∈ C.level j
  level_zero : C.level 0 = Algebra.adjoin Qbar (Set.range C.y)
  free {j a} : (∀ b, a ≠ ℓ ^ j • b) → ∃ (n : ℕ) (f u : Fin n → C.level j), ∑ i, (C.deck a (f i) - f i) * u i = 1
  derivation {j} : ∀ f ∈ C.level j, ∃ f' ∈ C.level j, C.taylor f' = δ * PowerSeries.derivative (C.taylor f)
  split (j : ℕ) : ∃ (f : Fin (d * (ℓ ^ j) ^ (2 * g)) → C.level j) (e : _ → ℕ),
    (∀ u ∈ C.level j, ∃! P : _ → Qbar[X], ∑ i, aeval C.t (P i) * f i = u) ∧
    ∀ (P : _ → Qbar[X]) k, C.PoleLE (∑ i, aeval C.t (P i) * f i) k ↔ ∀ i n, (P i).coeff n ≠ 0 → e i + n ≤ k
  defined (f : C.A) : (∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧ ∀ n, (C.taylor f).coeff n ∈ K) ∧
    ∀ᶠ p in atTop, ∀ v n, IsPrimeOver p v → v ((C.taylor f).coeff n) ≤ 1

structure Reduces (d : ℕ) (v : AbsoluteValue Qbar ℝ) (j : ℕ) : Prop where
  span : ∀ f ∈ C.level j, ∃ c : Qbar, c ≠ 0 ∧ c • f ∈ C.model v j
  deck_mem (a) : ∀ f ∈ C.model v j, C.deck a f ∈ C.model v j
  smooth : Algebra.Smooth (integers v) (C.model v j)
  connected : ((Ideal.span {a : integers v | v a < 1}).map (algebraMap _ (C.model v j))).IsPrime
  finite : ∃ (n : ℕ) (f : Fin n → C.model v j), ∀ u ∈ C.model v j,
    ∃ P : Fin n → (integers v)[X], ∑ i, aeval C.t (P i) * f i = u
  poles : ∃ (b : Fin (d * (ℓ ^ j) ^ (2 * g)) → C.A →+* Qbar⸨X⸩) (k : ℕ), (∀ i, C.IsPole (b i)) ∧
    (∀ i n, ∀ f ∈ C.model v j, v ((b i f).coeff n) ≤ 1) ∧
    ∀ i, ∃ f ∈ C.model v j, C.PoleLE f k ∧ ∀ i', (b i' f).coeff (-k) = if i' = i then 1 else 0

end Tower

structure IsTheta (period : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g)) (N k : ℕ) (φ : EuclideanSpace ℂ (Fin g) → ℂ) : Prop where
  differentiable : Differentiable ℂ φ
  shift (a : HomologyBasisIndex g → ℤ) (z) : let w := period fun i => N * a i
    φ (z + w) = Complex.exp (k * (6 * π * inner ℂ w z + 3 * π * ‖w‖ ^ 2)) * φ z

structure Tower.Analytic (C : Tower ℓ g r) (δ : Qbar[X]) (e : Qbar →+* ℂ)
    (period : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g)) (betti : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) where
  θ : Option (Fin (r + 1)) → EuclideanSpace ℂ (Fin g) → ℂ
  curve : Set (EuclideanSpace ℂ (Fin g))
  point : EuclideanSpace ℂ (Fin g) → C.A →+* ℂ
  γ : ℂ → EuclideanSpace ℂ (Fin g)
  isTheta (i) : IsTheta period 1 1 (θ i)
  θ_zero : θ none 0 = 1
  θ_ne : ∀ z ∈ curve, θ none z ≠ 0
  point_const (c) : ∀ z ∈ curve, point z (algebraMap Qbar C.A c) = e c
  point_y (i) : ∀ z ∈ curve, point z (C.y i) = θ (some i) z / θ none z
  point_add (a : HomologyBasisIndex g → ℤ) : ∀ z ∈ curve, (z + period fun i => a i) ∈ curve ∧
    ∀ f, point (z + period fun i => a i) f = point z (C.deck (betti *ᵥ fun i => a i) f)
  exists_point {j} (χ : C.level j →+* ℂ) : (∀ c, χ (algebraMap Qbar _ c) = e c) → ∃ z ∈ curve, ∀ f, χ f = point z f
  exists_theta {j} : ∀ f ∈ C.level j, ∃ k φ, IsTheta period (ℓ ^ j) k φ ∧ ∀ z ∈ curve, point z f = φ z / θ none z ^ k
  algebraic {j φ} : IsTheta period (ℓ ^ j) 1 φ → ∃ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → C.level j),
    (∀ i, C.PoleLE (f i) 1) ∧ ∀ z ∈ curve, φ z / θ none z = ∑ i, c i * point z (f i)
  γ_zero : γ 0 = 0
  analyticAt : AnalyticAt ℂ γ 0
  hasSum (f) : ∀ᶠ t in 𝓝 0, γ t ∈ curve ∧ HasSum (fun n => e ((C.taylor f).coeff n) * t ^ n) (point (γ t) f)
  differential : ∃ (n : ℕ) (c : Fin n → EuclideanSpace ℂ (Fin g)) (f : Fin n → C.level 0),
    ∀ᶠ t in 𝓝 0, δ.eval₂ e t • deriv γ t = ∑ i, point (γ t) (f i) • c i

structure Patch (X : Family ℓ g) where
  f : MvPolynomial (Fin X.m) ℚ
  r : ℕ
  d : ℕ
  p₁ : ℕ
  tower (x : Fin X.m → Qbar) : Tower ℓ g r
  δ : Polynomial (MvPolynomial (Option (Fin X.m)) ℚ)

namespace Patch
variable {X : Family ℓ g} (P : Patch X)

def In (x : Fin X.m → Qbar) : Prop := X.IsPointOfBase x ∧ MvPolynomial.aeval x P.f ≠ 0

def coord (x : Fin X.m → Qbar) (i : Option (Fin X.m)) : Qbar := i.elim (MvPolynomial.aeval x P.f)⁻¹ x

def ev (x : Fin X.m → Qbar) : MvPolynomial (Option (Fin X.m)) ℚ →+* Qbar := (MvPolynomial.aeval (P.coord x)).toRingHom

structure Good (p : ℕ) (v : AbsoluteValue Qbar ℝ) (x : Fin X.m → Qbar) : Prop where
  prime : IsPrimeOver p v
  large : P.p₁ ≤ p
  mem : P.In x
  integral (i) : v (P.coord x i) ≤ 1

structure Standard : Prop where
  pos : 0 < P.d
  large : X.p₀ ≤ P.p₁
  monic : P.δ.Monic
  unit : ∃ u, ∀ x, P.In x → P.ev x (u * P.δ.coeff 0) = 1
  generic {x} : P.In x → (P.tower x).Generic P.d (P.δ.map (P.ev x))
  reduces {p v x} (j) : P.Good p v x → (P.tower x).Reduces P.d v j
  congruent {p v x x'} (j) (ϖ : integers v) : P.Good p v x → P.Good p v x' → v ϖ < 1 → (∀ i, v (x i - x' i) ≤ v ϖ) →
    ∃ φ : (P.tower x').model v j →ₐ[integers v] (P.tower x).model v j ⧸ Ideal.span {algebraMap _ ((P.tower x).model v j) ϖ},
      ∀ (f' : (P.tower x').model v j) (f : (P.tower x).model v j),
        (f'.1 = (P.tower x').t → f.1 = (P.tower x).t → φ f' = Ideal.Quotient.mk _ f) ∧
        (φ f' = Ideal.Quotient.mk _ f → ∀ a, v ((P.tower x).value a f - (P.tower x').value (X.red v x x' *ᵥ a) f') ≤ v ϖ)
  parameter (i) : ∃ (G : MvPolynomial (Fin (P.r + 1)) _) (H : _ → _ → MvPolynomial (Fin (P.r + 1)) _), ∀ x, P.In x →
    let C := P.tower x; let ev := MvPolynomial.eval₂ ((algebraMap Qbar C.A).comp (P.ev x)) C.y
    C.y i = C.t * ev G + ∑ k, ∑ l, C.y k * C.y l * ev (H k l)
  finite : ∃ M : ℕ, ∀ i, ∃ G H : MvPolynomial (Fin (P.r + 1)) _, G.totalDegree ≤ M ∧ H.totalDegree ≤ M ∧ ∀ x, P.In x →
    let C := P.tower x; let ev := MvPolynomial.eval₂ ((algebraMap Qbar C.A).comp (P.ev x)) C.y
    C.y i ^ (M + 1) = ev G + C.t * ev H
  analytic : ∃ (M : ℕ) (Q : _ → MvPolynomial (Option (Fin (P.r + 1))) _)
      (G : _ → _ → MvPolynomial (Option (Fin (P.r + 1))) _), (∀ i, (Q i).IsHomogeneous 4) ∧
    (∀ i k, (G i k).IsHomogeneous M) ∧ ∀ x (e : Qbar →+* ℂ), P.In x →
    ∃ T : (P.tower x).Analytic (P.δ.map (P.ev x)) e (X.period (e ∘ x)) (X.betti x e), ∀ i z,
      let ev := MvPolynomial.eval₂ (e.comp (P.ev x)) (T.θ · z)
      T.θ i (2 • z) = ev (Q i) ∧ T.θ i z ^ (M + 4) = ∑ k, ev (G i k) * T.θ k (2 • z)

end Patch

def Family.HasCurves (X : Family ℓ g) : Prop := X.base ⊔ Ideal.span {f | ∃ P : Patch X, P.Standard ∧ P.f = f} = ⊤

def Moduli.HasCurves (M : Moduli ℓ) : Prop := ∀ g, 0 < g → (M.family g).HasCurves

end ShtukaTheory.Abelian
