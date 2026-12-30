import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Cauchy
import Gln.GaussianModel.SteinbergForms.HalfSpace.OnePrime
import Mathlib.Analysis.Convex.Function

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Set Polynomial

variable [SteinbergRankThree.Datum] {P : Type} [Leaf P]

def gaussPoint : Filter Cl := ⨅ (a : Cl) (_ : ‖a‖ ≤ 1), 𝓟 {t | ‖t - a‖ = 1}

@[fun_prop] def RatOn (T : Set Cl) (f : Cl → Cl) : Prop := ∃ p q : Cl[X], ∀ t ∈ T, q.eval t ≠ 0 ∧ f t = p.eval t / q.eval t

structure IsCurve (T : Set Cl) (U : Set P) (c : Cl → P) : Prop where
  mem : ∀ t ∈ T, c t ∈ U
  rat (v) : RatOn T fun t => coord (c t) v

structure IsStar (T : Set Cl) (S : Finset Cl) (π : Cl) : Prop where
  ne : π ≠ 0
  lt : ‖π‖ < 1
  unit : ∀ a ∈ S, ‖a‖ = 1
  apart : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ‖a - b‖ = 1
  inner (t) : ‖t‖ < ‖π‖⁻¹ → (∀ a ∈ S, ‖π‖ < ‖t - a‖) → t ∈ T
  far : ∀ᶠ t in gaussPoint, t / π ∈ T
  near : ∀ a ∈ S, ∀ᶠ t in gaussPoint, a + π * t ∈ T

def AboveEnds (f : ℝ → Cl → ℝ) (S : Finset Cl) (π : Cl) : Prop := ∀ (θ θ' b' : ℝ) (θs b : Cl → ℝ), 0 ≤ θ' → (∀ a ∈ S, 0 ≤ θs a) →
  (S.card + 1) * θ = θ' + ∑ a ∈ S, θs a → (∀ᶠ t in gaussPoint, b' ≤ f θ' (t / π)) → (∀ a ∈ S, ∀ᶠ t in gaussPoint, b a ≤ f (θs a) (a + π * t)) →
    b' + ∑ a ∈ S, b a ≤ (S.card + 1) * f θ 0

structure IsSuper (U : Set P) (u : ℝ → P → ℝ) : Prop where
  nonneg : ∀ z ∈ U, ∀ θ ≥ 0, 0 ≤ u θ z
  concave : ∀ z ∈ U, ConcaveOn ℝ (Ici 0) (u · z)
  disc {T c} : IsCurve T U c → (∀ t, ‖t‖ < 1 → t ∈ T) → T ∈ gaussPoint → ∀ θ ≥ 0, ∀ ε > 0, ∀ᶠ t in gaussPoint, u θ (c t) ≤ u θ (c 0) + ε
  star {T c S π} : IsCurve T U c → IsStar T S π → AboveEnds (fun θ t => u θ (c t)) S π

def polydisc (z : P) (ρ : Var P → ℝ) : Set P := {y | ∀ v, ‖coord y v - coord z v‖ < (ℓ : ℝ) ^ ρ v}

def Inner (Y Z : Set P) : Prop := ∃ (R : ℕ) (𝕜 : Coef) (F : Set (P → Cl)), ∃ ρ < (1 : ℝ), F.Finite ∧ (∀ f ∈ F, IsFn 𝕜 f) ∧
  (∀ z ∈ Y, z ∈ region P R ∧ ∀ f ∈ F, ‖f z‖ ≤ ρ) ∧ ∀ z ∈ region P (R + 1), (∀ f ∈ F, ‖f z‖ ≤ 1) → z ∈ Z

def around (R : ℕ) (δ : ℝ) (z : P) : Set P :=
  {y ∈ region P R | ∀ a ∈ walls (P := P), ‖a (coord y)‖ ≤ δ * ‖a (coord z)‖ ∧ ‖a (coord z)‖ ≤ δ * ‖a (coord y)‖}

def rate (f : ℝ → ℝ) : ℝ := ⨅ θ : Ioi (0 : ℝ), f θ / θ

end SteinbergForms.Length
