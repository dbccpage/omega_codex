import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Places
import Gln.GaussianModel.SteinbergRankThree.Statement

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open NumberField GaussianFoundations.Ideles ComplexConjugate BoundedContinuousFunction
open MeasureTheory hiding integral
open Complex (I)

variable [Datum]

structure Twists (S : Finset (Place E)) (α : Place E → Fin 3 → ℂ) where
  L : Global → ℂ → ℂ
  entire (χ) : Differentiable ℂ (L χ)
  hasProd (χ) {s : ℂ} : 5 < s.re → HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - α v i * value χ v * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (L χ s)
  damped (χ) (R : ℝ) (z : ℂ) : ∃ m : ℂ → ℂ, Differentiable ℂ m ∧ m z = 1 ∧ ∃ C, ∀ s, |s.re| ≤ R → ‖m s‖ ≤ 2 ∧ ‖m s * L χ s‖ ≤ C
  d : ℝ

def Twists.ratio {S α} (T : Twists S α) (χ : Global) (t : ℝ) : ℂ :=
  T.L χ (-5 + t * I) / conj (T.L χ (6 + t * I)) * Complex.exp (3 * (Real.log (conductor S χ) + T.d : ℝ) * t * I)

def Acts {ι : Type} [Fintype ι] {P : ι → Local} (F : (∀ i, (P i).G) → ℂ) (χ : ∀ i, Char (P i).K) (c : ℂ) : Prop :=
  ∀ Φ : ∀ i, Alg (P i).K → ℂ, (∀ i, (P i).IsTest (Φ i)) → ∀ x y,
    ∫ g, (∏ i, dual (P i).e (χ i) (-5) (Φ i) (g i)) * F (x * g * y) = c * ∫ g, (∏ i, direct (χ i) (-5) (Φ i) (g i)) * F (x * g * y)

class HasGlobal : Prop where
  out {f : Statement.Eigenform E D} : f.Steinberg lam → ∃ (T : Twists f.S f.α) (F : (∀ p : placesWithInfinite f.S, (loc p).G) →ᵇ ℂ), F 1 ≠ 0 ∧
    ∀ χ, ∃ c ≠ 0, ∀ t, Acts F (fun p => twist ((loc p).comp χ) t) (c * T.ratio χ t)

structure IsGamma (g : ℂ → ℂ) : Prop where
  meromorphic (s) : MeromorphicAt g s
  far (R : ℝ) : ∃ C, ∀ s : ℂ, |s.re| ≤ R → C ≤ |s.im| → AnalyticAt ℂ g s ∧ ‖g s‖ ≤ C * |s.im| ^ (6 - 3 * s.re)

structure Factors (S : Finset (Place E)) (α : Place E → Fin 3 → ℂ) extends Twists S α where
  γ : ∀ p, Char (loc p).K → ℂ
  continuous (p χ) : Continuous fun t => γ p (twist χ t)
  product (χ) : ∃ c, ∀ t, toTwists.ratio χ t = c * ∏ p ∈ placesWithInfinite S, γ p (twist ((loc p).comp χ) t)
  deep : ∀ v ∈ S, ∃ n : ℕ, ∀ χ : Char (v.adicCompletion E), n ≤ depth v χ → ∃ k : ℝ, k ≤ depth v χ * Real.log (pnorm v) + n ∧
    ∀ t : ℝ, γ (.inl v) (twist χ t) = γ (.inl v) χ * Complex.exp (-(3 * k * t * I))
  real (w χ) : ∃ g, IsGamma g ∧ ∀ t : ℝ, g (-5 + t * I) = γ (.inr w) (twist χ t)

class HasDense : Prop where
  out (P : Finset Spot) (θ : ∀ p : P, Char (loc p).K) : Dense {t : P → ℝ | ∃ χ, ∀ p : P, (loc p).comp χ = twist (θ p) (t p)}

end SteinbergRankThree.Analysis.Standard
