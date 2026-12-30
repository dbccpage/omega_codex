import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.Defs
import Gln.GaussianModel.RationalPoints.Construction.Poincare.BellInequalityConstants

noncomputable section
namespace GaussianFoundations.Points
open Herm Module
variable {k : Type} [Field k] [Ground k] {ι σ : Type} [Finite ι] [Fintype σ]

def Herm.det (N : Herm (Fin 2)) : ℝ := (N 0 0 : ℂ).re * (N 1 1 : ℂ).re - Complex.normSq (N 0 1)

namespace Vect

def Low (x : Vect (σ → M k)) (m : ℕ) : Prop := ∃ (n : ℕ) (y : _), Exact y ((n : Vect (σ → M k)) * Vect.L k (-(m • 1))) x

def High (x : Vect (σ → M k)) (m : ℕ) : Prop := ∃ (n : ℕ) (y : _), Exact x ((n : Vect (σ → M k)) * Vect.L k (m • 1)) y

def HasCh (x y : Vect (Fin 2 → M k)) (r a b : ℝ) (θ : ℂ) (c : ℝ) : Prop :=
  ∀ (χ : Vect (Fin 2 → M k) → ℝ) (r' a' b' : ℝ) (θ' : ℂ) (c' : ℝ), Adds χ →
    (∀ N, χ (Vect.L k N) = r' + a' * (N 0 0 : ℂ).re + b' * (N 1 1 : ℂ).re + (θ' * N 0 1).re + c' * N.det) →
      χ x - χ y = r' * r + a' * a + b' * b + (θ' * θ).re + c' * c

end Vect

structure Construction.Poincare.Bundles (P₁ P₂ : (Fin 2 → M k) → Submodule k (ι → k)) (t : Params) (H w c : ℝ) : Prop where
  fst : Subbundle P₁
  snd : Subbundle P₂
  inf : Subbundle fun p => P₁ p ⊓ P₂ p
  sup : Subbundle fun p => P₁ p ⊔ P₂ p
  left (p q) : p 0 = q 0 → P₁ p = P₁ q
  right : ∃ r m : ℕ, m ≤ c * H ^ 2 ∧ Vect.of P₂ = (r : Vect (Fin 2 → M k)) * Vect.L k (-(m • square (Pi.single (1 : Fin 2) 1)))
  rank (p) : w * finrank k (P₁ p) = t.ℓ * t.q₁
  small : ∃ m : ℕ, m ≤ c * H ^ 2 ∧ (Vect.of P₁).Low m ∧ (Vect.of fun p => P₁ p ⊓ P₂ p).Low m ∧
    (QuotientVectorBundle.quot fst).cls.High m ∧ (QuotientVectorBundle.quot snd).cls.High m ∧ (QuotientVectorBundle.quot sup).cls.High m
  ch : (Vect.of P₂).HasCh (.of fun p => P₁ p ⊓ P₂ p) (t.rank / w) (H ^ 2 * t.q₂ / 2 / w) (H ^ 2 * (t.q₁ - t.ℓ) / 2 / w)
    ((-H ^ 2 / 2 / w : ℝ) * t.v) (-H ^ 4 / 4 / w)

end GaussianFoundations.Points
