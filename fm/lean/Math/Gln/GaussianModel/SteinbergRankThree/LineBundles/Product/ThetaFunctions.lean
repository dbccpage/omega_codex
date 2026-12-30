import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TateCurve

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Torus
open scoped NNReal

variable [Datum] {P B : Type} [Leaf P] [Fintype B]

def IsEntire (𝕜 : Coef) (f : P → Cl) : Prop := ∀ R, ∀ ε > (0 : ℝ≥0), ∃ g, IsFn 𝕜 g ∧ ∀ z ∈ region P R, ‖f z - g z‖₊ ≤ ε

structure IsGaussian (f : P → Cl) : Prop where
  entire : ∃ 𝕜, IsEntire 𝕜 f
  le : ∃ C : ℕ, ∀ R, ∀ z ∈ region P R, ‖f z‖₊ ≤ ℓ ^ (C * (R + 1) ^ 2)

variable [TatePeriod]

structure IsTheta (d : ℕ) (f : Clˣ → Cl) : Prop where
  entire : ∃ 𝕜, IsEntire 𝕜 f
  period : ∃ e : ℕ, 0 < e ∧ ∀ w : Clˣ, ((tatePeriodUnit : Cl) ^ e ^ 2 * (w : Cl) ^ (2 * e)) ^ d * f (tatePeriodUnit ^ e * w) = f w

structure IsSystem {ι : Type} (d : ℕ) (f : ι → Clˣ → Cl) : Prop where
  theta (a) : IsTheta d (f a)
  ne_zero (w) : ∃ a, f a w ≠ 0

end SteinbergRankThree.Bundles
