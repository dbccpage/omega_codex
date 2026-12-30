import Gln.Reciprocity.FontaineMazur.Ground.Pairing.StepHeight
import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs
import Gln.ForMathlib.CatZeroCone.Opposite

noncomputable section

open Set Real MetricLattice ProbabilityTheory CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace}

structure Stairs (W : Bundle Λ) (P : PrimeDepths Λ) where
  cone : Set (RealFiltration W.Sub)
  isSubcone : IsSubcone cone
  isGaussian : ∀ x ∈ cone, x.IsGaussian
  stairs (n a b : ℝ) : RealFiltration W.Sub
  stairs_mem : ∀ n a b, stairs n a b ∈ cone
  inner_stairs : ∀ {p : ℕ} {θ : ℝ → ℝ} {n a b n' a' b' : ℝ}, p.Prime → IsStep θ →
    (∀ u, fold p θ u ≤ 1 / log p) → 0 < n → n ≤ n' → a < b → a' < b' →
    n • block a b ≤ θ → n' • block a' b' ≤ θ →
    ⟪stairs n a b, stairs n' a' b'⟫ = max (min b b' - max a a') 0 * (n ^ 2 * (3 * n' - n) / 6)
  exists_opposite : ∀ {ι H : ℝ} {θ : ℝ → ℝ}, 0 < ι → ι ≤ 1 / 2 → IsStep θ → 0 ≤ θ →
    (∀ u, fold 2 θ u = 1 / log 2 - ι) → ι ^ 3 / 2 * wt θ + 10 * Q θ < H →
    ∃ u₀, ∃ o ∈ cone, IsOpposite (stairs ι u₀ (u₀ + ι)) o ∧ StepHtLE o H ∧
      ∀ n a b, 0 < n → a < b → n • block a b ≤ θ → 0 ≤ ⟪o, stairs n a b⟫
  stepHeightLE_stairs : ∀ {n a b : ℝ}, 0 < n → n ≤ 1 / 2 → a < b → b ≤ a + 1 / 2 →
    StepHtLE (stairs n a b) (n ^ 2 / 2 * wt (block a b) + 10 * n ^ 3 * Q (block a b))
  congruentMod_stairs : ∀ {p : ℕ} {n a b : ℝ}, p.Prime → 0 < n → n < 1 / log 2 → a < b → b ≤ a + 1 / 2 →
    CongruentMod (exp a • P p) (stairs n a b) (stairs n (a + log p) (b + log p))
  pairing_stairs : ∀ {p : ℕ} {n a b : ℝ}, p.Prime → 0 < n → n < 1 / log p → a < b → b < a + log p →
    FontaineMazurTheory.pairing (P p) (stairs n a b) (stairs n b (a + log p)) ≤ 0
  exists_vertical : ∀ {p : ℕ} {n : ℝ}, p.Prime → 0 < n → n < 1 / log p →
    ∃ v ∈ cone, ∃ v' ∈ cone, IsOpposite v v' ∧ StepHtLE v 0 ∧
      (∀ a, CongruentMod (exp a • P p) (stairs n a (a + log p)) v) ∧
      ∀ m a b, 0 < m → m + n < 1 / log p → a < b → b ≤ a + 1 / 2 →
        ⟪stairs m a b, v⟫ ≤ 0 ∧ -(n * (m ^ 2 / 2 * (b - a))) ≤ ⟪stairs m a b, v'⟫

end FontaineMazurTheory.FirstCurve
