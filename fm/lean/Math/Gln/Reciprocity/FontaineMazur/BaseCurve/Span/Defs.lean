import Gln.Reciprocity.FontaineMazur.BaseCurve.GaussianStairs.Basic
import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.Defs

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ}

structure IsShare (F F' : ℕ → Finset ℕ) (σ : ℝ) : Prop where
  subset : ∀ n, F' n ⊆ F n
  tendsto : Tendsto (fun n => ((F' n).card : ℝ) / (F n).card) atTop (𝓝 σ)

structure Span (S : Stairs G.toBundle P) where
  F : ℕ → Finset ℕ
  ι : ℕ → ℝ
  c : ℕ → ℝ≥0
  κ : ℕ → ℝ
  ι_pos : ∀ n, 0 < ι n
  ι_le : ∀ n, ι n ≤ 1 / 2
  κ_eq : ∀ n, κ n = (F n).card * (c n * (ι n ^ 3 / 2))
  one_le_κ : ∀ n, 1 ≤ κ n
  tendsto_ι : Tendsto ι atTop (𝓝 0)
  tendsto_card : Tendsto (fun n => (F n).card) atTop atTop
  growth : Tendsto (fun n => κ n ^ 2 / (F n).card * ι n ^ 2) atTop atTop
  span : ℕ → G.Sub
  val_span_pos : ∀ n, 0 < val (span n)
  finDeg_span : ∀ n, (span n).FinDeg
  tendsto_deg_span : Tendsto (fun n => (span n).deg / (κ n * val (span n))) atTop (𝓝 0)
  le_step : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ F' ⊆ F n, ∀ (x : ℕ → RealFiltration G.Sub) (t : ℝ),
    (∀ i ∈ F', x i ∈ S.cone ∧ ‖x i‖ ≤ 1) →
    (∀ u, t + ε * κ n ≤ ∑ i ∈ F', ⟪x i, c n • S.thin (ι n) u⟫) →
    relVal (span n) (G.tensor.left ((G.copySum F' x).step t)) ≤ ε * val (span n)
  val_inf_le : ∀ {F' σ}, IsShare F F' σ → σ < 1 → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ N u, G.IsSupportedOnFactors (F' n : Set ℕ) N →
    val (span n ⊓ G.tensor.left N) ≤
      (σ + (1 - σ) * tailShare (G.copySum (F' n) fun _ => c n • S.thin (ι n) u) N + ε) * val (span n)
  relVal_inf_le : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ F' ⊆ F n, ∀ N N', G.IsSupportedOnFactors (F' : Set ℕ) N → G.IsSupportedOnFactors (F' : Set ℕ) N' →
    relVal (span n ⊓ G.tensor.left N) (G.tensor.left N') ≤
      (ε + exp (F'.card * (c n ^ 2 * ι n ^ 4 / 3) / 2 + ε * (κ n ^ 2 / (F n).card)) * relVal N N') * val (span n)
  Holds : (M : ℕ → G.Sub) → (D : ℝ → ℝ) → Prop
  holds_zero : ∀ M, Holds M 0
  holds_span : ∀ {D}, 0 ≤ D → Holds span D
  holds_mono : ∀ {M M' D D'}, Holds M D → M ≤ M' → 0 ≤ D' → D' ≤ D → Holds M' D'
  holds_inf : ∀ {M M' D}, 0 ≤ D → Holds M D → Holds M' D → Holds (M ⊓ M') D
  holds_sup : ∀ {M D D'}, 0 ≤ D → 0 ≤ D' → Holds M D → Holds M D' → Holds M (D ⊔ D')
  holds_step : ∀ {F' σ} {m : ℕ → ℝ} {m₀ a b b' s t : ℝ}, IsShare F F' σ → Tendsto m atTop (𝓝 m₀) → 0 < m₀ →
    (∀ᶠ n in atTop, Fits (m n + ι n) (b - a)) → b' < b → 0 < s → t + s < σ * m₀ →
    Holds (fun n => G.tensor.left ((G.copySum (F' n) fun _ => S.stairs (m n) a b).step (t * κ n)))
      (s • block a b')
  bezout : ∀ {M D}, Holds M D → IsStep D → 0 ≤ D → 1 < deg D →
    Tendsto (fun n => relVal (span n) (M n) / val (span n)) atTop (𝓝 0)

end FontaineMazurTheory.FirstCurve
