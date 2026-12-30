import Gln.Reciprocity.FontaineMazur.Local.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Height

noncomputable section

open MeasureTheory Set Real

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {W : Bundle Λ}

structure Sites.IsRegular (T : Sites K Λ) (g : Gauge K) (ε M : ℝ) (y : Pt K → RealFiltration W.Sub) : Prop where
  pos : 0 < ε
  one_le : 1 ≤ M
  height : ∃ c u₀ : ℝ, ∀ x : Pt K, u₀ ≤ x.u → ∃ z, dist (y x) z ≤ ε ∧ z.IsBounded M ∧ HtLE z (c * x.freq)
  continuous : ∃ u₀ : ℝ, ∀ x x' : Pt K, u₀ ≤ x.u → g.dist x x' ≤ M⁻¹ → dist (y x) (y x') ≤ ε
  congruent : ∃ u₀ : ℝ, ∀ x : Pt K, u₀ ≤ x.u → ∀ η > (0 : ℝ), ∃ u₁ : ℝ, ∀ X : Pt K, u₁ ≤ X.u → ∀ A : Set T.Place,
    MeasurableSet A → volume A ≠ ⊤ → (∀ v ∈ A, (T.prime v).Prime ∧ g.dist (T.frob v * x) X ≤ M⁻¹) →
    defect ((x.freq / M) • T.depth A) (y X) (y x) ≤ ε ^ 2 * (x.freq / M * volume.real A) + η * X.freq

end FontaineMazurTheory.Local
