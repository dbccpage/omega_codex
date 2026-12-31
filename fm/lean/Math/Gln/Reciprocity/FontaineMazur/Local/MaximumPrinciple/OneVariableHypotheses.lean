import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Defs
import Gln.Reciprocity.FontaineMazur.Local.Fibres.GaugeCurves
import Gln.Reciprocity.FontaineMazur.Local.Fibres.RegularFamily

noncomputable section

open MeasureTheory Set Real

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}

structure IsMove (T : Sites K Λ) (g : Gauge K) (𝒱 : Set T.Place) (J : Subgroup K) (x z : Pt K)
    (θ δ δ' : ℝ) : Prop where
  discrete : ∀ j ∈ J, g.len ⟨0, j⟩ = 0 ∨ 1 ≤ g.len ⟨0, j⟩
  normal : ∀ j ∈ J, (z * x⁻¹).sheet⁻¹ * j * (z * x⁻¹).sheet ∈ J
  apart : x.u + 1 / 2 ≤ z.u
  depths : ∃ ϑ a c : ℝ, 0 < ϑ ∧ ϑ ≤ 1 ∧ 0 ≤ c ∧ δ ≤ ϑ * θ * a * x.freq ∧ ϑ * c * z.freq ≤ δ' ∧ ∀ v ∈ 𝒱,
    .ofReal a ≤ T.kernel v {φ | ∃ j ∈ J, g.dist (⟨0, j⟩ * (z * x⁻¹)) φ ≤ θ} ∧
    T.kernel v {φ | ∃ j ∈ J, 1 ≤ g.len ⟨0, j⟩ ∧ g.dist ⟨0, j⟩ φ < 1 / 4} ≤ .ofReal c

structure IsAnalytic (T : Sites K Λ) (g : Gauge K) (ε M : ℝ) (y : Pt K → RealFiltration G.Sub) : Prop where
  le_one : ε ≤ 1
  two_le : 2 ≤ M
  curves : ∃ (C : T.Curves G g) (M' : ℝ), C.BoundedBy M' ∧ HasMeasures T g C.curve
  doubling : g.Doubling M
  isRegular : T.IsRegular g ε M y

end FontaineMazurTheory.Local.Principle
