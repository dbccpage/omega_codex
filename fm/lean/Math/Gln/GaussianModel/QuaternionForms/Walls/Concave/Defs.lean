import Gln.GaussianModel.QuaternionForms.Walls.Space
import Gln.GaussianModel.QuaternionForms.Walls.Brackets.Main

namespace QuaternionForms.Variety
open Walls MeasureTheory
open scoped ENNReal

variable {B R ι : Type} [NRing B] [NRing R] [Fintype ι] (Z : Variety B R ι) (y : Pt B)

structure HasWalls (μ : Multiset (Z.space y → ℝ) → Measure (Z.space y)) : Prop extends IsWalls (Z.coords y) (Fintype.card ι) μ where
  zeros {ψ : ι → Pt R → ℝ≥0∞} {K S} : (∀ i, Z.IsMinimum y i (ψ i) ∧ PolyhedralOn (Z.coords y) (fun x => (ψ i x).toReal) K) → MeasurableSet S →
    (∀ x ∈ S, K ∈ boxes (Z.coords y) x) → μ (Finset.univ.val.map fun i x => (ψ i x).toReal) S = Z.zerosOn y ψ S

end QuaternionForms.Variety
