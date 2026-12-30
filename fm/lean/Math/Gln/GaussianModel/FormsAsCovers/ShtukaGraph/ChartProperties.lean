import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Defs

namespace FormsAsCovers.Graph
open Grand Grand.Limit NumberField Tube Filter Topology
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [PairPlaces n P]

noncomputable abbrev pole (p : P) : ℝ := (pair p).chain.z

noncomputable abbrev seen (p : P) (h : linearGL n) : Chain n := view (pair p).chain h

variable (P) in
structure Chart (h : linearGL n) (N : Set (linearGL n)) (C : ℝ) where
  depth : P → ℝ
  divisor : IsDivisor depth
  frame : P → linearGL n
  Label : Type
  [metric : PseudoMetricSpace Label]
  [proper : ProperSpace Label]
  label : P → Label
  centre : Label
  radius : ℝ
  isLabel : IsLabel pole depth label
  tube (p : P) : pole p = 0 ∧ 0 < depth p →
    Stays (seen p (frame p)) ∧ depth p ≤ duration (seen p (frame p)) ∧ frame p ∈ N
  affine : IsAffine {p | pole p = 0 ∧ 0 < depth p}
  flat (i j : Fin (frank n)) : FlatOn {p | pole p = 0 ∧ 0 < depth p} fun p => duration (seen p (frame p)) + left (seen p (frame p)) i + right (seen p (frame p)) j
  eq (p : P) : pole p = 0 ∧ 0 < depth p → dist (label p) centre < radius → (∀ j, left (seen p (frame p)) j + right (seen p (frame p)) j ≤ C * duration (seen p (frame p))) →
    depth p = duration (seen p (frame p))
  near : ∀ᶠ k in 𝓝 h, ∀ p, Stays (seen p k) → (∀ j, left (seen p k) j + right (seen p k) j ≤ C * duration (seen p k)) → 0 < depth p ∧ dist (label p) centre < radius ∧
    duration (seen p (frame p)) = duration (seen p k) ∧ left (seen p (frame p)) = left (seen p k) ∧ right (seen p (frame p)) = right (seen p k)

attribute [instance] Chart.metric Chart.proper

end FormsAsCovers.Graph
