import Gln.Reciprocity.FontaineMazur.Registers.Model
import Gln.Reciprocity.FontaineMazur.Traces.Pairing

noncomputable section

open CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal

namespace FontaineMazurTheory.Local.Lattice

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V σ A : Type} [Fintype V] [Fintype σ] [Finite A] [Nonempty A]

def totalSize (d : V → Λ) : ℝ := ∑ k, size (d k)

def share (d : V → Λ) (k : V) : ℝ := size (d k) / totalSize d

def bary {d : V → Λ} (h : Depth.Apart Finset.univ d) (z : V → G.points.Point A) : G.points.Point A :=
  (totalSize d)⁻¹.toNNReal • Registers.Point.gradient h z

open Classical in
def IsBalanced (d : V → Λ) (cls : V → σ) (ε : ℝ) : Prop :=
  0 < totalSize d ∧ ∀ j, |Fintype.card σ * (∑ k with cls k = j, share d k) - 1| ≤ ε

def datum (P : Points) (s : ℕ) : Bool → P.Point A → P.Point A
  | true, x => (s : ℝ≥0) • x
  | false, x => (s : ℝ≥0) • (x ∔ P.whole A) ∔ P.neg A

end FontaineMazurTheory.Local.Lattice
