import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Defs

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} (P : PrimeDepths Λ)

structure IsSample (σ t : ℝ) (y : ℝ → G.Sub) : Prop where
  pos : 0 < t
  tame : Tame P atTop y
  height : ∀ᶠ u in atTop, NearHeight (y u) (σ * t) (σ * t * exp u)
  le_val : ∀ᶠ u in atTop, (1 - σ) * t ≤ val (y u)
  semistable : ∀ R : ℝ → G.Sub, Rational P atTop R → ∀ᶠ u in atTop, val (G.tensor.left (y u) ⊓ R u) ≤ t * (val (R u) + σ)

structure Closes (σ t : ℝ) (y A R : ℝ → G.Sub) : Prop where
  rational : Rational P atTop R
  relVal_le : ∀ᶠ u in atTop, relVal (G.tensor.left (y u) ⊓ G.tensor.right (A u)) (R u) ≤ σ * t
  val_le : ∀ᶠ u in atTop, val (R u) ≤ val (A u) + σ

def Closable (A : ℝ → G.Sub) : Prop :=
  ∀ σ > (0 : ℝ), ∃ (t : ℝ) (y : ℝ → G.Sub), IsSample P σ t y ∧ ∀ c : ℝ, ∃ R, Closes P σ t y (fun u => A (u + c)) R

end FontaineMazurTheory.Monodromy
