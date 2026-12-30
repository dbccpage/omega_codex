import Gln.Reciprocity.FontaineMazur.Traces.Subgroups
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals

noncomputable section

open Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

def Boxes.NearlyAdditive {V G : Type} [Add V] [AddCommGroup G] (K : ℕ) (h : V → G) : Prop :=
  ∃ F : Finset G, F.card ≤ K ∧ ∀ x y, h (x + y) - h x - h y ∈ F

namespace Traces.Model

variable (M : Model) {Ω : Type} [Finite Ω] [Nonempty Ω]

def Opposes (s : Finset ℕ) (B : ℝ) (z : ∀ p, M.Place p → M.Point Ω) (m : M.Point Ω) (ε : ℝ) : Prop :=
  ∀ ⦃y c⦄, M.HeightLE y c → M.gain s B z y + ⟪y, m⟫ ≤ c / B + ε * ‖y‖

structure IsBoxData (z : ∀ p, M.Place p → M.Point Ω) (m : M.Point Ω) (ε r X : ℝ) : Prop where
  pos : 0 < X
  nonneg : 0 ≤ ε
  le : ε ≤ r
  norm_le : ‖m‖ ≤ r
  opposes : ∀ {w : ℝ≥0} {B : ℝ}, w ≤ 1 → 0 < B → M.Opposes (window w X) B z (w • m) ε
  exists_bound : ∃ a : ∀ p, M.Place p → ℝ,
    (∀ w : ℝ, 0 ≤ w → w ≤ 1 → |M.integral (window w X) a - w * ‖m‖ ^ 2| ≤ ε * r) ∧
    ∀ {B η}, M.IsBarycentre (window 1 X) B z η → ∀ p ∈ window 1 X, ∀ v,
      (M.atDepth v (B / p)).pair η (z p v) ≤ a p v + r * (ε + ‖η ∔ m‖)

def IsTight (z : ∀ p, M.Place p → M.Point Ω) (m : M.Point Ω) (e X : ℝ) : Prop :=
  ∃ ε r, M.IsBoxData z m ε r X ∧ ∀ {B η}, M.IsBarycentre (window 1 X) B z η → r * (ε + ‖η ∔ m‖) ≤ e

end Traces.Model

end FontaineMazurTheory
