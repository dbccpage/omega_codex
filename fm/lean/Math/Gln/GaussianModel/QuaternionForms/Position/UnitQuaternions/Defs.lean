import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.Rotation

noncomputable section
namespace QuaternionForms
open MeasureTheory Quaternion Set
open scoped ENNReal
export GaussianFoundations.Lie (S3)

instance Spin.measurableSpace : MeasurableSpace ℍ := borel _
instance Spin.borelSpace : BorelSpace ℍ := ⟨rfl⟩

open Classical in
def haarOn (H : Subgroup S3) : Measure S3 :=
  if h : IsClosed (H : Set S3) then
    haveI : CompactSpace H := isCompact_iff_compactSpace.1 h.isCompact
    (Measure.haarMeasure (G := H) ⊤).map Subtype.val
  else 0

def newton (H : Subgroup S3) (a b : ℍ) : ℝ≥0∞ := ∫⁻ h, (‖a - b * h.1‖ₑ ^ 2)⁻¹ ∂haarOn H

def spinChar (n : ℕ) (q : S3) : ℝ := (Polynomial.Chebyshev.U ℝ n).eval q.1.re

@[ext] structure Shape (D : Type*) [Group D] [TopologicalSpace D] where
  graph : Subgroup (D × S3)
  closed : IsClosed (graph : Set (D × S3))
  onto (σ : D) : ∃ q, (σ, q) ∈ graph

namespace Shape
variable {D : Type*} [Group D] [TopologicalSpace D] (S : Shape D)

def H : Subgroup S3 := S.graph.comap (.inr D S3)

def rot (σ : D) : S3 := (S.onto σ).choose

def image (N : Subgroup D) : Subgroup S3 := (S.graph ⊓ N.prod ⊤).map (.snd D S3)

@[simp] theorem mem_H {q : S3} : q ∈ S.H ↔ (1, q) ∈ S.graph := .rfl
@[simp] theorem rot_mem (σ : D) : (σ, S.rot σ) ∈ S.graph := (S.onto σ).choose_spec
theorem mem_image {N : Subgroup D} {q : S3} : q ∈ S.image N ↔ ∃ σ ∈ N, (σ, q) ∈ S.graph := by simp [image, Subgroup.mem_prod, and_comm]
instance isClosed_H : IsClosed (S.H : Set S3) := S.closed.preimage (.prodMk_right 1)

end Shape
end QuaternionForms
