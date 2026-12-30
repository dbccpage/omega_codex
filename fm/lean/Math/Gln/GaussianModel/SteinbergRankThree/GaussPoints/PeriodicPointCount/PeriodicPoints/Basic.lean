import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.InvariantMean

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Filter Topology MeasureTheory
open scoped MatrixGroups NNReal

section
variable (p : ℕ) [Fact p.Prime]

def integers : Subgroup SL(3, ℚ_[p]) := (Matrix.SpecialLinearGroup.map (PadicInt.Coe.ringHom (p := p))).range

variable {p}

theorem mem_integers {g} : g ∈ integers p ↔ ∀ i j, ‖g.1 i j‖ ≤ 1 := by
  refine ⟨fun ⟨k, e⟩ i j => e ▸ (k.1 i j).2, fun h => ?_⟩
  let m : Matrix (Fin 3) (Fin 3) ℤ_[p] := .of fun i j => ⟨g.1 i j, h i j⟩
  exact ⟨⟨m, Subtype.ext ((PadicInt.Coe.ringHom.map_det m).trans g.2)⟩, rfl⟩

theorem isOpen_integers : IsOpen (integers p : Set SL(3, ℚ_[p])) := by
  rw [show (integers p : Set SL(3, ℚ_[p])) = ⋂ (i) (j), (·.1 i j) ⁻¹' Metric.closedBall 0 1 by ext; simp [mem_integers]]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (continuous_subtype_val.matrix_elem i j)

theorem isCompact_integers : IsCompact (integers p : Set SL(3, ℚ_[p])) := by
  rw [show (integers p : Set SL(3, ℚ_[p])) = Subtype.val ⁻¹' (Metric.closedBall 0 1).matrix from
    Set.ext fun g => mem_integers.trans (forall₂_congr fun _ _ => mem_closedBall_zero_iff.symm)]
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_closedBall (0 : ℚ_[p]) 1).matrix

end

variable [Datum]

structure IsInertCompactOpen (I : Set SL(3, ℚ_[ℓ])) : Prop where
  isCompact : IsCompact I
  isOpen : IsOpen I
  inert {δ} : Γ.toSL δ ∈ I → Inert δ.1.1

def fixedBy (I : Set SL(3, ℚ_[ℓ])) : Set Special := {x | ∃ δ, Γ.toSL δ ∈ I ∧ δ.1.1 ∈ x.pt.field}

instance isHaarMeasure_comap : (volume.comap G.toGt).IsHaarMeasure := .comap (mH := inferInstance) volume G.isOpenEmbedding_toGt

def scale : ℝ≥0 := (volume.comap G.toGt).haarScalarFactor volume

theorem scale_pos : 0 < scale := Measure.haarScalarFactor_pos_of_isHaarMeasure ..
theorem comap_toGt : volume.comap G.toGt = scale • volume := Measure.isMulLeftInvariant_eq_smul ..

end SteinbergRankThree.Gauss.Count.Points
