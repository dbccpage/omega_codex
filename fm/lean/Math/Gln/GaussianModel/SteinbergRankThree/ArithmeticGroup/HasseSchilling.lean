import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling.Main

namespace SteinbergRankThree

open NumberField Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

variable [Datum]

theorem divisionReducedNorm_surjective : Surjective divisionReducedNorm := Hasse.exists_divisionReducedNorm_eq

theorem mem_Gt_iff_reducedNorm {h : Addrˣ} : h ∈ Gt ↔ ∃ a : E, reducedNorm₂ h.1 = algebraMap E Scal a := by
  refine ⟨fun ⟨δ, e⟩ => ⟨divisionReducedNorm δ, by simpa using congr($e.symm.1)⟩, fun ⟨a, e⟩ => ?_⟩
  obtain ⟨δ, rfl⟩ := divisionReducedNorm_surjective a
  exact ⟨.mk0 δ fun z => (unitReducedNorm₂ h).ne_zero (by simp [e, z]), Units.ext (by simp [e])⟩

end SteinbergRankThree
