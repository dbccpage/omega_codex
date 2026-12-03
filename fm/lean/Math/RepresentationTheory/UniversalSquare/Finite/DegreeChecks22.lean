import Mathlib
import representation_theory.saxl.Main
import representation_theory.universal_square.finite.DegreeCover22
import representation_theory.universal_square.finite.DegreeRegions22

namespace OAI

/-! Degree Checks 22. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeCheck22 : ∀ d ∈ List.range 5, ∀ e ∈ List.range 5,
    ∀ a ∈ List.range degreeRows22_0.length, ∀ c ∈ List.range degreeRows22_0.length,
      semanticResidualCheck 22 4 6 (d+1) (e+1) (a+1) (c+1) degreeRows22_0 degreeP22 := by
  intro d hd e he a ha c hc
  exact regionCheck_sound_diagram degreeDiagramRegionsChecked22 (degreeCover22 d hd e he a ha c hc)

end UniversalTensorSquare
end
end

end OAI
