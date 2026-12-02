import Mathlib
import representation_theory.saxl.Main
import representation_theory.universal_square.finite.DegreeRegionData14

namespace OAI

/-! Degree Union Data 14. -/

section

namespace UniversalTensorSquare

def degreeHalfRegions14 : List PrefixRegion := [degreeRegion14_0,degreeRegion14_2]

lemma degreeHalfHeight14 : ∀ R ∈ degreeHalfRegions14, firstBound 14 R.1 ≤ 13 := by decide +kernel

lemma degreeHalfWidth14 : ∀ R ∈ degreeHalfRegions14, firstBound 14 R.2 ≤ 13 := by decide +kernel

end UniversalTensorSquare
end

end OAI
