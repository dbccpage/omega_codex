/-! Source slices and target mappings are recorded in the companion proof table. -/
namespace Reasoning.TriplePresentationEvidence

structure TriplePresentation where
  first : Int
  second : Int
  third : Int
deriving DecidableEq, Repr

def extensionPositive : TriplePresentation := ⟨1, -1, 1⟩

def extensionNegative : TriplePresentation := ⟨1, -1, -1⟩

def tripleSquares (value : TriplePresentation) : Int × Int × Int :=
  (value.first * value.first, value.second * value.second,
    value.third * value.third)

theorem two_coordinates_do_not_determine_third :
    extensionPositive.first = extensionNegative.first ∧
      extensionPositive.second = extensionNegative.second ∧
      extensionPositive.third ≠ extensionNegative.third ∧
      tripleSquares extensionPositive = tripleSquares extensionNegative := by
  decide

end Reasoning.TriplePresentationEvidence
