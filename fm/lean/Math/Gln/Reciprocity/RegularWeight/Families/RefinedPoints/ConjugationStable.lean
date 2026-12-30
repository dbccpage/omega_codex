import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugationConditions
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements

namespace Classicality

theorem refinedPointConjStable_holds : Classicality.T.RefinedPointConjStable := by
  intro p _ H f N W α ρ X h hi
  obtain ⟨hF, hC, hW, hα, A, hA, hch⟩ := h
  exact ⟨NonPolarizableAndCovers.RefinedPointConjugation.finiteRep_conjugateRep X hF hi, NonPolarizableAndCovers.RefinedPointConjugation.crystalline_conjugateRep X hC, fun δ => ⟨(hW δ).1, NonPolarizableAndCovers.RefinedPointConjugation.deRhamBasis_conj X (hW δ).2⟩, hα, A,
    NonPolarizableAndCovers.RefinedPointConjugation.frobeniusMatrix_conjugateRep X hA, hch⟩

end Classicality
