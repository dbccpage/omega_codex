import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SplittingModule
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
namespace RegularReciprocity
theorem berger : BergerDeRhamPotSemistable := fun p n _ H ρ h => by
  obtain ⟨H', a, b⟩ := PhiModuleTheory.mono p n H ρ ((PadicHodgeComparison.deRham_iff₂ ..).1 h)
  exact ⟨H', a, (PadicHodgeComparison.semistable_iff₂ ..).2 b⟩
end RegularReciprocity
