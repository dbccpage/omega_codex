import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.DegreeShifting
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.ConstantLabelWeights
namespace ReciprocityAssembly
open RegularReciprocity RegularReciprocity.St
theorem l2 : FontaineMazurPotSemistableCases ∧ FontaineMazurDeRhamCases := SemistableCompatibility.End.fontaineMazur_polarised_potSemistable_and_deRham
theorem purity_deRham_and_potSemistable : FontaineMazurPureWeights .dR ∧ FontaineMazurPureWeights .pst :=
  have h := SemistableCompatibility.End.potential_automorphy_of_galoisRep galM_false iwahoriSemistableGaloisRep_holds
  ⟨ReciprocityAssembly₂.l4pure galoisRepExistsAlmostEverywhere_holds h.1, ReciprocityAssembly₂.l4pure galoisRepExistsAlmostEverywhere_holds h.2⟩
end ReciprocityAssembly
