import Gln.Reciprocity.RegularWeight.Statements.EndStatements.Reciprocity
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.NotPotentiallyAbelian
namespace RegularReciprocity.St
def ReciprocityCompatibleAtP : Prop := Reciprocity ∧ LocalGlobalFullAtP ∧ BigExist ∧ ExistsNonDeRhamCharacter
def ReciprocityCompatibleEverywhere : Prop := ReciprocityCompatibleAtP ∧ LocalGlobalSemisimple ∧ LocalGlobalFull ∧ GaloisRepresentationExists ∧ ∀ k, ReciprocityAtAllUnramified k ∧ FontaineMazurExactUnramified k
end RegularReciprocity.St
