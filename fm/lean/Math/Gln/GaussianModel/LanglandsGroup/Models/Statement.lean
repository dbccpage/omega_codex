import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Defs
import Gln.GaussianModel.LanglandsGroup.Models.Defs

namespace LanglandsGroupTheory.Statement
open GaussianFoundations

def EquippedFieldCarriesAll : Prop := ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L), Equipped L → CarriesAll Θ

def EquippedExists : Prop := ∃ (L : Lin) (_ : World L), Integers.Large L ∧ Nonempty (Integers.Theta L) ∧ Equipped L

end LanglandsGroupTheory.Statement
