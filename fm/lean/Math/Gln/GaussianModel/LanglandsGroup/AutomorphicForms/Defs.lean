import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Defs
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Statement

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers

def CarriesAll {L : Lin} [World L] (Θ : Integers.Theta L) : Prop :=
  ∀ ⦃Z : Flow⦄ ⦃N : Cover Θ Z⦄, IsAbsolute N → ∀ (E : Type) [Field E] [NumberField E],
    Nonempty (Labels N E) ∧ ∀ (Λ : Labels N E) (α), Statement.IsObject α → Λ.Represents α

end LanglandsGroupTheory
