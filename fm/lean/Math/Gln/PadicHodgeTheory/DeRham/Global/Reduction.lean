import Gln.PadicHodgeTheory.DeRham.Global.DeRhamOfAdmissible
import Gln.PadicHodgeTheory.DeRham.Global.Statement
import Gln.PadicHodgeTheory.DeRham.Global.AbsolutelyIrreducible

noncomputable section

open FontaineMazurTheory FontaineMazurTheory.Local

namespace GlobalDeRham

theorem arithmeticRepresentationsAreDeRham_of_loc (loc : ∀ (ℓ : ℕ) [Fact ℓ.Prime], DeRhamLocal.Loc ℓ) :
    ArithmeticRepresentationsAreDeRham :=
  arithmeticRepresentationsAreDeRham_of_admissible fun ℓ _ _ _ _ _ _ _ _ _ _ _ _ _ form step _ b e =>
    isAdmissible_leftRep (loc ℓ) form step b e

end GlobalDeRham
