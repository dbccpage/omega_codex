import Gln.Results.AllFields.NonSemisimple.AutomorphicClauses
import Gln.Results.AllFields.Constituents.AutomorphicRealisation
import Gln.Results.AllFields.Constituents.ZelevinskyOrder
import Gln.Results.AllFields.NonSemisimple.MultisetCharacters
import Gln.Results.AllFields.Constituents.ZelevinskySubquotient
import Gln.Results.AllFields.Constituents.LocalTensorFactor
import Gln.Results.AllFields.Constituents.LanglandsLemma
import Gln.Results.AllFields.NonSemisimple.WeilDeligneExactness
import Gln.Results.AllFields.NonSemisimple.WeilDeligneModels
import Gln.Results.AllFields.NonSemisimple.FieldOfRationality

set_option autoImplicit false

namespace SectionsAndComplements.Close.Gs

theorem automorphy {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F] : Automorphy rec F := fun _ _ _ _ _ _ =>
  isAutomorphic L st_order st_cut (st_realise st_order st_subquotient (st_constituent st_factor)) st_support st_exact

theorem result : Result := fun a ε rec L F _ _ =>
  have h := automorphy L F
  ⟨h, fun ℓ r _ ι ρ ψ g i m => st_rational (st_models st_order st_cut) a ε rec L F ℓ r ι ρ ψ g i m fun P φ p => ((h ℓ r ι ρ ψ g i m).constituents P φ p).1⟩

end SectionsAndComplements.Close.Gs
