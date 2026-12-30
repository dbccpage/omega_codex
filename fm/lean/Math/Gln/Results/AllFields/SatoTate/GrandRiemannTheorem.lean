import Gln.Results.AllFields.SatoTate.GrandRiemann
import Gln.Results.AllFields.Lifts.Main

set_option autoImplicit false

namespace SectionsAndComplements.Close.Gb

theorem grandRiemann : ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], GrandRiemann ε rec F := fun a ε rec L F _ _ =>
  grandRiemann_of L fun s E _ _ _ n => have h := (FunctorialLifts.result a ε rec L F).2.2.2.2.2.2 s E n; ⟨h.1, h.2.1, h.2.2.1⟩

end SectionsAndComplements.Close.Gb
