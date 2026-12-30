import Gln.Results.AllFields.Transfers.TwistedStatement
import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SectionsAndComplements.Close.Gq
open FunctorialLifts

def A_twisted : Prop := ForAll fun rec F _ _ _ _ _ _ _ _ ψ => Over F fun E' _ _ _ n' => ∀ u : _ →* LGroup ℂ F E' n', IsLHom u → TwistedTransfers rec u ψ
def GeometricRepresentationsStep : Prop := All fun _ rec F _ _ => Over F fun E _ _ _ n => ∀ (ℓ : ℕ) [Fact ℓ.Prime] j (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible _ F E n), GeometricRepresentations₂ rec j ι ρ

theorem more_of (p : A_twisted) (q : GeometricRepresentationsStep) : More := fun x ε r L F _ _ s E _ _ _ n => ⟨p x ε r L F s E n, q x ε r L F s E n⟩

end SectionsAndComplements.Close.Gq
