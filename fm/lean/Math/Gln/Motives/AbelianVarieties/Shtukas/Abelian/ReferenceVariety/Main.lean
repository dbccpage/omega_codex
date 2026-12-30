import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Assembly
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Main
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Ordinary.Main
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.SeparatedEigenvalues.Main
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.ReferenceLattice

namespace ShtukaTheory.Abelian.Reference

theorem dataExist {ℓ : ℕ} [Fact ℓ.Prime] [Chebotarev] [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] (W : HeightedPlaceSystem) [W.HasShtukas]
    (M : Moduli ℓ) {V : WeightOne ℓ} (con : V.Connected) (e : Qbar →+* ℂ) (b : ℕ → ℕ) :
    ∃ D : Data M V e, b D.h ≤ D.v₁.p ∧ ∀ a, b D.h ≤ (D.v a).p :=
  exists_data W (ordinaryTheorem ℓ) (Separated.separatedTheorem ℓ) approximation (fun _ h _ c => Order.framesExist h c) M con e b

end ShtukaTheory.Abelian.Reference
