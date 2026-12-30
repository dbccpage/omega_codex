import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.GluedVariety
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Coaction
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.Main
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.Factors
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.ReferenceLattice
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Polarisation
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Operators

namespace ShtukaTheory.Abelian.Order

theorem glued {ℓ : ℕ} [Fact ℓ.Prime] [Chebotarev] [ElementFunctorNoiseTheory] [StateTheory] [HeightAverageLaws] {M : Moduli ℓ} [M.Germs]
    {V : WeightOne ℓ} {e : Qbar →+* ℂ} (D : Reference.Data M V e) (W : HeightedPlaceSystem) [W.HasShtukas] [Theta.Theorem W]
    [Theta.Corollary W] [Gluing.Entries W] [Gluing.Theorem W]
    (fixed : ∀ (I : Index) (a : I → D.primes), I.HasSize (fun i => (D.v (a i)).p) 1 → D.Fixed W a ∧ D.Coacts W a) :
    V.Glued M := by
  obtain ⟨C, seeds⟩ := Lifts.seeds W D (Nat.mul_pos four_pos (Module.finrank_pos (R := ℤ_[ℓ]) (M := V.O)))
  refine glued_of_seeds D W fun I a size => seeds I a size (fixed I a size).1 (fixed I a size).2 ?_
  exact ((fixed I a size).1.vectors.coaction' (polarises _ _) Lifts.shortSpan Lifts.traceBound).some

end ShtukaTheory.Abelian.Order
