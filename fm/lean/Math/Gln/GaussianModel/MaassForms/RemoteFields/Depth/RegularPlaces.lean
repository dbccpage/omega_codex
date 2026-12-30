import Gln.GaussianModel.Foundations.Motives.Reductions.Order

namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Motives Filter MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

theorem ae_regular (p) : ∀ᵐ v ∂placesOver D p, RegularPlace v ∧ 0 < order (D.div p) v := (ae_liesOver D p).mono fun _ h => ⟨h.regular, h.pos⟩

theorem most_regular : ∀ᶠ x in most D, RegularPlace x.2 ∧ 0 < order (D.div x.1) x.2 := most_le_likely (likely_of_ae (.of_forall (ae_regular D)))

end Maass.Remote
