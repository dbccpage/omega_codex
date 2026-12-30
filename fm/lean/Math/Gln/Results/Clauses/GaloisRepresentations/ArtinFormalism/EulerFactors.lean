import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.Statement
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.EulerWeilDeligneFactors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.Formal
open LocalLanglandsTheory

theorem s_euler (H : Artin.Correspondence) : ForPairs fun {k} _ _ ρ A =>
    ∀ v (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure k) v) s, LocalLanglandsTheory.localLFactorInv A v s = Φ.euler (dual ρ) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  rintro k _ n ρ A ⟨r, h, ⟨i, a, e⟩, c⟩ v Φ s
  have E (x : k) : i.symm.toRingEquiv (algebraMap k _ x) = algebraMap k Qb (RingEquiv.refl k x) := i.symm.commutes x
  let u := dual ((MulAut.conj a).toMonoidHom.comp ρ)
  obtain rfl : r = ArtinSatoTate.dualI (u.comp (ArtinSatoTate.Tr.cjM _ _ E).symm.toMonoidHom) := MonoidHom.ext fun g => (e g).trans rfl
  have hv : v = ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv (RingEquiv.refl k)) v := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => Iff.rfl)
  rw [((((H.2.2.2.1 k).2 n _ h).2 A c).2.2.2.2.2 v).1, atPlace_linv_eq_euler h v (ArtinSatoTate.Tr.trFrob _ _ E Φ v hv), ArtinSatoTate.Tr.euler_tr]
  exact (euler_conj Φ (inverseTranspose ℂ n a) (fun g => show inverseTranspose ℂ n (a * ρ g * a⁻¹) = _ * inverseTranspose ℂ n (ρ g) * _ by rw [map_mul, map_mul, map_inv]) _).symm

end MainClauses.ArithmeticGeometry.Formal
