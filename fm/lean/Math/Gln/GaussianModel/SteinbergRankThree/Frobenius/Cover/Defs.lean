import Gln.GaussianModel.SteinbergRankThree.Frobenius.Defs
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ArtinMap

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter
open GaussianFoundations.Ideles (Place DegOne)
open Maass.Legs (Selects)

variable [Datum] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {W : Weil Z}

structure Exhausts (N : Cover Θ Z) (div : Place E → L.Div) (l : Filter (Prime W)) : Prop where
  large : Tendsto Prime.p l atTop
  all {s t} : s ∈ l → t ∈ likely Θ.primes → ∀ᶠ v : DegOne E in cofinite, ∃ x ∈ s, ∃ y ∈ t,
    x.v = v.1 ∧ Selects Θ.primes div y.1 y.2 v.1 ∧ x.θ ∈ N.act.periods y.2

end SteinbergRankThree.Frobenius
