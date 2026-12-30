import Gln.GaussianModel.MaassForms.AdicConstants.Completion.FiniteExtension
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Size

namespace SteinbergRankThree.Gauss.Primes
open GaussianFoundations GaussianFoundations.Galois Maass
open Maass.Adic (Scalars)

variable {K L : Lin}

theorem charZero_iff [Tensor K] [Tensor L] (j : SitedFieldEmbedding K L) : CharZero (Scalars K) ↔ CharZero (Scalars L) :=
  let f : Scalars K →+* Scalars L := Scalars.lift ((j.onEnd Unit).comp Scalars.val) fun c =>
    show On ∅ (j.onMap _).graph by simpa only [Hom.map_graph] using j.on c.on_val
  RingHom.charZero_iff f.injective

theorem charZero_iff_part [Tensor K] [Tensor L] {F : SubField K} (j : PartialFieldEmb F L) : CharZero (Scalars K) ↔ CharZero (Scalars L) :=
  (charZero_iff F.incl).symm.trans (charZero_iff j.toSitedFieldEmbedding)

theorem charZero_of_wide [World L] {τ : Scale} (𝓦 : Wide τ ℚ L) : CharZero (Scalars L) :=
  (RingHom.charZero_iff (𝓦.scalars Adic.Admissible.const).injective).1 inferInstance

end SteinbergRankThree.Gauss.Primes
