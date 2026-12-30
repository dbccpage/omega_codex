import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow}

structure Enlargement (N : Cover Θ Z) (k K : Lin) [Tensor k] [Complete k] [Tensor K] where
  base : PartialFieldEmb (constants L) k
  old : PartialFieldEmb N.field K
  const : SitedFieldEmbedding k K
  act : Galois.Action Z K
  eq_const_base {ι : Type} [Finite ι] {X : L.Sub ι} : Neutral X → old X = const (base X)
  generate : const.range ⊔ old.range = ⊤
  act_original {ι : Type} [Finite ι] (z) {X : L.Sub ι} : N.field X → act z (old X) = old (N.act z X)
  act_const {ι : Type} [Finite ι] (z) (X : k.Sub ι) : act z (const X) = const X

namespace Enlargement
variable {N : Cover Θ Z} {k K : Lin} [Tensor k] [Complete k]

attribute [simp] act_const

def Over [Tensor K] (𝓔 : Enlargement N k K) {F : SubField L} (e : PartialFieldEmb F k) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → e X = 𝓔.base X

structure ExtendsHeights [World K] (𝓔 : Enlargement N k K) : Prop where
  const_le : 𝓔.const.range ≤ constants K
  bdl_iff {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → (Bdl (𝓔.old X) ↔ Bdl X)
  ht_eq {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → Bdl X → ht (𝓔.old X) = ht X

end Enlargement
end SteinbergRankThree.Constants
