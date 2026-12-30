import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Defs
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.CurveSquare.Main
import Gln.GaussianModel.Foundations.Graphs.Main
import Gln.GaussianModel.MaassForms.Variety.Hull.Map

noncomputable section
namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : GaussianFoundations.Curve L Z) {ι : Type} [Finite ι]

def constOf : SubField L := ⟨c.C.toClass, c.closed_const, fun _ _ => c.const_perm.2⟩
def algOf : SubField L := ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩

@[simp] theorem constOf_apply {X : L.Sub ι} : constOf c X ↔ c.C X := .rfl
@[simp] theorem algOf_apply {X : L.Sub ι} : algOf c X ↔ c.Alg X := .rfl

structure Larger (K : Lin) [Tensor K] where
  const : SubField K
  emb : PartialFieldEmb (algOf c) K
  act : Galois.Action Z K
  emb_const {ι : Type} [Finite ι] {X : L.Sub ι} : c.C X → const (emb X)
  generate : const ⊔ emb.range = ⊤
  swaps : const.Swaps ⊤
  const_swaps_alg : (constOf c).Swaps (algOf c)
  act_emb {ι : Type} [Finite ι] (z) {X : L.Sub ι} : c.Alg X → act z (emb X) = emb (c.tr z X)
  act_const {ι : Type} [Finite ι] (z) {X : K.Sub ι} : const X → act z X = X

end SteinbergRankThree.Constants
