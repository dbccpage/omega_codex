import Gln.GaussianModel.SteinbergRankThree.Coordinates.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.GroundField

noncomputable section

namespace SteinbergRankThree.Surface.Ext
open GaussianFoundations GaussianFoundations.Galois Maass

variable {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {κ : Type} [Finite κ] {S : Surface K G P} {S' : Surface K' G P'} (e : S.Ext S') (v : S'.Var)

structure Under : Prop where
  const : e.emb.range ≤ v.const
  frames {T} : T ∈ S.frames → e.frame T ∈ v.frames

end SteinbergRankThree.Surface.Ext
