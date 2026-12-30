import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Defs

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

def number (T T' : Frame Ω G P) (β : Profile G) (r r' : Root Ω G P) (I : Ω.Sub Unit) : ℝ :=
  exc (T.space ⊓ T'.space ⊓ (r.source ⊓ r'.source)) (I ⊔ (r.rootRelations T β ⊔ r'.rootRelations T' β))

structure Sized (u w : ℝ) (T : Frame Ω G P) : Prop where
  mem : T ∈ v.frames
  lo : u ≤ T.width
  hi : T.width ≤ w * u

structure Four (T T' : Frame Ω G P) (Q Q' : Set Site) : Prop where
  frames : Disjoint T.sites T'.sites
  left : Disjoint (T.sites ∪ T'.sites) Q
  right : Disjoint (T.sites ∪ T'.sites) Q'
  roots : Disjoint Q Q'
  countable : Q.Countable
  countable' : Q'.Countable

variable [IsRich Ω]

abbrev moved (g : G) (X : Sys Ω) : Sys Ω := X.map (Surface.Var.Map.act v g).emb.toPPoint

abbrev shifted [v.Pointed] (g : G) : v.variety.Cl →L[ℝ] v.variety.Cl := (Surface.Var.Map.act v g).towerHom.cl

end

end SteinbergRankThree.Picard.Modules
