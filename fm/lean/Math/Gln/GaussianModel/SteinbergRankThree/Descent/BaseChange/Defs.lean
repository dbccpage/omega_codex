import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension

noncomputable section

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety

variable {G : HaarGroup}

variable (G) in
structure Base where
  (k Ω : Lin)
  [tensor : Tensor k]
  [complete : Complete k]
  [rich : IsRich k]
  [tensorΩ : Tensor Ω]
  [completeΩ : Complete Ω]
  [isRich_ambient : IsRich Ω]
  P : Type
  [action : MulAction G P]
  S : Surface Ω G P
  v : S.Var
  [pointed : v.Pointed]
  connected : v.Connected
  const : SitedFieldEmbedding k Ω
  const_eq : v.const = const.range

namespace Base

attribute [instance] tensor complete rich tensorΩ completeΩ isRich_ambient action pointed

variable (A : Base G)

abbrev V : Variety A.Ω := A.v.variety
abbrev SurfaceClass : Type := A.v.variety.Cl
abbrev H : A.SurfaceClass := A.v.H

def act (g : G) : A.SurfaceClass →L[ℝ] A.SurfaceClass := (Surface.Var.Map.act A.v g).towerHom.cl

structure IsTrue (y : A.SurfaceClass) : Prop where
  prim : A.H ⬝ y = 0
  nef : ∃ c : ℝ, Nef (c • A.H + y) ∧ Nef (c • A.H - y)

structure Over extends Base G where
  base : SitedFieldEmbedding A.k k
  ground : A.v.toGround.Hom v.toGround
  ground_const {ι : Type} [Finite ι] (X : A.k.Sub ι) : ground.emb (A.const X) = const (base X)
  frames_eq : v.frames = ground.frame '' A.v.frames
  bound_eq : S.bound = A.S.bound
  nhd_eq : S.nhd = A.S.nhd

abbrev self : A.Over := ⟨A, .id _, .refl _, fun _ => rfl, (Set.image_id _).symm, rfl, rfl⟩

variable {A}

@[ext] structure Over.Hom (B C : A.Over) where
  emb : SitedFieldEmbedding B.k C.k
  comm : emb.comp B.base = C.base

namespace Over

variable {B C E : A.Over}

@[simps] protected def id (B : A.Over) : B.Hom B := ⟨.id _, rfl⟩
@[simps] def incl (B : A.Over) : A.self.Hom B := ⟨B.base, rfl⟩
@[simps] def Hom.comp (g : C.Hom E) (f : B.Hom C) : B.Hom E := ⟨g.emb.comp f.emb, (congrArg g.emb.comp f.comm).trans g.comm⟩

end Over
end Base
end SteinbergRankThree.Descent
