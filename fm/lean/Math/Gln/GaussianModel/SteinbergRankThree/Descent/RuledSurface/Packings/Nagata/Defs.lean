import Gln.GaussianModel.SteinbergRankThree.Surface.Variety

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}

structure Fresh (v : S.Var) (z : P) where
  old : S.Ground
  pointed : old.Pointed
  le : old.GroundLe v.toGround
  frames_eq : old.frames = v.frames
  generic : old.Generic z
  rational : v.Rational z

namespace Fresh
variable {v : S.Var} {z : P} (o : v.Fresh z)

abbrev var : S.Var := ⟨o.old, v.pt, v.generic.anti o.le⟩
abbrev centre : S.Var := ⟨o.old, z, o.generic⟩
instance : o.old.Pointed := o.pointed
abbrev incl : o.var.Map v := .ofLe o.le rfl

abbrev IsOverBaseField (X : Sys Ω) : Prop := X.Over o.old.const o.var.field

variable [IsRich Ω]

def value : PartialFieldEmb o.var.field Ω := (o.var.exists_emb o.generic).choose

structure VanishesOnCellModulo (E : Profile G) (C B : Ω.Sub Unit) : Prop where
  old : o.var.field B
  vanishes : o.centre.Vanishes E C (o.value B)

def Van (E : Profile G) (δ : ℝ) (Z X : Sys Ω) : Prop :=
  ∃ C N A B, sys C A = Z ∧ sys N A = X ∧ v.const C ∧ C ≤ N ∧ B ≤ N ∧ exc B A ≤ δ * X.rank ∧ o.VanishesOnCellModulo E C B

end Fresh
end SteinbergRankThree.Surface.Var
