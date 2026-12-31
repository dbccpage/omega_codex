import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.RankTwo.FatPointMass.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {K L M : Ground} {ι : Type} [Finite ι]

structure Origin (K : Ground) where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  G : GenericSurface Ω
  mass : G.HasMass
  base : SitedFieldEmbedding G.const.lin K.k
  change : G.surf.IsChange K.S base

attribute [instance] Origin.tensor Origin.complete

namespace Origin
variable (O : Origin K)

abbrev map (f : K.Hom L) : Origin L := { O with base := f.emb.comp O.base, change := O.change.trans f.change }

def emb : SitedFieldEmbedding O.Ω (Fun K.k) := (Fun.map O.base).comp O.G.toFun

def prod (s : Multiset Member) : Sys (Fun K.k) := O.emb.sysMap (O.G.prod s)

end Origin

structure Centre (K L : Ground) extends K.Hom L where
  value : PartialFieldEmb K.S.V.field L.k
  value_const {ι : Type} [Finite ι] (X : K.k.Sub ι) : value (Fun.const _ X) = emb X

def Ground.centre (K : Ground) : Centre K (K.upow (hyperfilter ℕ)) := ⟨K.diag _, (SitedFieldEmbedding.id _).toPartialFieldEmb _, fun _ => rfl⟩

def Centre.push (z : Centre K L) (f : L.Hom M) : Centre K M :=
  ⟨f.comp z.toHom, (f.emb.toPartialFieldEmb ⊤).comp z.value fun _ _ _ _ => trivial, fun X => congrArg (f.emb ·) (z.value_const X)⟩

@[ext] structure Ball where
  members : Multiset Member
  radius : ℝ
  pos : 0 < radius

namespace Ball

instance : SemilatticeSup Ball where
  le B B' := B.members ≤ B'.members ∧ B'.radius ≤ B.radius
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩
  le_antisymm _ _ h k := Ball.ext (h.1.antisymm k.1) (k.2.antisymm h.2)
  sup B B' := open Classical in ⟨B.members ∪ B'.members, min B.radius B'.radius, lt_min B.pos B'.pos⟩
  le_sup_left _ _ := open Classical in ⟨Multiset.le_union_left, min_le_left ..⟩
  le_sup_right _ _ := open Classical in ⟨Multiset.le_union_right, min_le_right ..⟩
  sup_le _ _ _ h k := open Classical in ⟨Multiset.union_le h.1 k.1, le_min h.2 k.2⟩

instance instInhabited : Inhabited Ball := ⟨0, 1, one_pos⟩

theorem le_def {B B' : Ball} : B ≤ B' ↔ B.members ≤ B'.members ∧ B'.radius ≤ B.radius := .rfl

end Ball
end RankTwoForms
