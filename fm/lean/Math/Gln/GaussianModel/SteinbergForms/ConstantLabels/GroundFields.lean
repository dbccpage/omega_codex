import Gln.GaussianModel.SteinbergForms.ConstantLabels.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.GroundFields
import Gln.GaussianModel.SteinbergRankThree.Line.Dilation.Embeddings

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms SteinbergRankThree Filter

variable {O : Origin} {Z : GaussianFoundations.Flow} {Θ : Integers.Theta O.L} {ι : Type} [Finite ι]

def _root_.SteinbergRankThree.Origin.Stretch.leg (S : O.Stretch) (N : Cover Θ Z) : PartialFieldEmb N.field S.L := (exists_stretches S.Λ N).choose

theorem _root_.SteinbergRankThree.Origin.Stretch.stretches (S : O.Stretch) (N : Cover Θ Z) : Stretches N S.Λ (S.leg N) := (exists_stretches S.Λ N).choose_spec

variable [SteinbergRankThree.Datum]

structure GroundField (S : O.Stretch) (𝒱 : Ultrafilter ℕ) where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  [adicField : AdicField (S.τ.outer 𝒱) K]
  deep : Deep S.W 𝒱 K
  test_neutral {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) {X : S.L.Sub ι} {θ : ℝ} : Neutral X → 0 < θ →
    ValuedField.test θ f (deep.hat (udiag 𝒱 _ X)) = rk (X.map f)

namespace GroundField
attribute [instance] tensor valued adicField
variable {S : O.Stretch} {𝒱 : Ultrafilter ℕ} (𝔊 : GroundField S 𝒱)

def point : Point S.L 𝔊.K := ⟨⟨𝔊.deep.hat.toLax.comp (udiag 𝒱 S.L).toLax, fun _ => (𝔊.deep.hat.rk_eq _).trans (Emb.rk_eq ..)⟩,
  fun g X => (congrArg (𝔊.deep.hat ·) ((udiag 𝒱 S.L).map_perm g X)).trans (𝔊.deep.hat.map_perm ..)⟩

theorem point_apply (X : S.L.Sub ι) : 𝔊.point X = 𝔊.deep.hat (udiag 𝒱 _ X) := rfl

def leg (N : Cover Θ Z) : Maass.PPoint N.field 𝔊.K := (𝔊.point.toPPoint ⊤).comp (S.leg N).toPPoint fun _ _ _ _ => trivial

theorem leg_apply (N : Cover Θ Z) (X : O.L.Sub ι) : 𝔊.leg N X = 𝔊.point (S.leg N X) := rfl

def neutral : PartialFieldEmb (constants S.L) 𝔊.K :=
  (𝔊.point.toPPoint _).toPartialFieldEmb fun _ _ _ _ x y => ((𝔊.point.rk_eq _).symm.trans (congrArg rk (𝔊.deep.hat_sup x y))).le

def const : PartialFieldEmb (constants O.L) 𝔊.K :=
  𝔊.neutral.comp ((Line.Stretch.const S.Λ).toPartialFieldEmb _) fun _ _ _ => Line.Stretch.neutral_const S.Λ

theorem const_apply (X : O.L.Sub ι) : 𝔊.const X = 𝔊.point (Line.Stretch.const S.Λ X) := rfl

theorem leg_neutral (N : Cover Θ Z) {X : O.L.Sub ι} (h : Neutral X) : 𝔊.leg N X = 𝔊.const X := by
  rw [leg_apply, (S.stretches N).const h, const_apply]

theorem test_const {κ : Type} [Finite κ] (f : GaussianFoundations.Mat ι κ) {X : O.L.Sub ι} {θ : ℝ} (h : Neutral X) (p : 0 < θ) :
    ValuedField.test θ f (𝔊.const X) = rk (X.map f) := by
  rw [const_apply, point_apply, 𝔊.test_neutral f (Line.Stretch.neutral_const S.Λ h) p, ← Hom.map_map, Emb.rk_eq]

end GroundField

def _root_.SteinbergRankThree.Ground.field {S : O.Stretch} {𝒱 : Ultrafilter ℕ} (𝔊 : SteinbergRankThree.Ground S 𝒱) : GroundField S 𝒱 := ⟨𝔊.K, 𝔊.deep, 𝔊.test_neutral⟩

end SteinbergForms
