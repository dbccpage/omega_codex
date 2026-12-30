import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.CategoryTheory.Pi.Basic

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits
universe v u w

@[instance_reducible] def abelianOfFunctors {A : Type*} [Category A] [Preadditive A] [HasFiniteProducts A] [HasKernels A] [HasCokernels A]
    {ι : Type*} {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)] (F : ∀ i, A ⥤ C i) [∀ i, (F i).PreservesZeroMorphisms]
    [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteColimits (F i)]
    (h : ∀ {X Y : A} (f : X ⟶ Y), (∀ i, IsIso ((F i).map f)) → IsIso f) : Abelian A :=
  haveI {X Y : A} (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := h _ fun i =>
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (Abelian.PreservesCoimageImageComparison.iso (F i) f)).2
      (inferInstanceAs (IsIso _))
  .ofCoimageImageComparisonIsIso

namespace PiCat
variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)] {J A : Type*} [Category J] [Category A] {F : J ⥤ ∀ i, C i}

def isLimit {c : Cone F} (h : ∀ i, IsLimit ((Pi.eval C i).mapCone c)) : IsLimit c where
  lift s i := (h i).lift ((Pi.eval C i).mapCone s)
  fac s j := funext fun i => (h i).fac ((Pi.eval C i).mapCone s) j
  uniq s m w := funext fun i => (h i).uniq ((Pi.eval C i).mapCone s) (m i) fun j => congrFun (w j) i

def isColimit {c : Cocone F} (h : ∀ i, IsColimit ((Pi.eval C i).mapCocone c)) : IsColimit c where
  desc s i := (h i).desc ((Pi.eval C i).mapCocone s)
  fac s j := funext fun i => (h i).fac ((Pi.eval C i).mapCocone s) j
  uniq s m w := funext fun i => (h i).uniq ((Pi.eval C i).mapCocone s) (m i) fun j => congrFun (w j) i

def cone (c : ∀ i, Cone (F ⋙ Pi.eval C i)) : Cone F :=
  ⟨fun i => (c i).pt, fun j i => (c i).π.app j, fun _ _ f => funext fun i => (c i).π.naturality f⟩

def cocone (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) : Cocone F :=
  ⟨fun i => (c i).pt, fun j i => (c i).ι.app j, fun _ _ f => funext fun i => (c i).ι.naturality f⟩

section
variable [∀ i, HasLimitsOfShape J (C i)]
variable (F) in
def limitCone : LimitCone F := ⟨cone fun _ => limit.cone _, isLimit fun _ => limit.isLimit _⟩
instance instHasLimitsOfShapeForall : HasLimitsOfShape J (∀ i, C i) := ⟨fun F => .mk (limitCone F)⟩
instance preservesLimits (i : ι) : PreservesLimitsOfShape J (Pi.eval C i) :=
  ⟨preservesLimit_of_preserves_limit_cone (limitCone _).isLimit (limit.isLimit _)⟩
end

section
variable [∀ i, HasColimitsOfShape J (C i)]
variable (F) in
def colimitCocone : ColimitCocone F := ⟨cocone fun _ => colimit.cocone _, isColimit fun _ => colimit.isColimit _⟩
instance instHasColimitsOfShapeForall : HasColimitsOfShape J (∀ i, C i) := ⟨fun F => .mk (colimitCocone F)⟩
instance preservesColimits (i : ι) : PreservesColimitsOfShape J (Pi.eval C i) :=
  ⟨preservesColimit_of_preserves_colimit_cocone (colimitCocone _).isColimit (colimit.isColimit _)⟩
end

variable [∀ i, Abelian (C i)]
instance instHasFiniteLimitsForall : HasFiniteLimits (∀ i, C i) := ⟨fun _ => inferInstance⟩
instance instHasFiniteColimitsForall : HasFiniteColimits (∀ i, C i) := ⟨fun _ => inferInstance⟩
instance instPreservesFiniteLimitsForallEval (i : ι) : PreservesFiniteLimits (Pi.eval C i) := ⟨fun _ _ _ => preservesLimits i⟩
instance instPreservesFiniteColimitsForallEval (i : ι) : PreservesFiniteColimits (Pi.eval C i) := ⟨fun _ _ _ => preservesColimits i⟩

instance preadditive : Preadditive (∀ i, C i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add ..

instance instAdditiveForallEval (i : ι) : (Pi.eval C i).Additive := ⟨rfl⟩

instance instAbelianForall : Abelian (∀ i, C i) where
  toPreadditive := preadditive
  __ := abelianOfFunctors (Pi.eval C) fun f h => (isIso_pi_iff f).2 h

variable {R : Type*} [Semiring R] [∀ i, Linear R (C i)] {X Y : ∀ i, C i} (f g : X ⟶ Y) (i : ι)

instance instLinearForall : Linear R (∀ i, C i) where
  homModule X Y := inferInstanceAs (Module R (∀ i, X i ⟶ Y i))
  smul_comp _ _ _ _ _ _ := funext fun _ => Linear.smul_comp ..
  comp_smul _ _ _ _ _ _ := funext fun _ => Linear.comp_smul ..

instance instLinearForallEval : (Pi.eval C i).Linear R := ⟨fun _ _ => rfl⟩

@[simp] theorem zero_apply : (0 : X ⟶ Y) i = 0 := rfl
@[simp] theorem add_apply : (f + g) i = f i + g i := rfl
@[simp] theorem neg_apply : (-f) i = -f i := rfl
@[simp] theorem sub_apply : (f - g) i = f i - g i := rfl
@[simp] theorem smul_apply (r : R) : (r • f) i = r • f i := rfl

variable (G : ∀ i, A ⥤ C i)

instance instPreservesFiniteLimitsForallPi' [∀ i, PreservesFiniteLimits (G i)] : PreservesFiniteLimits (Functor.pi' G) :=
  ⟨fun _ _ _ => ⟨⟨fun h => ⟨isLimit fun i => isLimitOfPreserves (G i) h⟩⟩⟩⟩

instance instPreservesFiniteColimitsForallPi' [∀ i, PreservesFiniteColimits (G i)] : PreservesFiniteColimits (Functor.pi' G) :=
  ⟨fun _ _ _ => ⟨⟨fun h => ⟨isColimit fun i => isColimitOfPreserves (G i) h⟩⟩⟩⟩

instance instAdditiveForallPi' [Preadditive A] [∀ i, (G i).Additive] : (Functor.pi' G).Additive := ⟨funext fun i => (G i).map_add⟩
instance instLinearForallPi' [Preadditive A] [Linear R A] [∀ i, (G i).Linear R] : (Functor.pi' G).Linear R := ⟨fun _ _ => funext fun i => (G i).map_smul ..⟩

instance [Fintype ι] [∀ i, SemiLength (C i)] : SemiLength (∀ i, C i) where
  len X := ∑ i, len (X i)
  len_nonneg _ := Finset.sum_nonneg fun _ _ => len_nonneg _
  len_add _ h := (Finset.sum_congr rfl fun i _ => len_add _ (h.map_of_exact (Pi.eval C i))).trans Finset.sum_add_distrib

theorem len_eq [Fintype ι] [∀ i, SemiLength (C i)] (X : ∀ i, C i) : len X = ∑ i, len (X i) := rfl

theorem rank_eq [Fintype ι] [∀ i, SemiLength (C i)] : rank f = ∑ i, rank (f i) :=
  Finset.sum_congr rfl fun i _ => (rank_map_eq_len (Pi.eval C i) f).symm

instance [Fintype ι] [∀ i, Length (C i)] : Length (∀ i, C i) where
  isZero_of_len h := (IsZero.iff_id_eq_zero _).2 (funext fun i =>
    (isZero_of_len ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => len_nonneg _).1 h i (Finset.mem_univ i))).eq_of_src ..)

end PiCat

namespace Serre
variable {A C : Type*} [Category A] [Category C] [Abelian C] (P : ObjectProperty C) [P.IsSerreClass]

instance instIsClosedUnderBinaryProducts : P.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    exact P.prop_of_iso (biprod.isoProd _ _ ≪≫ (p.isLimit.conePointsIsoOfNatIso (limit.isLimit _) (diagramIsoPair _)).symm)
      (P.prop_biprod (p.prop_diag_obj _) (p.prop_diag_obj _))

instance instIsClosedUnderFiniteProducts_gaussianModel : P.IsClosedUnderFiniteProducts := .mk'

variable (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]

instance instPreservesFiniteLimitsFullSubcategoryι_gaussianModel : PreservesFiniteLimits P.ι := have := P.preservesKernels_ι; P.ι.preservesFiniteLimits_of_preservesKernels
instance instPreservesFiniteColimitsFullSubcategoryι_gaussianModel : PreservesFiniteColimits P.ι := have := P.preservesCokernels_ι; P.ι.preservesFiniteColimits_of_preservesCokernels

instance instPreservesFiniteLimitsFullSubcategoryLift (F : A ⥤ C) (h : ∀ X, P (F.obj X)) [l : PreservesFiniteLimits F] : PreservesFiniteLimits (P.lift F h) :=
  have : PreservesFiniteLimits (P.lift F h ⋙ P.ι) := l
  preservesFiniteLimits_of_reflects_of_preserves _ P.ι

instance instPreservesFiniteColimitsFullSubcategoryLift (F : A ⥤ C) (h : ∀ X, P (F.obj X)) [l : PreservesFiniteColimits F] : PreservesFiniteColimits (P.lift F h) :=
  have : PreservesFiniteColimits (P.lift F h ⋙ P.ι) := l
  preservesFiniteColimits_of_reflects_of_preserves _ P.ι

end Serre

namespace LenCat
variable {K : Type} [Field K] (C : LenCat K) (w : ℝ) (hw : 0 < w)

def rescale : LenCat K :=
  @of K _ C _ _ _ {
    len X := w * len X
    len_nonneg X := mul_nonneg hw.le (len_nonneg X)
    len_add := isAdditive_len.const_mul w
    isZero_of_len h := isZero_of_len ((mul_eq_zero.1 h).resolve_left hw.ne') }

def toRescale : LenFunctor K C (C.rescale w hw) w :=
  ⟨𝟭 C, ⟨rfl⟩, ⟨fun _ _ => rfl⟩, (LenFunctor.id K C).leftExact, (LenFunctor.id K C).rightExact, ⟨fun _ => rfl⟩⟩

def fromRescale : LenFunctor K (C.rescale w hw) C w⁻¹ :=
  ⟨𝟭 C, ⟨rfl⟩, ⟨fun _ _ => rfl⟩, (LenFunctor.id K C).leftExact, (LenFunctor.id K C).rightExact,
    ⟨fun _ => (inv_mul_cancel_left₀ hw.ne' _).symm⟩⟩

theorem toRescale_comp : (C.toRescale w hw).toFunctor ⋙ (C.fromRescale w hw).toFunctor = 𝟭 C := rfl
theorem fromRescale_comp : (C.fromRescale w hw).toFunctor ⋙ (C.toRescale w hw).toFunctor = 𝟭 _ := rfl

end LenCat
end RamanujanBound
