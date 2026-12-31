import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import Mathlib.CategoryTheory.Localization.Linear

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits ObjectProperty
universe v u
variable (C : Type u) [Category.{v} C] [Abelian C] [SemiLength C]

def isNull : ObjectProperty C := fun X => len X = 0

instance : (isNull C).IsSerreClass where
  exists_zero := ⟨_, isZero_zero C, len_zero⟩
  prop_of_mono f _ h := ((len_le_of_mono f).trans h.le).antisymm (len_nonneg _)
  prop_of_epi f _ h := ((len_le_of_epi f).trans h.le).antisymm (len_nonneg _)
  prop_X₂_of_shortExact {S} h (a : len _ = 0) (b : len _ = 0) := (len_add S h).trans (by rw [a, b, add_zero])

def NullSerreQuotient : Type u := (isNull C).isoModSerre.Localization

namespace NullSerreQuotient
instance instCategory : Category.{max u v} (NullSerreQuotient C) := inferInstanceAs (Category (isNull C).isoModSerre.Localization)

def Q : C ⥤ NullSerreQuotient C := (isNull C).isoModSerre.Q

instance : (Q C).IsLocalization (isNull C).isoModSerre := Functor.q_isLocalization _

instance : Abelian (NullSerreQuotient C) :=
  letI := Localization.preadditive (Q C) (isNull C).isoModSerre
  haveI := Localization.functor_additive (Q C) (isNull C).isoModSerre
  SerreClassLocalization.abelian (Q C) (isNull C)

instance : (Q C).Additive := Localization.functor_additive (Q C) (isNull C).isoModSerre
instance : PreservesFiniteLimits (Q C) := SerreClassLocalization.preservesFiniteLimits _ (isNull C)
instance : PreservesFiniteColimits (Q C) := SerreClassLocalization.preservesFiniteColimits _ (isNull C)
instance : (Q C).EssSurj := Localization.essSurj _ (isNull C).isoModSerre
instance instLinear (R : Type*) [Ring R] [Linear R C] : Linear R (NullSerreQuotient C) := Localization.linear R (Q C) (isNull C).isoModSerre
instance (R : Type*) [Ring R] [Linear R C] : (Q C).Linear R := Localization.functor_linear R (Q C) (isNull C).isoModSerre

variable {C} {X Y : C}

def out (X : NullSerreQuotient C) : C := (Localization.Construction.objEquiv _).symm X

@[simp] theorem out_obj (X : C) : out ((Q C).obj X) = X := rfl
@[simp] theorem obj_out (X : NullSerreQuotient C) : (Q C).obj (out X) = X := rfl
theorem obj_surjective : Function.Surjective (Q C).obj := fun X => ⟨out X, rfl⟩

theorem isIso_map_iff (f : X ⟶ Y) : IsIso ((Q C).map f) ↔ rank f = len X ∧ rank f = len Y := by
  rw [SerreClassLocalization.isIso_map_iff _ (isNull C)]
  change len _ = 0 ∧ len _ = 0 ↔ _
  rw [len_kernel, len_cokernel, sub_eq_zero, sub_eq_zero, eq_comm, eq_comm (b := len Y)]

theorem len_out_congr {X Y : NullSerreQuotient C} (e : X ≅ Y) : len (out X) = len (out Y) := by
  obtain ⟨X, rfl⟩ := obj_surjective X
  obtain ⟨Y, rfl⟩ := obj_surjective Y
  obtain ⟨φ, h⟩ := Localization.exists_leftFraction (Q C) (isNull C).isoModSerre e.hom
  have s := Localization.inverts (Q C) _ _ φ.hs
  have f : IsIso ((Q C).map φ.f) := by rw [← φ.map_comp_map_s (Q C) (Localization.inverts _ _), ← h]; infer_instance
  rw [isIso_map_iff] at s f
  simp only [out_obj]; linarith [s.1, s.2, f.1, f.2]

instance : Length (NullSerreQuotient C) where
  len X := len (out X)
  len_nonneg _ := len_nonneg _
  len_add S h := by
    obtain ⟨X, Y, f, _, ⟨e⟩⟩ := (SerreClassLocalization.mono_iff (Q C) (isNull C) S.f).1 h.mono_f
    have a : len X = len (out S.X₁) := len_out_congr (Arrow.leftFunc.mapIso e)
    have b : len Y = len (out S.X₂) := len_out_congr (Arrow.rightFunc.mapIso e)
    have c : len (cokernel f) = len (out S.X₃) := len_out_congr (PreservesCokernel.iso (Q C) f ≪≫
      cokernel.mapIso _ S.f (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) e.hom.w.symm ≪≫
      (cokernelIsCokernel _).coconePointUniqueUpToIso h.gIsCokernel)
    linarith [isAdditive_len.of_mono f]
  isZero_of_len {X} h := (SerreClassLocalization.isZero_obj_iff (Q C) (isNull C) (out X)).2 h

@[simp] theorem len_obj (X : C) : len ((Q C).obj X) = len X := rfl
instance : Scales (Q C) 1 := ⟨by simp⟩
@[simp] theorem rank_map (f : X ⟶ Y) : rank ((Q C).map f) = rank f := by rw [RamanujanBound.rank_map, one_mul]

theorem isZero_obj_iff : IsZero ((Q C).obj X) ↔ len X = 0 := by rw [← len_eq_zero_iff, len_obj]
theorem map_eq_zero_iff {f : X ⟶ Y} : (Q C).map f = 0 ↔ rank f = 0 := by rw [← rank_eq_zero_iff, rank_map]
theorem map_eq_iff {f g : X ⟶ Y} : (Q C).map f = (Q C).map g ↔ rank (f - g) = 0 := by rw [← map_eq_zero_iff, Functor.map_sub, sub_eq_zero]

theorem exists_leftFraction (φ : (Q C).obj X ⟶ (Q C).obj Y) :
    ∃ (Z : C) (f : X ⟶ Z) (s : Y ⟶ Z), IsIso ((Q C).map s) ∧ φ ≫ (Q C).map s = (Q C).map f := by
  obtain ⟨ψ, rfl⟩ := Localization.exists_leftFraction (Q C) (isNull C).isoModSerre φ
  exact ⟨_, ψ.f, ψ.s, Localization.inverts (Q C) _ _ ψ.hs, ψ.map_comp_map_s ..⟩

theorem exists_rightFraction (φ : (Q C).obj X ⟶ (Q C).obj Y) :
    ∃ (Z : C) (f : Z ⟶ Y) (s : Z ⟶ X), IsIso ((Q C).map s) ∧ (Q C).map s ≫ φ = (Q C).map f := by
  obtain ⟨ψ, rfl⟩ := Localization.exists_rightFraction (Q C) (isNull C).isoModSerre φ
  exact ⟨_, ψ.f, ψ.s, Localization.inverts (Q C) _ _ ψ.hs, ψ.map_s_comp_map ..⟩

theorem exists_subobject {A : NullSerreQuotient C} (m : A ⟶ (Q C).obj Y) [Mono m] :
    ∃ (Z : C) (i : Z ⟶ Y) (_ : Mono i) (e : A ≅ (Q C).obj Z), e.hom ≫ (Q C).map i = m := by
  obtain ⟨X, rfl⟩ := obj_surjective A
  obtain ⟨Z, f, s, _, h⟩ := exists_rightFraction m
  have w : (inv ((Q C).map s) ≫ (Q C).map (factorThruImage f)) ≫ (Q C).map (image.ι f) = m := by
    rw [Category.assoc, ← Functor.map_comp, image.fac, ← h, IsIso.inv_hom_id_assoc]
  have := mono_of_mono_fac w
  have := isIso_of_mono_of_epi (inv ((Q C).map s) ≫ (Q C).map (factorThruImage f))
  exact ⟨_, image.ι f, inferInstance, asIso (inv ((Q C).map s) ≫ (Q C).map (factorThruImage f)), w⟩

section
variable {D : Type*} [Category D] [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (hF : ∀ X, len X = 0 → IsZero (F.obj X))

def lift : NullSerreQuotient C ⥤ D := Localization.Construction.lift F (((isNull C).isoModSerre_isInvertedBy_iff F).2 hF)

omit [F.Additive] in
theorem fac : Q C ⋙ lift F hF = F := Localization.Construction.fac ..
omit [F.Additive] in
@[simp] theorem lift_obj (X : C) : (lift F hF).obj ((Q C).obj X) = F.obj X := rfl
omit [F.Additive] in
@[simp] theorem lift_map (f : X ⟶ Y) : (lift F hF).map ((Q C).map f) = F.map f := eq_of_heq (Functor.hcongr_hom (fac F hF) f)

instance : (lift F hF).Additive := (Localization.functor_additive_iff (Q C) (isNull C).isoModSerre _).2 (by rwa [fac])
instance : PreservesFiniteLimits (lift F hF) := (SerreClassLocalization.preservesFiniteLimits_comp_iff (Q C) (isNull C) _).1 (by rwa [fac])
instance : PreservesFiniteColimits (lift F hF) :=
  (SerreClassLocalization.preservesFiniteColimits_comp_iff (Q C) (isNull C) _).1 (by rwa [fac])

instance (R : Type*) [Ring R] [Linear R C] [Linear R D] [F.Linear R] : (lift F hF).Linear R :=
  have : Localization.Lifting (Q C) (isNull C).isoModSerre F (lift F hF) := ⟨eqToIso (fac F hF)⟩
  (Localization.functor_linear_iff (Q C) (isNull C).isoModSerre R F _).1 ‹_›

instance [SemiLength D] {c : ℝ} [Scales F c] : Scales (lift F hF) c := ⟨fun X => RamanujanBound.len_obj F (out X)⟩
end

def natTrans {D : Type*} [Category D] {F G : NullSerreQuotient C ⥤ D} (τ : Q C ⋙ F ⟶ Q C ⋙ G) : F ⟶ G :=
  Localization.Construction.natTransExtension (W := (isNull C).isoModSerre) τ

@[simp] theorem natTrans_app {D : Type*} [Category D] {F G : NullSerreQuotient C ⥤ D} (τ : Q C ⋙ F ⟶ Q C ⋙ G) (X : C) :
    (natTrans τ).app ((Q C).obj X) = τ.app X := Localization.Construction.NatTransExtension.app_eq (W := (isNull C).isoModSerre) τ X

def natIso {D : Type*} [Category D] {F G : NullSerreQuotient C ⥤ D} (e : Q C ⋙ F ≅ Q C ⋙ G) : F ≅ G where
  hom := natTrans e.hom
  inv := natTrans e.inv
  hom_inv_id := by ext X; obtain ⟨X, rfl⟩ := obj_surjective X; simpa using e.hom_inv_id_app X
  inv_hom_id := by ext X; obtain ⟨X, rfl⟩ := obj_surjective X; simpa using e.inv_hom_id_app X

variable {K : Type*} [Ring K] [Linear K C] {D : Type*} [Category D] [Abelian D] [Linear K D] {c : ℝ}

abbrev functor (K : Type*) [Ring K] (C : Type u) [Category.{v} C] [Abelian C] [SemiLength C] [Linear K C] : LenFunctor K C (NullSerreQuotient C) 1 where toFunctor := Q C

abbrev _root_.RamanujanBound.LenFunctor.descend [Length D] (F : LenFunctor K C D c) : LenFunctor K (NullSerreQuotient C) D c where
  toFunctor := lift F.toFunctor fun X h => isZero_of_len (by rw [RamanujanBound.len_obj F.toFunctor, h, mul_zero])

abbrev _root_.RamanujanBound.LenFunctor.neglect [SemiLength D] (F : LenFunctor K C D c) : LenFunctor K (NullSerreQuotient C) (NullSerreQuotient D) c :=
  (F.trans (functor K D)).descend

end NullSerreQuotient
end RamanujanBound
