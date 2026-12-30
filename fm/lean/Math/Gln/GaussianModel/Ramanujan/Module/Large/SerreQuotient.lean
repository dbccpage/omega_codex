import Gln.GaussianModel.Ramanujan.Stability.Triangle
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Pretriangulated HomologicalComplex ObjectProperty

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (P : ObjectProperty D) {A B C X Y : D} {f : A ⟶ B} {g : B ⟶ C}

theorem IsTri.trW_iff [P.IsClosedUnderIsomorphisms] (t : IsTri f g) : P.trW f ↔ P C := P.trW_iff_of_distinguished _ t.choose_spec

theorem IsExt.prop₂ [P.IsClosedUnderIsomorphisms] [P.IsTriangulated] : IsExt A B C → P A → P C → P B :=
  fun ⟨_, _, _, t⟩ => P.ext_of_isTriangulatedClosed₂ _ t

theorem IsTri.trW_cross [CategoryTheory.IsTriangulated D] [P.IsTriangulated] {u : X ⟶ B} {v : B ⟶ Y} (t : IsTri f g) (t' : IsTri u v)
    (h : P.trW (u ≫ g)) : P.trW (f ≫ v) := by
  obtain ⟨Z, _, _, t'', z⟩ := h
  have : P.trW ((-f⟦(1 : ℤ)⟧') ≫ v⟦(1 : ℤ)⟧') :=
    trW.mk' P (rot_of_distTriang _ (Triangulated.someOctahedron rfl t'.choose_spec (rot_of_distTriang _ t.choose_spec) t'').mem) z
  rw [← MorphismProperty.IsCompatibleWithShift.iff P.trW _ (1 : ℤ), ← P.smul_mem_trW_iff _ (-1)]
  simpa
end

namespace Serre
variable {A A' : Type*} [Category A] [Abelian A] [Category A'] [Abelian A'] (P : ObjectProperty A) [P.IsSerreClass] {P' : ObjectProperty A'}
  [P'.IsSerreClass] {K L M : CochainComplex A ℤ}

def Quot := P.isoModSerre.Localization

instance : Category (Quot P) := inferInstanceAs (Category P.isoModSerre.Localization)

def q : A ⥤ Quot P := P.isoModSerre.Q

instance : (q P).IsLocalization P.isoModSerre := inferInstanceAs (P.isoModSerre.Q.IsLocalization _)

instance : Abelian (Quot P) :=
  letI := Localization.preadditive (q P) P.isoModSerre
  haveI := Localization.functor_additive (q P) P.isoModSerre
  SerreClassLocalization.abelian (q P) P

instance : (q P).Additive := Localization.functor_additive (q P) P.isoModSerre
instance : PreservesFiniteLimits (q P) := SerreClassLocalization.preservesFiniteLimits _ P
instance : PreservesFiniteColimits (q P) := SerreClassLocalization.preservesFiniteColimits _ P

theorem isZero_q {X : A} : IsZero ((q P).obj X) ↔ P X := SerreClassLocalization.isZero_obj_iff ..

theorem isIso_q {X Y : A} (f : X ⟶ Y) : IsIso ((q P).map f) ↔ P.isoModSerre f := SerreClassLocalization.isIso_map_iff ..

def homologyIso (T : A ⥤ A') [T.Additive] [T.PreservesHomology] (j : ℤ) :
    T.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor _ _ j ≅ homologyFunctor _ _ j ⋙ T :=
  Functor.isoWhiskerLeft (shortComplexFunctor A (.up ℤ) j) (ShortComplex.homologyFunctorIso T)

def Within (K : CochainComplex A ℤ) : Prop := ∀ j, P (K.homology j)

def IsoMod (f : K ⟶ L) : Prop := ∀ j, P.isoModSerre (homologyMap f j)

variable {P}

theorem within_of_terms (h : ∀ n, P (K.X n)) : Within P K := fun j => P.prop_of_epi (K.homologyπ j) (P.prop_of_mono (K.iCycles j) (h j))

theorem isoMod_of_terms {f : K ⟶ L} (h : ∀ n, P.isoModSerre (f.f n)) : IsoMod P f := fun j =>
  have i n : IsIso ((((q P).mapHomologicalComplex _).map f).f n) := (isIso_q P _).2 (h n)
  have := Hom.isIso_of_components (((q P).mapHomologicalComplex _).map f)
  (isIso_q P _).1 ((NatIso.isIso_map_iff (homologyIso (q P) j) f).1 (Functor.map_isIso (homologyFunctor ..) _))

theorem Within.map (h : Within P K) (T : A ⥤ A') [T.Additive] [T.PreservesHomology] (k : ∀ X, P X → P' (T.obj X)) :
    Within P' ((T.mapHomologicalComplex _).obj K) := fun j => P'.prop_of_iso ((homologyIso T j).app K).symm (k _ (h j))

theorem IsoMod.of_comp {f : K ⟶ L} {g : L ⟶ M} (h : IsoMod P g) (h' : IsoMod P (f ≫ g)) : IsoMod P f := fun j =>
  P.isoModSerre.of_postcomp _ _ (h j) (homologyMap_comp f g j ▸ h' j)

section
open DerivedCategory (Q)
variable [HasDerivedCategory A]

variable (P) in
def derived : ObjectProperty (DerivedCategory A) := fun X => ∀ j, P ((DerivedCategory.homologyFunctor A j).obj X)

instance : (derived P).IsClosedUnderIsomorphisms := ⟨fun e h j => P.prop_of_iso (Functor.mapIso _ e) (h j)⟩

theorem prop_of_isExt {X Y Z : DerivedCategory A} (t : IsExt X Y Z) {j} : P ((DerivedCategory.homologyFunctor A j).obj X) →
    P ((DerivedCategory.homologyFunctor A j).obj Z) → P ((DerivedCategory.homologyFunctor A j).obj Y) :=
  have ⟨_, _, _, t⟩ := t; P.prop_X₂_of_exact (DerivedCategory.HomologySequence.exact₂ _ t j)

theorem prop_shift {X : DerivedCategory A} {n j : ℤ} :
    P ((DerivedCategory.homologyFunctor A j).obj (X⟦n⟧)) ↔ P ((DerivedCategory.homologyFunctor A (n + j)).obj X) :=
  P.prop_iff_of_iso (((DerivedCategory.homologyFunctor A 0).shiftIso n j _ rfl).app X)

theorem prop_Q {j} : P ((DerivedCategory.homologyFunctor A j).obj (Q.obj K)) ↔ P (K.homology j) :=
  P.prop_iff_of_iso ((DerivedCategory.homologyFunctorFactors A j).app K)

instance : (derived P).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, fun _ => P.prop_of_isZero (Functor.map_isZero _ (isZero_zero _))⟩
  isStableUnderShiftBy _ := ⟨fun _ h _ => prop_shift.2 (h _)⟩
  toIsTriangulatedClosed₂ := .mk' fun _ t h h' j => prop_of_isExt (isTri_of_mem t).isExt (h j) (h' j)

theorem derived_Q : derived P (Q.obj K) ↔ Within P K := forall_congr' fun _ => prop_Q

open DerivedCategory.HomologySequence in
theorem trW_iff {X Y : DerivedCategory A} (f : X ⟶ Y) : (derived P).trW f ↔ ∀ j, P.isoModSerre ((DerivedCategory.homologyFunctor A j).map f) := by
  obtain ⟨Z, g, w, t⟩ := IsTri.cone f
  simp only [IsTri.trW_iff _ ⟨w, t⟩, derived, ← isZero_q P, ← isIso_q, isIso_iff_mono_and_epi]
  have a j k h := ((exact₁ _ t j k h).map (q P)).mono_g_iff
  have b j := ((exact₂ _ t j).map (q P)).epi_f_iff
  have c j := ((exact₃ _ t j _ rfl).map (q P)).isZero_X₂_iff
  exact ⟨fun h j => ⟨(a (j - 1) j (by simp)).2 ((h _).eq_of_src ..), (b j).2 ((h _).eq_of_tgt ..)⟩,
    fun h j => (c j).2 ⟨(b j).1 (h j).2, (a j _ rfl).1 (h _).1⟩⟩

theorem trW_Q (f : K ⟶ L) : (derived P).trW (Q.map f) ↔ IsoMod P f := (trW_iff _).trans <| forall_congr' fun j =>
  P.isoModSerre.arrow_mk_iso_iff (Arrow.isoOfNatIso (DerivedCategory.homologyFunctorFactors A j) (.mk f))

theorem isZero_Q_of_within (h : Within IsZero K) : IsZero (Q.obj K) :=
  have : IsIso (0 : Q.obj K ⟶ Q.obj K) := (DerivedCategory.isIso_iff _ _).2 fun j => (derived_Q.2 h j).isIso (derived_Q.2 h j) _
  .of_mono_zero _ (Q.obj K)

theorem isTri_cone (f : K ⟶ L) : IsTri (Q.map f) (Q.map (CochainComplex.mappingCone.inr f)) :=
  isTri_of_mem (DerivedCategory.mappingCone_triangle_distinguished f)

theorem isTri_cocone (f : K ⟶ L) : IsTri (Q.map (CochainComplex.mappingCocone.fst f)) (Q.map f) :=
  isTri_of_mem (DerivedCategory.mappingCocone_triangle_distinguished f)

theorem isTri_Q {S : ShortComplex (CochainComplex A ℤ)} (h : S.ShortExact) : IsTri (Q.map S.f) (Q.map S.g) :=
  isTri_of_mem (DerivedCategory.triangleOfSES_distinguished h)

theorem isTri_inl (K L : CochainComplex A ℤ) : IsTri (Q.map (biprod.inl : K ⟶ K ⊞ L)) (Q.map biprod.snd) :=
  isTri_Q (ShortComplex.Splitting.ofHasBinaryBiproduct K L).shortExact

theorem isTri_inr (K L : CochainComplex A ℤ) : IsTri (Q.map (biprod.inr : L ⟶ K ⊞ L)) (Q.map biprod.fst) :=
  isTri_Q (S := .mk _ _ biprod.inr_fst) (ShortComplex.Splitting.shortExact ⟨biprod.snd, biprod.inl, by simp, by simp, by simp [add_comm]⟩)
end

theorem isoMod_iff_cone (f : K ⟶ L) : IsoMod P f ↔ Within P (CochainComplex.mappingCone f) := by
  let := HasDerivedCategory.standard A
  rw [← trW_Q, (isTri_cone f).trW_iff (derived P), derived_Q]

theorem IsoMod.map {f : K ⟶ L} (h : IsoMod P f) (T : A ⥤ A') [T.Additive] [T.PreservesHomology] (k : ∀ X, P X → P' (T.obj X)) :
    IsoMod P' ((T.mapHomologicalComplex _).map f) := (isoMod_iff_cone _).2 fun j =>
  P'.prop_of_iso (homologyMapIso (CochainComplex.mappingCone.mapHomologicalComplexIso f T) j) (((isoMod_iff_cone f).1 h).map T k j)

end Serre
end RamanujanBound
