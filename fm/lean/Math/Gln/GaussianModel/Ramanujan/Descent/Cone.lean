import Gln.GaussianModel.Ramanujan.Stability.Triangle

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Pretriangulated Triangulated

variable {D D' : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] {X Y Z X' Y' Z' : D}

def cone (f : X ⟶ Y) : D := (IsTri.cone f).choose

def toCone (f : X ⟶ Y) : Y ⟶ cone f := (IsTri.cone f).choose_spec.choose

theorem tri_cone (f : X ⟶ Y) : IsTri f (toCone f) := (IsTri.cone f).choose_spec.choose_spec

theorem ext_cone (f : X ⟶ Y) : IsExt X Y (cone f) := (tri_cone f).isExt

def _root_.RamanujanBound.IsTri.coneIso {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) : cone f ≅ Z := ((tri_cone f).cone_unique t).choose

def _root_.RamanujanBound.IsTri.coneIso' {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) : cone g ≅ X⟦(1 : ℤ)⟧ := t.rot.choose_spec.coneIso

def coneCongr {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ≅ X') (b : Y ≅ Y') (h : f ≫ b.hom = a.hom ≫ f') : cone f' ≅ cone f :=
  ((tri_cone f).of_iso (g' := b.inv ≫ toCone f) a b (.refl _) h).coneIso

def coneNeg (f : X ⟶ Y) : cone (-f) ≅ cone f := (tri_cone f).neg_left.coneIso

def coneMap (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] (f : X ⟶ Y) : cone (F.map f) ≅ F.obj (cone f) :=
  ((tri_cone f).map F).coneIso

variable [IsTriangulated D]

theorem ext_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) : IsExt (cone f) (cone h) (cone g) :=
  ⟨_, _, _, (someOctahedron e (tri_cone f).choose_spec (tri_cone g).choose_spec (tri_cone h).choose_spec).mem⟩

theorem nine {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (t : IsTri f g) (t' : IsTri f' g') {a : X ⟶ X'} {b : Y ⟶ Y'}
    (e : f ≫ b = a ≫ f') : ∃ c : Z ⟶ Z', g ≫ c = b ≫ g' ∧ IsExt (cone a) (cone b) (cone c) := by
  have o := someOctahedron e t.choose_spec (tri_cone b).choose_spec (tri_cone _).choose_spec
  have o' := someOctahedron rfl (tri_cone a).choose_spec t'.choose_spec (tri_cone _).choose_spec
  refine ⟨o.m₁ ≫ o'.m₃, by rw [o.comm₁_assoc, o'.comm₃], ?_⟩
  exact ((ext_comp rfl).of_iso (IsTri.coneIso ⟨_, o.mem⟩) (.refl _) (IsTri.coneIso' ⟨_, o'.mem⟩)).of_rot

theorem cross {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y} {g' : Y ⟶ Z'} (t : IsTri f g) (t' : IsTri f' g') :
    Nonempty (cone (f' ≫ g) ≅ cone (f ≫ g')) := by
  obtain ⟨h', t'⟩ := t'
  have t'' : Triangle.mk g' h' (-f'⟦(1 : ℤ)⟧') ∈ distTriang D := rot_of_distTriang _ t'
  have o := someOctahedron rfl t.choose_spec t'' (tri_cone _).choose_spec
  have r : IsTri o.m₃ ((-f'⟦(1 : ℤ)⟧') ≫ g⟦(1 : ℤ)⟧') := ⟨_, rot_of_distTriang _ o.mem⟩
  rw [Preadditive.neg_comp, ← Functor.map_comp] at r
  exact ⟨(shiftFunctor D (1 : ℤ)).preimageIso (((tri_cone _).shift 1).coneIso.symm ≪≫ (coneNeg _).symm ≪≫ r.coneIso')⟩

end RamanujanBound.Descent
