import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.HomCongr
import Mathlib.Algebra.Homology.HomotopyCategory

universe v

namespace RamanujanBound.Free
open CategoryTheory Localization

variable {C D C' D' : Type*} [Category C] [Category D] [Category.{v} C'] [Category.{v} D'] {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
  {L : C ⥤ C'} {L' : D ⥤ D'} (W : MorphismProperty C) (W' : MorphismProperty D) [L.IsLocalization W] [L'.IsLocalization W']
  [W.HasRightCalculusOfFractions] [W'.HasLeftCalculusOfFractions] {U' : D' ⥤ C'}

include adj W W' in
theorem exists_derived (e : L' ⋙ U' ≅ U ⋙ L) (P : C → Prop) (res : ∀ X, ∃ (Y : C) (s : Y ⟶ X), P Y ∧ IsIso (L.map s))
    (inv : ∀ {X Y} (s : X ⟶ Y), P X → P Y → IsIso (L.map s) → IsIso (L'.map (F.map s))) :
    U'.IsRightAdjoint ∧ ∀ F', (F' ⊣ U') → ∀ X, P X → Nonempty (F'.obj (L.obj X) ≅ L'.obj (F.obj X)) := by
  have := essSurj L W
  have := essSurj L' W'
  obtain ⟨i, nat⟩ : ∃ i : ∀ E, L.obj (U.obj E) ≅ U'.obj (L'.obj E), ∀ {E E'} (f : E ⟶ E'), (i E).hom ≫ U'.map (L'.map f) = L.map (U.map f) ≫ (i E').hom :=
    ⟨e.symm.app, fun f => (e.inv.naturality f).symm⟩
  obtain ⟨η, key⟩ : ∃ η : ∀ X, L.obj X ⟶ U'.obj (L'.obj (F.obj X)), ∀ {X E} (f : F.obj X ⟶ E),
      η X ≫ U'.map (L'.map f) = L.map (adj.homEquiv _ _ f) ≫ (i E).hom :=
    ⟨fun X => L.map (adj.homEquiv _ _ (𝟙 _)) ≫ (i _).hom, fun f => by
      rw [Category.assoc, nat, ← L.map_comp_assoc, ← adj.homEquiv_naturality_right, Category.id_comp]⟩
  have comm {X Y} (s : X ⟶ Y) : L.map s ≫ η Y = η X ≫ U'.map (L'.map (F.map s)) := by
    rw [key, ← Category.comp_id (F.map s), adj.homEquiv_naturality_left, L.map_comp_assoc, ← key]; simp
  have bij X (h : P X) (E : D) : Function.Bijective fun f : _ ⟶ L'.obj E => η X ≫ U'.map f := by
    refine ⟨fun f g q => ?_, fun f => ?_⟩
    · obtain ⟨φ, rfl, rfl⟩ := exists_leftFraction₂ L' W' f g
      have := q =≫ U'.map (L'.map φ.s)
      simp only [Category.assoc, ← U'.map_comp] at this
      rw [φ.fst.map_comp_map_s, φ.snd.map_comp_map_s, key, key, cancel_mono, W.map_eq_iff_precomp L] at this
      obtain ⟨Y, s, hs, w⟩ := this
      obtain ⟨Z, t, hZ, _⟩ := res Y
      have := inverts L W s hs
      have := inv (t ≫ s) hZ h (by rw [L.map_comp]; infer_instance)
      have k : L'.map φ.f = L'.map φ.f' := by
        rw [← cancel_epi (L'.map (F.map (t ≫ s))), ← L'.map_comp, ← L'.map_comp]
        exact congrArg _ ((adj.homEquiv _ _).injective (by simp only [adj.homEquiv_naturality_left, Category.assoc]; exact t ≫= w))
      exact k =≫ _
    · obtain ⟨φ, q⟩ := exists_rightFraction L W (f ≫ (i E).inv)
      obtain ⟨Z, t, hZ, _⟩ := res φ.X'
      have := inverts L W _ φ.hs
      have : IsIso (L.map (t ≫ φ.s)) := by rw [L.map_comp]; infer_instance
      have := inv _ hZ h this
      refine ⟨CategoryTheory.inv (L'.map (F.map (t ≫ φ.s))) ≫ L'.map ((adj.homEquiv _ _).symm (t ≫ φ.f)), ?_⟩
      rw [← cancel_epi (L.map (t ≫ φ.s)), reassoc_of% comm, ← U'.map_comp, IsIso.hom_inv_id_assoc, key, Equiv.apply_symm_apply, L.map_comp,
        ← φ.map_s_comp_map L (inverts L W), ← q]
      simp
  have rep X (h : P X) : (U' ⋙ coyoneda.obj (.op (L.obj X))).CorepresentableBy (L'.obj (F.obj X)) :=
    { homEquiv {E} := .ofBijective (fun f => η X ≫ U'.map f) <| by
        convert ((Iso.refl _).homCongr (U'.mapIso (L'.objObjPreimageIso E))).bijective.comp
          ((bij X h _).comp ((Iso.refl _).homCongr (L'.objObjPreimageIso E).symm).bijective) using 0
        refine iff_of_eq (congrArg Function.Bijective (funext fun f => ?_))
        simp
      homEquiv_comp g f := show η X ≫ U'.map (f ≫ g) = (η X ≫ U'.map f) ≫ U'.map g by simp }
  refine ⟨U'.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (top_unique fun X _ => ?_), fun F' a X h => ⟨(a.corepresentableBy _).uniqueUpToIso (rep X h)⟩⟩
  obtain ⟨Y, s, h, _⟩ := res (L.objPreimage X)
  exact ((rep Y h).ofIso (U'.isoWhiskerLeft (coyoneda.mapIso (asIso (L.map s) ≪≫ L.objObjPreimageIso X).symm.op))).isCorepresentable

noncomputable def homotopyAdj [Preadditive C] [Preadditive D] [F.Additive] [U.Additive] {ι : Type*} (c : ComplexShape ι) :
    F.mapHomotopyCategory c ⊣ U.mapHomotopyCategory c where
  unit := ⟨fun K => (adj.unit.mapHomotopyCategory c).app K, by
    rintro ⟨K⟩ ⟨L⟩ ⟨f⟩; exact (adj.unit.mapHomotopyCategory c).naturality ((HomotopyCategory.quotient _ c).map f)⟩
  counit := ⟨fun K => (adj.counit.mapHomotopyCategory c).app K, by
    rintro ⟨K⟩ ⟨L⟩ ⟨f⟩; exact (adj.counit.mapHomotopyCategory c).naturality ((HomotopyCategory.quotient _ c).map f)⟩
  left_triangle_components K := ((HomotopyCategory.quotient _ c).map_comp ..).symm.trans <|
    (HomotopyCategory.quotient _ c).congr_map (g := 𝟙 _) (HomologicalComplex.hom_ext _ _ fun i => adj.left_triangle_components (K.as.X i))
  right_triangle_components K := ((HomotopyCategory.quotient _ c).map_comp ..).symm.trans <|
    (HomotopyCategory.quotient _ c).congr_map (g := 𝟙 _) (HomologicalComplex.hom_ext _ _ fun i => adj.right_triangle_components (K.as.X i))

end RamanujanBound.Free
