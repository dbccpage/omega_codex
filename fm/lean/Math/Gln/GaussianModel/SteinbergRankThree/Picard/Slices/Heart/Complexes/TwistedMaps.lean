import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Twists

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits Triangles

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {ι 𝒜 : Type} [Fintype ι] [DecidableEq ι] [SmallCategory 𝒜] [Abelian 𝒜] {k : ι} {M N K : Deg ι ⥤ 𝒜} {x : Fin 2 → (M ⟶ N)} {y : Fin 2 → (N ⟶ K)}
  {B : Der ι 𝒜}

abbrev cube : (Deg ι ⥤ 𝒜) ⥤ Der ι 𝒜 := single ⋙ loc

theorem cone_cube {S : ShortComplex (Deg ι ⥤ 𝒜)} (h : S.ShortExact) : cone (cube.map S.f) = cls (cube.obj S.X₃) :=
  (exists_distinguished (h.map_of_exact single)).elim fun _ m => cone_eq m

variable (hx : ∃ e : (tw (Pi.single k 1)).obj M ≅ N, ∀ c, (var k c).app M ≫ e.hom = x c)
include hx

theorem exists_both (h : Reg (Pi.single k 1 + 1) M) : ∃ (Y : ModuleCochainComplex₂ ι 𝒜) (u : loc.obj Y ≅ cube.obj M) (v : loc.obj ((twist (Pi.single k 1)).obj Y) ≅ cube.obj N),
    IsReg Y ∧ ∀ c, loc.map ((times k c).app Y) ≫ v.hom = u.hom ≫ cube.map (x c) := by
  obtain ⟨e, hx⟩ := hx
  obtain ⟨Y, u, g, y, w⟩ := exists_regular (𝟙 (loc.obj (single.obj M)))
  rw [Category.comp_id] at w
  have : IsIso (loc.map g) := w ▸ u.isIso_hom
  have := isIso_twist (a := Pi.single k 1) g (y _) fun n => by
    by_cases z : n = 0
    · exact h.of_iso (HomologicalComplex.singleObjXIsoOfEq _ _ _ _ z).symm
    have z := (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n z).obj
    have {a b} (f : a ⟶ b) : IsIso (((single.obj M).X n).map f) := (z _).isIso (z _) _
    exact fun _ _ _ _ _ _ _ => .of_isPullback_isPushout (.of_horiz_isIso ⟨(z _).eq_of_src ..⟩) (.of_horiz_isIso ⟨(z _).eq_of_src ..⟩)
  let i := (HomologicalComplex.singleMapHomologicalComplex (tw (Pi.single k 1)) (.up ℤ) 0).app M ≪≫ single.mapIso e
  refine ⟨Y, u, asIso (loc.map ((twist (Pi.single k 1)).map g)) ≪≫ loc.mapIso i, y, fun c => ?_⟩
  have : (times k c).app _ ≫ i.hom = single.map (x c) := HomologicalComplex.from_single_hom_ext <| by
    simpa [i, HomologicalComplex.single_map_f_self, ← hx] using ((var k c).naturality_assoc _ _).symm
  simp [reassoc_of% times_natural k c g, w, ← this]

theorem cone_lift (hy : ∃ e : (tw (Pi.single k 1)).obj N ≅ K, ∀ c, (var k c).app N ≫ e.hom = y c) (h : Reg (Pi.single k 1 + Pi.single k 1 + 1) M) :
    cone (biprod.lift (cube.map (x 0)) (cube.map (x 1))) = cls (cube.obj K) := by
  obtain ⟨P, u, v, p, w⟩ := exists_both hx (h.mono (by simp))
  obtain ⟨Q, u', v', q, -⟩ := exists_both hy ((h.tw (add_assoc ..).ge).of_iso hx.choose)
  rw [← cls_eq.2 ⟨v'⟩, ← q.up, cls_eq.2 ⟨u' ≪≫ v.symm⟩, (p.twist _).up, ← (p.cones k).1]
  exact (cone_of_isIso u.hom (biprod.mapIso v v).hom (by apply biprod.hom_ext <;> simpa using w _)).symm

theorem exists_prev (h : Reg (Pi.single k 1 + 2) M) (f : B ⟶ cube.obj N) : ∃ (B' : Der ι 𝒜) (f' : B' ⟶ cube.obj M),
    (∀ c, ∃ g, g ≫ f = f' ≫ cube.map (x c)) ∧ cls B' = (-Pi.single k 1 : ι → ℤ) +ᵥ cls B ∧ cone f' = (-Pi.single k 1 : ι → ℤ) +ᵥ cone f := by
  obtain ⟨Y, u, v, y, w⟩ := exists_both hx (h.mono fun j => by simp)
  obtain ⟨P, e, g, p, z⟩ := exists_regular (f ≫ v.inv)
  rw [← Category.assoc, Iso.eq_comp_inv] at z
  refine ⟨_, loc.map ((fibre k).map g) ≫ inv (loc.map (y.toFibre k)) ≫ u.hom, fun c => ?_, ?_, ?_⟩
  · obtain ⟨s, t, a, b⟩ : ∃ s t, s ≫ g = (fibre k).map g ≫ t ∧ y.toFibre k ≫ t = (times k c).app Y := by
      fin_cases c
      · exact ⟨ofFibre k _ ≫ biprod.fst, ofFibre k _ ≫ biprod.fst, by simp [ofFibre_natural_assoc], (y.toFibre_ofFibre_assoc k _).trans (biprod.lift_fst ..)⟩
      · exact ⟨ofFibre k _ ≫ biprod.snd, ofFibre k _ ≫ biprod.snd, by simp [ofFibre_natural_assoc], (y.toFibre_ofFibre_assoc k _).trans (biprod.lift_snd ..)⟩
    refine ⟨loc.map s ≫ e.hom, ?_⟩
    simp only [Category.assoc, ← z, ← w, ← b]
    simpa using loc.congr_map a =≫ v.hom
  · rw [eq_neg_vadd_iff, single_vadd, up_fibre p, cls_eq.2 ⟨e⟩]
  · rw [eq_neg_vadd_iff, single_vadd, ← cone_of_isIso _ _ z, ← up_cone_fibre (k := k) p (y.twist _)]
    exact congrArg _ (cone_of_isIso (𝟙 _) _ (Category.id_comp _).symm).symm

theorem exists_next (h : Reg (Pi.single k 1 + 1) M) (f : B ⟶ cube.obj M) : ∃ (B' : Der ι 𝒜) (f' : B' ⟶ cube.obj N) (g : Fin 2 → (B ⟶ B')),
    (∀ c, g c ≫ f' = f ≫ cube.map (x c)) ∧ cone (biprod.desc (g 1) (-g 0)) = shift ((-Pi.single k 1 : ι → ℤ) +ᵥ cls B) ∧
      cls B' = (Pi.single k 1 : ι → ℤ) +ᵥ cls B ∧ cone f' = (Pi.single k 1 : ι → ℤ) +ᵥ cone f := by
  obtain ⟨Y, u, v, y, w⟩ := exists_both hx h
  obtain ⟨P, e, g, p, z⟩ := exists_regular (f ≫ u.inv)
  rw [← Category.assoc, Iso.eq_comp_inv] at z
  refine ⟨_, loc.map ((twist _).map g) ≫ v.hom, fun c => e.inv ≫ loc.map ((times k c).app P), fun c => ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% times_natural k c g, w, reassoc_of% z, e.inv_hom_id_assoc]
  · rw [← IsReg.cone_desc p (k := k) (by rw [← single_vadd, vadd_neg_vadd, cls_eq.2 ⟨e⟩])]
    exact cone_of_isIso (biprod.mapIso e e).inv (𝟙 _) (by apply biprod.hom_ext' <;> simp)
  · rw [single_vadd, ← IsReg.up p, cls_eq.2 ⟨e⟩]
  · rw [single_vadd, ← cone_of_isIso _ _ z, up_cone p y]
    exact (cone_of_isIso (𝟙 _) _ (Category.id_comp _).symm).symm

end SteinbergRankThree.Picard.Slices.Cubes
