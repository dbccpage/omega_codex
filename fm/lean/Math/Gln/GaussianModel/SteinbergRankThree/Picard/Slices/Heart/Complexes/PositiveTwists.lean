import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.InverseTwist

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits CochainComplex Triangles Function

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {ι 𝒜 : Type} [Fintype ι] [DecidableEq ι] [SmallCategory 𝒜] [Abelian 𝒜] {P Y : ModuleCochainComplex₂ ι 𝒜} {a b : ι → ℕ} {k : ι} {A E Q : Cls (Der ι 𝒜)}

def up (a : ι → ℕ) (E : Cls (Der ι 𝒜)) : Cls (Der ι 𝒜) := cls (loc.obj ((twist a).obj (exists_isReg E).choose))

theorem up_cls (h : ∀ n, Reg (a + 1) (Y.X n)) : up a (cls (loc.obj Y)) = cls (loc.obj ((twist a).obj Y)) := by
  obtain ⟨p, e⟩ := (exists_isReg (cls (loc.obj Y))).choose_spec
  obtain ⟨Z, s, t, z, _, _⟩ := exists_regular_roof e
  have := isIso_twist (a := a) s (z _) (p _)
  have := isIso_twist t (z _) h
  exact cls_eq.2 ⟨(asIso (loc.map ((twist a).map s))).symm ≪≫ asIso (loc.map ((twist a).map t))⟩

theorem IsReg.up (h : IsReg Y) : up a (cls (loc.obj Y)) = cls (loc.obj ((Cubes.twist a).obj Y)) := up_cls (h _)

@[simps] def Deg.same (h : a = b) : Deg.mk a ≅ .mk b where
  hom := ⟨0, by simp [h]⟩
  inv := ⟨0, by simp [h]⟩

theorem up_zero : up 0 E = E := by
  obtain ⟨P, p, rfl⟩ := exists_isReg E
  let e : Deg.add (0 : ι → ℕ) ≅ 𝟭 _ := NatIso.ofComponents fun a => Deg.same (add_zero a.val)
  exact p.up.trans (cls_eq.2 ⟨loc.mapIso ((NatIso.mapHomologicalComplex ((Functor.whiskeringLeft _ _ 𝒜).mapIso e) _).app P)⟩)

theorem up_up : up a (up b E) = up (a + b) E := by
  obtain ⟨P, p, rfl⟩ := exists_isReg E
  let e : Deg.add a ⋙ Deg.add b ≅ Deg.add (a + b) := NatIso.ofComponents fun c => Deg.same (add_assoc c.val a b)
  rw [p.up, p.up, (p.twist b).up]
  exact cls_eq.2 ⟨loc.mapIso ((NatIso.mapHomologicalComplex ((Functor.whiskeringLeft _ _ 𝒜).mapIso e) _).app P)⟩

theorem up_cone (p : IsReg P) (y : IsReg Y) (g : P ⟶ Y) : up a (cone (loc.map g)) = cone (loc.map ((twist a).map g)) := by
  rw [cone_map, cone_map, (p.cone y g).up]
  exact cls_eq.2 ⟨loc.mapIso (mappingCone.mapHomologicalComplexIso g _)⟩

theorem up_shift : up a (shift E) = shift (up a E) := by
  obtain ⟨P, p, rfl⟩ := exists_isReg E
  have h (P : ModuleCochainComplex₂ ι 𝒜) : cls (loc.obj (P⟦(1 : ℤ)⟧)) = shift (cls (loc.obj P)) :=
    cls_eq.2 ⟨((res.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).commShiftIso (1 : ℤ)).app P⟩
  rw [p.up, ← h, ← h, (p.shift 1).up]
  exact cls_eq.2 ⟨loc.mapIso (((twist a).commShiftIso (1 : ℤ)).app P)⟩

theorem exists_chain (h : Tri A E Q) : ∃ (P Y : ModuleCochainComplex₂ ι 𝒜) (g : P ⟶ Y), IsReg P ∧ IsReg Y ∧ cls (loc.obj P) = A ∧ cls (loc.obj Y) = E ∧ cone (loc.map g) = Q := by
  obtain ⟨Y, y, rfl⟩ := exists_isReg E
  obtain ⟨B, f, rfl, rfl⟩ := exists_of_tri h
  obtain ⟨P, e, g, p, w⟩ := exists_regular f
  exact ⟨P, Y, g, p, y, cls_eq.2 ⟨e⟩, rfl, cone_of_isIso e.hom (𝟙 _) (by simpa)⟩

theorem tri_up (h : Tri A E Q) : Tri (up a A) (up a E) (up a Q) := by
  obtain ⟨P, Y, g, p, y, rfl, rfl, rfl⟩ := exists_chain h
  rw [p.up, y.up, up_cone p y]
  exact tri_cone _

theorem IsReg.cone_desc (y : IsReg Y) (h : cls (loc.obj Y) = Cubes.up (Pi.single k 1) E) :
    Slices.cone (biprod.desc (loc.map ((times k 1).app Y)) (-loc.map ((times k 0).app Y))) = Triangles.shift E := by
  obtain ⟨P, p, rfl⟩ := exists_isReg E
  obtain ⟨Z, s, t, z, _, _⟩ := exists_regular_roof (h.trans p.up)
  let κ (Y : ModuleCochainComplex₂ ι 𝒜) := Slices.cone (biprod.desc (loc.map ((times k 1).app Y)) (-loc.map ((times k 0).app Y)))
  have same {Y} (y : IsReg Y) (s : Z ⟶ Y) [IsIso (loc.map s)] : κ Z = κ Y :=
    have := isIso_twist (a := Pi.single k 1) s (z _) (y _)
    cone_of_isIso (biprod.mapIso (asIso (loc.map s)) (asIso (loc.map s))).hom (loc.map ((Cubes.twist (Pi.single k 1)).map s))
      (by apply biprod.hom_ext' <;> simpa using times_natural k _ s)
  exact (same y s).symm.trans ((same (p.twist _) t).trans (p.cones k).2)

theorem up_fibre (p : IsReg P) : up (Pi.single k 1) (cls (loc.obj ((fibre k).obj P))) = cls (loc.obj P) :=
  (p.fibre k).up.trans (cls_eq.2 ⟨loc.mapIso ((fibreIso k).app P) ≪≫ (asIso (loc.map (p.toFibre k))).symm⟩)

theorem up_cone_fibre (p : IsReg P) (y : IsReg Y) (g : P ⟶ Y) : up (Pi.single k 1) (cone (loc.map ((fibre k).map g))) = cone (loc.map g) := by
  rw [up_cone (p.fibre k) (y.fibre k)]
  refine (cone_of_isIso (g := loc.map ((fibre k).map ((twist (Pi.single k 1)).map g))) (loc.map ((fibreIso k).hom.app P)) (loc.map ((fibreIso k).hom.app Y)) ?_).trans
    (cone_of_isIso (loc.map (p.toFibre k)) (loc.map (y.toFibre k)) ?_).symm <;> rw [← loc.map_comp, ← loc.map_comp]
  exacts [loc.congr_map ((fibreIso k).hom.naturality g), loc.congr_map (p.toFibre_natural k y g)]

theorem up_equivalence (a : ι → ℕ) : Bijective (up (𝒜 := 𝒜) a) ∧ ∀ A E Q : Cls (Der ι 𝒜), Tri (up a A) (up a E) (up a Q) → Tri A E Q := by
  induction a using WellFoundedLT.induction with | _ a ih
  obtain rfl | n := eq_or_ne a 0
  · simp [Bijective, Function.Injective, Surjective, up_zero]
  obtain ⟨k, n⟩ := ne_iff.1 n
  obtain ⟨b, l, rfl⟩ := exists_add_single (c := a) (Nat.pos_of_ne_zero n)
  have i : Injective (up (𝒜 := 𝒜) (Pi.single k 1)) := fun A E h =>
    let ⟨Y, y, e⟩ := exists_isReg (up (Pi.single k 1) A); shift.injective ((y.cone_desc e).symm.trans (y.cone_desc (e.trans h)))
  have s : Surjective (up (𝒜 := 𝒜) (Pi.single k 1)) := fun E => let ⟨Y, y, e⟩ := exists_isReg E; ⟨_, (up_fibre y).trans e⟩
  refine ⟨by simpa only [comp_def, up_up] using (ih b l).1.comp ⟨i, s⟩, fun A E Q h => ?_⟩
  simp only [← up_up] at h
  obtain ⟨P, Y, g, p, y, u, v, w⟩ := exists_chain ((ih b l).2 _ _ _ h)
  rw [← i ((up_fibre p).trans u), ← i ((up_fibre y).trans v), ← i ((up_cone_fibre p y g).trans w)]
  exact tri_cone _

end SteinbergRankThree.Picard.Slices.Cubes
