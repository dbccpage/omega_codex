import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.RegularComplexes

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits CochainComplex Functor

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {ι 𝒜 : Type} [Fintype ι] [DecidableEq ι] [SmallCategory 𝒜] [Abelian 𝒜] {P Y : ModuleCochainComplex₂ ι 𝒜} (k : ι)

@[simps] def pencil : ModuleCochainComplex₂ ι 𝒜 ⥤ Arrow (ModuleCochainComplex₂ ι 𝒜) where
  obj Y := .mk (X := Y ⊞ Y) (biprod.desc ((times k 1).app Y) (-(times k 0).app Y))
  map g := Arrow.homMk (biprod.map g g) ((twist _).map g) (by apply biprod.hom_ext' <;> simpa using (times k _).naturality g)
  map_id _ := by ext1 <;> simp; apply biprod.hom_ext <;> simp
  map_comp _ _ := by ext1 <;> simp; apply biprod.hom_ext <;> simp

def fibre : ModuleCochainComplex₂ ι 𝒜 ⥤ ModuleCochainComplex₂ ι 𝒜 := pencil k ⋙ Cubes.cones (B := Deg ι ⥤ 𝒜) ⋙ CategoryTheory.shiftFunctor _ (-1 : ℤ)

instance (a : ι → ℕ) : PreservesBinaryBiproducts (twist (𝒜 := 𝒜) a) := preservesBinaryBiproducts_of_preservesBiproducts _

def pencilIso : pencil (𝒜 := 𝒜) k ⋙ (twist (Pi.single k 1)).mapArrow ≅ twist (Pi.single k 1) ⋙ pencil k :=
  NatIso.ofComponents (fun Y => Arrow.isoMk ((twist _).mapBiprod Y Y) (.refl _)
    ((biprod.mapBiprod_hom_desc (twist _) Y Y ((times k 1).app Y) (-(times k 0).app Y)).trans (Category.comp_id _).symm)) fun g => by
      ext1
      · apply biprod.hom_ext <;> simp [mapBiprod_hom, ← Functor.map_comp]
      · simp

def fibreIso : fibre (𝒜 := 𝒜) k ⋙ twist (Pi.single k 1) ≅ twist (Pi.single k 1) ⋙ fibre k :=
  let K := Cubes.cones (B := Deg ι ⥤ 𝒜)
  let a := isoWhiskerLeft (pencil (𝒜 := 𝒜) k ⋙ K) ((twist (𝒜 := 𝒜) (Pi.single k 1)).commShiftIso (-1 : ℤ))
  let b := isoWhiskerLeft (pencil (𝒜 := 𝒜) k) (conesIso (tw (𝒜 := 𝒜) (Pi.single k 1)))
  let c := isoWhiskerRight (pencilIso (𝒜 := 𝒜) k) K
  a ≪≫ (isoWhiskerRight (b ≪≫ c) (CategoryTheory.shiftFunctor (ModuleCochainComplex₂ ι 𝒜) (-1 : ℤ)) :)

abbrev unshift := shiftFunctorCompIsoId (ModuleCochainComplex₂ ι 𝒜) (1 : ℤ) (-1) (add_neg_cancel _)

def ofFibre (Y : ModuleCochainComplex₂ ι 𝒜) : (fibre k).obj Y ⟶ Y ⊞ Y := (conesδ.app ((pencil k).obj Y))⟦-1⟧' ≫ unshift.hom.app _

@[reassoc] theorem ofFibre_natural (g : P ⟶ Y) : (fibre k).map g ≫ ofFibre k Y = ofFibre k P ≫ biprod.map g g :=
  (whiskerRight (conesδ (B := Deg ι ⥤ 𝒜)) (CategoryTheory.shiftFunctor (ModuleCochainComplex₂ ι 𝒜) (-1 : ℤ)) ≫ (whiskerLeft Arrow.leftFunc (unshift (ι := ι) (𝒜 := 𝒜)).hom :)).naturality ((pencil k).map g)

abbrev IsReg.seq (h : IsReg Y) : ShortComplex (ModuleCochainComplex₂ ι 𝒜) :=
  .mk (X₁ := Y) (biprod.lift ((times k 0).app Y) ((times k 1).app Y)) ((pencil k).obj ((Cubes.twist (Pi.single k 1)).obj Y)).hom (h.square k).toCommSq.shortComplex'.zero

def IsReg.toFibre (h : IsReg Y) : Y ⟶ (fibre k).obj ((Cubes.twist (Pi.single k 1)).obj Y) :=
  unshift.inv.app Y ≫ (toCone (h.seq k))⟦(-1 : ℤ)⟧'

instance (h : IsReg Y) : IsIso (loc.map (h.toFibre k)) := by
  have := quasiIso_toCone (S := h.seq k) (shortExact_of_square (h.square k))
  have : QuasiIso (h.toFibre k) := by unfold IsReg.toFibre; infer_instance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ ((res.mapHomologicalComplex (.up ℤ)).map (h.toFibre k))).2 inferInstance

@[reassoc] theorem IsReg.toFibre_ofFibre (h : IsReg Y) : h.toFibre k ≫ ofFibre k _ = biprod.lift ((times k 0).app Y) ((times k 1).app Y) := by
  rw [toFibre, ofFibre, Category.assoc, ← Functor.map_comp_assoc]
  erw [toCone_δ]
  exact NatIso.naturality_1 unshift _

theorem IsReg.toFibre_natural (p : IsReg P) (y : IsReg Y) (g : P ⟶ Y) : g ≫ y.toFibre k = p.toFibre k ≫ (fibre k).map ((Cubes.twist _).map g) := by
  have := toCone_natural (S := p.seq k) (S' := y.seq k)
    ⟨g, _, _, by apply biprod.hom_ext <;> simpa using (times k _).naturality g, ((pencil k).map ((Cubes.twist _).map g)).w⟩
  refine (unshift.inv.naturality_assoc g _).trans ?_
  simpa [toFibre, fibre] using unshift.inv.app P ≫= congr($this⟦(-1 : ℤ)⟧')

theorem IsReg.fibre (h : IsReg Y) : IsReg ((fibre k).obj Y) :=
  (IsReg.cone (fun W n => ((h W n).biprod (h W n)).of_iso (HomologicalComplex.biprodXIso Y Y n).symm) (h.twist _) _).shift _

end SteinbergRankThree.Picard.Slices.Cubes
