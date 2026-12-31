import Gln.GaussianModel.Varieties.Rounding.CohomologicalFunctor
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.FiniteLengthModules
import Gln.GaussianModel.Ramanujan.Module.Large.Size

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.GenericFibreTheory.Rational Pretriangulated
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] (a : G) (j : ℤ)

def sections : 𝔸.Large R ⥤ Serre.Quot (BigLength.null R) := Localization.lift (W := (𝔸.null R).trW) (𝔸.H R a j ⋙ toQuot R) (L := 𝔸.LargeLocalisation R) fun _ _ _ ⟨_, _, _, t, z⟩ =>
  @isIso_of_mono_of_epi _ _ _ _ _ _
    ((((𝔸.H R a j).map_distinguished_exact _ (inv_rot_of_distTriang _ t)).map (toQuot R)).mono_g (((Serre.isZero_q (BigLength.null R)).2 ((𝔸.null R).le_shift (-1 : ℤ) _ z a j)).eq_of_src ..))
    ((((𝔸.H R a j).map_distinguished_exact _ t).map (toQuot R)).epi_f (((Serre.isZero_q (BigLength.null R)).2 (z a j)).eq_of_tgt ..))

def sectionsIso : 𝔸.LargeLocalisation R ⋙ sections a j ≅ 𝔸.H R a j ⋙ toQuot R := Localization.fac ..

theorem serreQuotientLength_sections {X Y : 𝔸.Large R} (f : X ⟶ Y) {I} (p : _ ⟶ I) (i : I ⟶ _) [Epi p] [Mono i] (h : p ≫ i = (sections a j).map f) : serreQuotientLength I = Large.hrank f a j := by
  obtain ⟨g, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (𝔸.LargeLocalisation R).mapArrow (.mk f)
  let u := ((sectionsIso a j).app g.left).symm ≪≫ (sections a j).mapIso (Arrow.leftFunc.mapIso e)
  let v := ((sectionsIso a j).app g.right).symm ≪≫ (sections a j).mapIso (Arrow.rightFunc.mapIso e)
  rw [← Large.hrank_congr (f := (𝔸.LargeLocalisation R).map g.hom) (g := f) (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) e.hom.w.symm, Large.hrank_largeLocalisation_map, ← objectLength_image, ← serreQuotientLength_obj]
  have := strongEpi_of_epi (u.hom ≫ p); have := strongEpi_of_epi ((toQuot R).map (factorThruImage ((𝔸.H R a j).map g.hom)))
  refine serreQuotientLength_congr (image.isoStrongEpiMono (u.hom ≫ p) (i ≫ v.inv) rfl ≪≫ (image.isoStrongEpiMono ((toQuot R).map (factorThruImage _)) ((toQuot R).map (image.ι _)) ?_).symm)
  rw [← Functor.map_comp, image.fac, Category.assoc, reassoc_of% h, ← Category.assoc, Iso.eq_comp_inv]
  exact ((sectionsIso a j).inv.naturality_assoc g.hom _).trans ((_ ≫= ((sections a j).mapArrow.map e.hom).w.symm).trans (Category.assoc ..).symm)

variable (𝔸 R) in
def Γ : 𝔸.Mod R ⥤ Spaces R := (isFinite R).lift ((isFin _).ι ⋙ sections a j) fun X =>
  (serreQuotientLength_sections a j (𝟙 X.obj) (𝟙 _) (𝟙 _) (by simp)).trans_ne (Large.cohomologyLength_ne_top₂ X.2 a j)

instance : (Γ 𝔸 R a j).Additive :=
  have := (Localization.functor_additive_iff (𝔸.LargeLocalisation R) (𝔸.null R).trW (sections a j)).2 (Functor.additive_of_iso (sectionsIso a j).symm)
  inferInstanceAs (ObjectProperty.lift ..).Additive

theorem rank_Γ {X Y : 𝔸.Mod R} (f : X ⟶ Y) : rank ((Γ 𝔸 R a j).map f) = (Large.hrank f.hom a j).toReal :=
  congrArg ENNReal.toReal (serreQuotientLength_sections a j f.hom ((isFinite R).ι.map (factorThruImage ((Γ 𝔸 R a j).map f))) ((isFinite R).ι.map (image.ι _)) congr($(image.fac ((Γ 𝔸 R a j).map f)).hom))

theorem len_Γ (X : 𝔸.Mod R) : len ((Γ 𝔸 R a j).obj X) = (X.obj.hl a j).toReal := by simpa using! rank_Γ a j (𝟙 X)

theorem cohomologyLength_shift₃ (X : 𝔸.Mod R) (n : ℤ) : (X⟦n⟧).obj.hl a j = X.obj.hl a (j + n) := (Large.cohomologyLength_congr₂ (FinPart.shiftIso X n) a j).trans (Large.cohomologyLength_shift₂ ..)

theorem ranks_shift {P : Type*} [Category P] (X : P ⥤ 𝔸.Mod R) (n : ℤ) : ranks ((X ⋙ shiftFunctor _ n) ⋙ Γ 𝔸 R a j) = ranks (X ⋙ Γ 𝔸 R a (j + n)) := funext fun m => by
  refine ((m.map X).rank_map (shiftFunctor _ n ⋙ Γ 𝔸 R a j)).symm.trans (.trans ?_ ((m.map X).rank_map (Γ 𝔸 R a (j + n))))
  rw [Functor.comp_map, rank_Γ, rank_Γ, ← Large.hrank_shift]
  exact congrArg _ (Large.hrank_congr (FinPart.shiftIso ..) (FinPart.shiftIso ..) (((isFin _).ι.commShiftIso n).hom.naturality _) a j)

theorem exact_Γ : Exact (Γ 𝔸 R a j) := fun _ Y _ _ _ t => by
  have e := Large.cohomologyLength_eq_hrank_add (FinPart.isTri_iff.1 t) a j
  have := ENNReal.add_ne_top.1 (e ▸ Large.cohomologyLength_ne_top₂ Y.2 a j)
  rw [rank_Γ, rank_Γ, len_Γ, e, ENNReal.toReal_add this.1 this.2]

end GaussianVarieties.Round
