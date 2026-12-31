import Gln.GaussianModel.Ramanujan.Module.Large.SerreQuotient
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

noncomputable section
namespace RamanujanBound.Serre
open CategoryTheory Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false

variable {A J D : Type*} [Category A] [Abelian A] [Category J] [Category D] {ι : Type}

def familyIso (S : J ⥤ ShortComplex A) : S ⋙ ShortComplex.homologyFunctor A ≅ ((ShortComplex.FunctorEquivalence.inverse J A).obj S).homology :=
  let T := (ShortComplex.FunctorEquivalence.inverse J A).obj S
  NatIso.ofComponents (fun j => T.mapHomologyIso ((evaluation J A).obj j)) fun f =>
    ((Iso.eq_inv_comp _).1 (NatTrans.app_homology ((evaluation J A).map f) T)).symm

instance instPreservesColimitsOfShapeHomologicalComplexIntUpHomologyFunctorOfHasExactColimitsOfShape [HasColimitsOfShape J A] [HasExactColimitsOfShape J A] (n : ℤ) : PreservesColimitsOfShape J (homologyFunctor A (.up ℤ) n) :=
  have : PreservesColimitsOfShape J (shortComplexFunctor A (.up ℤ) n) := ⟨⟨fun h => ⟨ShortComplex.isColimitOfIsColimitπ _
    (isColimitOfPreserves (eval A _ _) h) (isColimitOfPreserves (eval A _ _) h) (isColimitOfPreserves (eval A _ _) h)⟩⟩⟩
  have : PreservesColimitsOfShape J (ShortComplex.homologyFunctor A) := ⟨fun {S} =>
    let T := (ShortComplex.FunctorEquivalence.inverse J A).obj S
    preservesColimit_of_preserves_colimit_cocone (ShortComplex.isColimitColimitCocone S) <|
      IsColimit.equivOfNatIsoOfIso (familyIso S).symm (colimit.cocone _) ((ShortComplex.homologyFunctor A).mapCocone (ShortComplex.colimitCocone S))
      (Cocone.ext (T.mapHomologyIso colim).symm fun j =>
        (Iso.comp_inv_eq _).2 ((Iso.eq_inv_comp _).1 (NatTrans.app_homology (F := (evaluation J A).obj j) (G := colim)
          ⟨fun F => colimit.ι F j, fun _ _ f => (ι_colimMap f j).symm⟩ T))) (colimit.isColimit _)⟩
  comp_preservesColimitsOfShape (shortComplexFunctor A (.up ℤ) n) (ShortComplex.homologyFunctor A)

instance instPreservesLimitsOfShapeHomologicalComplexIntUpHomologyFunctorOfHasExactLimitsOfShape [HasLimitsOfShape J A] [HasExactLimitsOfShape J A] (n : ℤ) : PreservesLimitsOfShape J (homologyFunctor A (.up ℤ) n) :=
  have : PreservesLimitsOfShape J (shortComplexFunctor A (.up ℤ) n) := ⟨⟨fun h => ⟨ShortComplex.isLimitOfIsLimitπ _
    (isLimitOfPreserves (eval A _ _) h) (isLimitOfPreserves (eval A _ _) h) (isLimitOfPreserves (eval A _ _) h)⟩⟩⟩
  have : PreservesLimitsOfShape J (ShortComplex.homologyFunctor A) := ⟨fun {S} =>
    let T := (ShortComplex.FunctorEquivalence.inverse J A).obj S
    preservesLimit_of_preserves_limit_cone (ShortComplex.isLimitLimitCone S) <|
      IsLimit.equivOfNatIsoOfIso (familyIso S).symm (limit.cone _) ((ShortComplex.homologyFunctor A).mapCone (ShortComplex.limitCone S))
      (Cone.ext (T.mapHomologyIso lim).symm fun j =>
        (Iso.comp_inv_eq _).2 ((NatTrans.app_homology (F := lim) (G := (evaluation J A).obj j)
          ⟨fun F => limit.π F j, fun _ _ f => limMap_π f j⟩ T).trans (Category.assoc ..).symm)) (limit.isLimit _)⟩
  comp_preservesLimitsOfShape (shortComplexFunctor A (.up ℤ) n) (ShortComplex.homologyFunctor A)

theorem isoMod_family {P : ObjectProperty A} [P.IsSerreClass] {S : (J ⥤ A) ⥤ A} [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    {T : (J ⥤ CochainComplex A ℤ) ⥤ CochainComplex A ℤ} (e : ∀ n, T ⋙ homologyFunctor _ _ n ≅ (Functor.whiskeringRight ..).obj (homologyFunctor _ _ n) ⋙ S)
    (h : ∀ F : J ⥤ A, (∀ j, P (F.obj j)) → P (S.obj F)) {K L : J ⥤ CochainComplex A ℤ} (f : K ⟶ L)
    (k : ∀ j, IsoMod P (f.app j)) : IsoMod P (T.map f) := fun n =>
  let g := Functor.whiskerRight f (homologyFunctor _ _ n)
  (P.isoModSerre.arrow_mk_iso_iff (Arrow.isoOfNatIso (e n) (.mk f))).2
    ⟨P.prop_of_iso (PreservesKernel.iso S g) (h _ fun j => P.prop_of_iso (PreservesKernel.iso ((evaluation J A).obj j) g).symm (k j n).1),
      P.prop_of_iso (PreservesCokernel.iso S g) (h _ fun j => P.prop_of_iso (PreservesCokernel.iso ((evaluation J A).obj j) g).symm (k j n).2)⟩

section
open HomotopyCategory (quotient)
variable [Preadditive D] (L : HomotopyCategory A (.up ℤ) ⥤ D) (W : MorphismProperty (HomotopyCategory A (.up ℤ))) [L.IsLocalization W] [L.Additive]
  [W.HasLeftCalculusOfFractions] [W.HasRightCalculusOfFractions] (K : ι → CochainComplex A ℤ)

theorem quotient_eq_zero {X Y : CochainComplex A ℤ} {f : X ⟶ Y} : (quotient _ _).map f = 0 ↔ ∃ h, f = Homotopy.nullHomotopicMap' h := by
  refine ⟨fun e => ?_, fun ⟨h, e⟩ => e ▸ (HomotopyCategory.eq_of_homotopy _ _ (Homotopy.nullHomotopy' h)).trans (Functor.map_zero ..)⟩
  have h := HomotopyCategory.homotopyOfEq f 0 (by simpa using e)
  refine ⟨fun i j _ => h.hom i j, hom_ext _ _ fun n => (h.comm n).trans ?_⟩
  have a : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
  have b : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  rw [Homotopy.nullHomotopicMap'_f a b, dNext_eq _ b, prevD_eq _ a, zero_f, add_zero]

include W

theorem preserves_sigma [HasCoproductsOfShape ι A] (h : ∀ (Y : ι → CochainComplex A ℤ) (s : ∀ i, Y i ⟶ K i),
    (∀ i, IsIso ((quotient _ _ ⋙ L).map (s i))) → IsIso ((quotient _ _ ⋙ L).map (Limits.Sigma.map s))) :
    PreservesColimit (Discrete.functor K) (quotient _ _ ⋙ L) := by
  set Q := quotient _ _ ⋙ L
  have key Z : Function.Bijective fun (f : Q.obj (∐ K) ⟶ Q.obj Z) i => Q.map (Sigma.ι K i) ≫ f := by
    refine ⟨fun f g e => sub_eq_zero.1 ?_, fun f => ?_⟩
    · obtain ⟨@⟨⟨P⟩, ⟨u : _ ⟶ P⟩, s, hs⟩, w⟩ := Localization.exists_leftFraction L W (f - g)
      have := Localization.inverts L W s hs
      replace w : (f - g) ≫ L.map s = Q.map u := (IsIso.eq_comp_inv _).1 w
      have z i : ∃ (Y : _) (t : Y ⟶ K i), IsIso (Q.map t) ∧ ∃ h, t ≫ Sigma.ι K i ≫ u = Homotopy.nullHomotopicMap' h := by
        obtain ⟨⟨Y⟩, ⟨t⟩, ht, z⟩ := (MorphismProperty.map_eq_iff_precomp L W ((quotient _ _).map (Sigma.ι K i ≫ u)) 0).1
          ((Q.map_comp ..).trans (by rw [← w, ← Category.assoc, Preadditive.comp_sub, sub_eq_zero.2 (congrFun e i)]; simp))
        exact ⟨Y, t, Localization.inverts L W _ ht, quotient_eq_zero.1 (z.trans comp_zero)⟩
      choose Y t i k z using z
      have := h Y t i
      have z : Limits.Sigma.map t ≫ u = Homotopy.nullHomotopicMap' fun m n r =>
          Cofan.IsColimit.desc (isColimitOfHasCoproductOfPreservesColimit (eval A _ m) Y) fun i => k i m n r := Sigma.hom_ext _ _ fun i => by
        rw [Sigma.ι_map_assoc, z, Homotopy.comp_nullHomotopicMap']
        congr; funext m n r
        exact (Cofan.IsColimit.fac (isColimitOfHasCoproductOfPreservesColimit (eval A _ m) Y) (fun i => k i m n r) i).symm
      rw [← cancel_mono (L.map s), w, ← cancel_epi (Q.map (Limits.Sigma.map t)), ← Q.map_comp, zero_comp, comp_zero]
      exact (L.congr_map (quotient_eq_zero.2 ⟨_, z⟩)).trans (L.map_zero ..)
    · have z i : ∃ (Y : _) (s : Y ⟶ K i) (u : Y ⟶ Z), IsIso (Q.map s) ∧ Q.map s ≫ f i = Q.map u := by
        obtain ⟨@⟨⟨Y⟩, ⟨s : Y ⟶ K i⟩, hs, ⟨u : Y ⟶ Z⟩⟩, e⟩ := Localization.exists_rightFraction L W (f i)
        have i : IsIso (Q.map s) := Localization.inverts L W _ hs
        exact ⟨Y, s, u, i, (IsIso.eq_inv_comp _).1 e⟩
      choose Y s u i z using z
      have := h Y s i
      refine ⟨inv (Q.map (Limits.Sigma.map s)) ≫ Q.map (Sigma.desc u), funext fun i => (cancel_epi (Q.map (s i))).1 ?_⟩
      rw [← Q.map_comp_assoc, ← Sigma.ι_map, Q.map_comp_assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, Sigma.ι_comp_desc, z]
  have := Localization.essSurj L W
  have ex (c : Cofan fun i => Q.obj (K i)) : ∃! f : _ ⟶ c.pt, ∀ i, Q.map (Sigma.ι K i) ≫ f = c.inj i := by
    have e : Q.obj _ ≅ _ := Q.objObjPreimageIso c.pt
    refine (e.homToEquiv.existsUnique_congr fun f => ?_).1 ((key _).existsUnique (c.inj · ≫ e.inv))
    simp only [funext_iff, Iso.eq_comp_inv, Category.assoc, Iso.homToEquiv_apply]
  choose f w u using ex
  exact preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct K) ((isColimitMapCoconeCofanMkEquiv Q ..).symm (Cofan.IsColimit.mk _ f w u))

theorem preserves_pi [HasProductsOfShape ι A] (h : ∀ (Y : ι → CochainComplex A ℤ) (s : ∀ i, K i ⟶ Y i), (∀ i, IsIso ((quotient _ _ ⋙ L).map (s i))) →
    ∃ (Z : ι → CochainComplex A ℤ) (t : ∀ i, Y i ⟶ Z i), (∀ i, IsIso ((quotient _ _ ⋙ L).map (t i))) ∧
      IsIso ((quotient _ _ ⋙ L).map (Limits.Pi.map fun i => s i ≫ t i))) : PreservesLimit (Discrete.functor K) (quotient _ _ ⋙ L) := by
  set Q := quotient _ _ ⋙ L
  have key X : Function.Bijective fun (f : Q.obj X ⟶ Q.obj (∏ᶜ K)) i => f ≫ Q.map (Pi.π K i) := by
    refine ⟨fun f g e => sub_eq_zero.1 ?_, fun f => ?_⟩
    · obtain ⟨@⟨⟨P⟩, s, hs, ⟨u : P ⟶ _⟩⟩, w⟩ := Localization.exists_rightFraction L W (f - g)
      have := Localization.inverts L W s hs
      replace w : L.map s ≫ (f - g) = Q.map u := (IsIso.eq_inv_comp _).1 w
      have z i : ∃ (Y : _) (t : K i ⟶ Y), IsIso (Q.map t) ∧ ∃ h, u ≫ Pi.π K i ≫ t = Homotopy.nullHomotopicMap' h := by
        obtain ⟨⟨Y⟩, ⟨t⟩, ht, z⟩ := (MorphismProperty.map_eq_iff_postcomp L W ((quotient _ _).map (u ≫ Pi.π K i)) 0).1
          ((Q.map_comp ..).trans (by rw [← w, Category.assoc, Preadditive.sub_comp, sub_eq_zero.2 (congrFun e i)]; simp))
        exact ⟨Y, t, Localization.inverts L W _ ht, quotient_eq_zero.1 (by rw [← Category.assoc]; exact z.trans zero_comp)⟩
      choose Y t i k z using z
      obtain ⟨Z, v, -, _⟩ := h Y t i
      have z : u ≫ Limits.Pi.map (fun i => t i ≫ v i) = Homotopy.nullHomotopicMap' fun m n r =>
          Fan.IsLimit.lift (isLimitOfHasProductOfPreservesLimit (eval A _ n) Z) fun i => k i m n r ≫ (v i).f n := Pi.hom_ext _ _ fun i => by
        rw [Category.assoc, Pi.map_π, reassoc_of% z, Homotopy.nullHomotopicMap'_comp, Homotopy.nullHomotopicMap'_comp]
        congr; funext m n r
        exact (Fan.IsLimit.fac (isLimitOfHasProductOfPreservesLimit (eval A _ n) Z) (fun i => k i m n r ≫ (v i).f n) i).symm
      rw [← cancel_epi (L.map s), w, ← cancel_mono (Q.map (Limits.Pi.map fun i => t i ≫ v i)), ← Q.map_comp, comp_zero, zero_comp]
      exact (L.congr_map (quotient_eq_zero.2 ⟨_, z⟩)).trans (L.map_zero ..)
    · have z i : ∃ (Y : _) (s : K i ⟶ Y) (u : X ⟶ Y), IsIso (Q.map s) ∧ f i ≫ Q.map s = Q.map u := by
        obtain ⟨@⟨⟨Y⟩, ⟨u : X ⟶ Y⟩, ⟨s : K i ⟶ Y⟩, hs⟩, e⟩ := Localization.exists_leftFraction L W (f i)
        have i : IsIso (Q.map s) := Localization.inverts L W _ hs
        exact ⟨Y, s, u, i, (IsIso.eq_comp_inv _).1 e⟩
      choose Y s u i z using z
      obtain ⟨Z, v, _, _⟩ := h Y s i
      refine ⟨Q.map (Pi.lift fun i => u i ≫ v i) ≫ inv (Q.map (Limits.Pi.map fun i => s i ≫ v i)),
        funext fun i => (cancel_mono (Q.map (s i) ≫ Q.map (v i))).1 ?_⟩
      rw [← Category.assoc (f i), z, Category.assoc, ← Q.map_comp, ← Q.map_comp, ← Pi.map_π fun i => s i ≫ v i, Q.map_comp, Category.assoc,
        IsIso.inv_hom_id_assoc, ← Q.map_comp, Pi.lift_comp_π, Q.map_comp]
  have := Localization.essSurj L W
  have ex (c : Fan fun i => Q.obj (K i)) : ∃! f : c.pt ⟶ _, ∀ i, f ≫ Q.map (Pi.π K i) = c.proj i := by
    have e : Q.obj _ ≅ _ := Q.objObjPreimageIso c.pt
    refine (e.homFromEquiv.existsUnique_congr fun f => ?_).1 ((key _).existsUnique (e.hom ≫ c.proj ·))
    simp only [funext_iff, Iso.inv_comp_eq, Category.assoc, Iso.homFromEquiv_apply]
  choose f w u using ex
  exact preservesLimit_of_preserves_limit_cone (productIsProduct K) ((isLimitMapConeFanMkEquiv Q ..).symm (Fan.IsLimit.mk _ f w u))
end

theorem exists_family {C : Type*} [Category C] (Q : C ⥤ D) [Q.EssSurj] (F : Discrete ι ⥤ D) : ∃ K, Nonempty (Discrete.functor K ⋙ Q ≅ F) :=
  ⟨fun i => Q.objPreimage (F.obj ⟨i⟩), ⟨Discrete.natIso fun _ => Q.objObjPreimageIso _⟩⟩

theorem hasCoproducts {C : Type*} [Category C] [HasCoproductsOfShape ι C] (Q : C ⥤ D) [Q.EssSurj] [PreservesColimitsOfShape (Discrete ι) Q] :
    HasCoproductsOfShape ι D := ⟨fun F => have ⟨_, ⟨e⟩⟩ := exists_family Q F; hasColimit_of_iso e.symm⟩

open DerivedCategory
variable [HasDerivedCategory A]

theorem isIso_Qh {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    IsIso ((HomotopyCategory.quotient _ _ ⋙ Qh).map f) ↔ ∀ n, IsIso ((HomologicalComplex.homologyFunctor _ _ n).map f) :=
  (NatIso.isIso_map_iff (quotientCompQhIso A) f).trans ((isIso_iff _ _).trans (forall_congr' fun n => NatIso.isIso_map_iff (homologyFunctorFactors A n) f))

instance instPreservesColimitsOfShapeCochainComplexIntDerivedCategoryDiscreteQOfHasExactColimitsOfShape [HasCoproductsOfShape ι A] [HasExactColimitsOfShape (Discrete ι) A] : PreservesColimitsOfShape (Discrete ι) (Q (C := A)) :=
  have i (K : ι → CochainComplex A ℤ) := preserves_sigma Qh (HomotopyCategory.quasiIso A _) K fun _ s h => (isIso_Qh _).2 fun n =>
    have i i := (isIso_Qh _).1 (h i) n
    (NatIso.isIso_map_iff (preservesColimitNatIso (HomologicalComplex.homologyFunctor _ _ n)) _).2
      (@Functor.map_isIso _ _ _ _ _ _ colim _ (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun j => i j.as))
  have := preservesColimitsOfShape_of_discrete (J := ι) (HomotopyCategory.quotient A _ ⋙ Qh)
  preservesColimitsOfShape_of_natIso (quotientCompQhIso A)

instance instPreservesLimitsOfShapeCochainComplexIntDerivedCategoryDiscreteQOfHasExactLimitsOfShape [HasProductsOfShape ι A] [HasExactLimitsOfShape (Discrete ι) A] : PreservesLimitsOfShape (Discrete ι) (Q (C := A)) :=
  have i (K : ι → CochainComplex A ℤ) := preserves_pi Qh (HomotopyCategory.quasiIso A _) K fun Y s h => ⟨Y, fun _ => 𝟙 _, inferInstance, (isIso_Qh _).2 fun n =>
    have i i := (isIso_Qh (s i ≫ 𝟙 _)).1 (by rw [Category.comp_id]; exact h i) n
    (NatIso.isIso_map_iff (preservesLimitNatIso (HomologicalComplex.homologyFunctor _ _ n)) _).2
      (@Functor.map_isIso _ _ _ _ _ _ lim _ (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun j => i j.as))⟩
  have := preservesLimitsOfShape_of_discrete (J := ι) (HomotopyCategory.quotient A _ ⋙ Qh)
  preservesLimitsOfShape_of_natIso (quotientCompQhIso A)

end RamanujanBound.Serre
