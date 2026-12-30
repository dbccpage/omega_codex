import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Mathlib
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace RelativeFrobeniusEtaleIso
theorem spec_cancel {K : Type} [Field K] (ψ : CommRingCat.of K ⟶ CommRingCat.of K) {X : SmallScheme₂}
    (g₁ g₂ : Spec (CommRingCat.of K) ⟶ X) (h : Spec.map ψ ≫ g₁ = Spec.map ψ ≫ g₂) : g₁ = g₂ := by
  have key : ∀ g : Spec (CommRingCat.of K) ⟶ X, Spec.map ψ ≫ g = (Scheme.SpecToEquivOfField K X).symm
      ⟨(Scheme.SpecToEquivOfField K X g).1, (Scheme.SpecToEquivOfField K X g).2 ≫ ψ⟩ := by
    intro g
    conv_lhs => rw [← (Scheme.SpecToEquivOfField K X).symm_apply_apply g]
    simp only [Scheme.SpecToEquivOfField_symm_apply, Spec.map_comp, Category.assoc]
  rw [key, key] at h
  have h' := (Scheme.SpecToEquivOfField K X).symm.injective h
  apply (Scheme.SpecToEquivOfField K X).injective
  rw [Scheme.SpecToEquivOfField_eq_iff] at h' ⊢
  obtain ⟨e, he⟩ := h'
  refine ⟨e, ?_⟩
  have : Mono ψ := ConcreteCategory.mono_of_injective ψ ψ.hom.injective
  exact (cancel_mono ψ).1 (by simpa only [Category.assoc] using he)
theorem universallyInjective_frob {X : SmallScheme₂} {p : ℕ} (r : ℕ) (hp : p.Prime) (h : (p : Γ(X, ⊤)) = 0) :
    UniversallyInjective (frob X p r hp h) := by
  refine ((tfae_universallyInjective (frob X p r hp h)).out 2 1).1 ?_
  intro K _ g₁ g₂ hg
  simp only at hg
  have hK : ((p : ℕ) : Γ(Spec (CommRingCat.of K), ⊤)) = 0 := by rw [← map_natCast g₁.appTop.hom, h, map_zero]
  have e : ∀ g : Spec (CommRingCat.of K) ⟶ X, frob _ p r hp hK ≫ g = g ≫ frob X p r hp h := fun g =>
    frob_sq _ _ g (p ^ r) (frob_pt _ p r hp _) (frob_pt _ p r hp _) (frob_appLE _ p r hp _) (frob_appLE _ p r hp _)
  apply spec_cancel (Spec.preimage (frob _ p r hp hK))
  rw [Spec.map_preimage, e, e, hg]
section rel
variable {X : SmallScheme₂} (Fr : X ⟶ X) (Φ : ∀ V : X.Etale, V.left ⟶ V.left)
  (hS : ∀ V : X.Etale, Φ V ≫ eh V = eh V ≫ Fr)
theorem isIso_relativeFrobenius_left (hFr : UniversallyInjective Fr) (hΦ : ∀ V, UniversallyInjective (Φ V))
    (hpt : ∀ V (x : V.left), Φ V x = x) (V : X.Etale) : IsIso (etaleRelativeFrobenius Fr Φ hS V).left := by
  have hW1 : (etaleRelativeFrobenius Fr Φ hS V).left ≫ etaleBaseChangeFst Fr V = etaleBaseChangeFst (𝟙 X) V ≫ Φ V := etaleRelativeFrobenius_fst Fr Φ hS V
  have hW2 : (etaleRelativeFrobenius Fr Φ hS V).left ≫ eh ((bcE Fr).obj V) = eh ((bcE (𝟙 X)).obj V) := e_w _
  have ui : UniversallyInjective (etaleRelativeFrobenius Fr Φ hS V).left := by
    refine ((tfae_universallyInjective (etaleRelativeFrobenius Fr Φ hS V).left).out 2 1).1 ?_
    intro K _ g₁ g₂ hg
    simp only at hg
    have a1 : g₁ ≫ etaleBaseChangeFst (𝟙 X) V = g₂ ≫ etaleBaseChangeFst (𝟙 X) V := by
      have hi : ∀ (K : Type) [Field K], Function.Injective (fun g : Spec (.of K) ⟶ V.left ↦ g ≫ Φ V) :=
        ((tfae_universallyInjective (Φ V)).out 1 2).1 (hΦ V)
      apply hi K
      simp only
      rw [Category.assoc, Category.assoc, ← hW1, ← Category.assoc, hg, Category.assoc]
    have a2 : g₁ ≫ eh ((bcE (𝟙 X)).obj V) = g₂ ≫ eh ((bcE (𝟙 X)).obj V) := by
      rw [← hW2, ← Category.assoc, hg, Category.assoc]
    exact (etaleBaseChange_isPullback (𝟙 X) V).hom_ext a1 a2
  have hfst : UniversallyInjective (etaleBaseChangeFst Fr V) :=
    MorphismProperty.of_isPullback (etaleBaseChange_isPullback Fr V).flip hFr
  have sur : Surjective (etaleRelativeFrobenius Fr Φ hS V).left := by
    refine ⟨fun v' => ?_⟩
    set a := etaleBaseChangeFst Fr V v'
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := eh V) (g := 𝟙 X) a (eh V a) rfl
    refine ⟨w, ?_⟩
    apply Scheme.Hom.injective (etaleBaseChangeFst Fr V)
    have := congrArg (fun m => m.base w) hW1
    simp only [Scheme.Hom.comp_base] at this
    show (etaleBaseChangeFst Fr V) ((etaleRelativeFrobenius Fr Φ hS V).left w) = (etaleBaseChangeFst Fr V) v'
    rw [show (etaleBaseChangeFst Fr V) ((etaleRelativeFrobenius Fr Φ hS V).left w) = Φ V (etaleBaseChangeFst (𝟙 X) V w) from this, hpt]
    exact hw
  have : IsOpenImmersion (etaleRelativeFrobenius Fr Φ hS V).left := by
    have : Mono (etaleRelativeFrobenius Fr Φ hS V).left := by
      rw [← pullback.isIso_diagonal_iff, isIso_iff_isOpenImmersion_and_surjective]
      exact ⟨inferInstance, (UniversallyInjective.iff_diagonal _).1 ui⟩
    exact IsOpenImmersion.of_flat_of_mono _
  exact (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, sur⟩
variable (hN : ∀ {V W : X.Etale} (a : V ⟶ W), Φ V ≫ a.left = a.left ≫ Φ W)
theorem isIso_relativeFrobenius_app (hFr : UniversallyInjective Fr) (hΦ : ∀ V, UniversallyInjective (Φ V))
    (hpt : ∀ V (x : V.left), Φ V x = x) (V : X.Etale) : IsIso ((relativeFrobeniusNatTrans Fr Φ hN hS).app V) := by
  have := isIso_relativeFrobenius_left Fr Φ hS hFr hΦ hpt V
  have hw : inv (etaleRelativeFrobenius Fr Φ hS V).left ≫ eh ((bcE (𝟙 X)).obj V) = eh ((bcE Fr).obj V) := by
    rw [IsIso.inv_comp_eq, e_w]
  refine ⟨⟨etaleHomMk (inv (etaleRelativeFrobenius Fr Φ hS V).left) hw, e_ext ?_, e_ext ?_⟩⟩
  · show (etaleRelativeFrobenius Fr Φ hS V).left ≫ inv (etaleRelativeFrobenius Fr Φ hS V).left = 𝟙 _
    exact IsIso.hom_inv_id _
  · show inv (etaleRelativeFrobenius Fr Φ hS V).left ≫ (etaleRelativeFrobenius Fr Φ hS V).left = 𝟙 _
    exact IsIso.inv_hom_id _
variable (Λ : Type) [CommRing Λ]
theorem relPush_iso (hFr : UniversallyInjective Fr) (hΦ : ∀ V, UniversallyInjective (Φ V))
    (hpt : ∀ V (x : V.left), Φ V x = x) : IsIso (relPush (Λ := Λ) Fr Φ hN hS) := by
  have hI : ∀ V, IsIso ((relativeFrobeniusNatTrans Fr Φ hN hS).app V) := isIso_relativeFrobenius_app Fr Φ hS hN hFr hΦ hpt
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun F => ?_
  have h : IsIso ((sheafToPresheaf _ _).map ((relPush (Λ := Λ) Fr Φ hN hS).app F)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun V => ?_
    show IsIso (F.obj.map ((relativeFrobeniusNatTrans Fr Φ hN hS).app V.unop).op)
    infer_instance
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
theorem pullbackIdToPullbackFrobenius_iso (hFr : UniversallyInjective Fr) (hΦ : ∀ V, UniversallyInjective (Φ V))
    (hpt : ∀ V (x : V.left), Φ V x = x) : IsIso (pullbackIdToPullbackFrobenius (Λ := Λ) Fr Φ hN hS) := by
  have := relPush_iso Fr Φ hS hN Λ hFr hΦ hpt
  unfold pullbackIdToPullbackFrobenius
  infer_instance
end rel
end RelativeFrobeniusEtaleIso
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace FrobeniusArrowDerived
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} (Fr : X ⟶ X) (β : pb Λ (𝟙 X) ⟶ pb Λ Fr) [IsIso β]
instance isIso_dNat : IsIso (dNat β) := (inferInstance : IsIso (dNatIso (asIso β)).hom)
def frobeniusArrow (K : D Λ X) : DerivedArrowOver Fr 0 K K := DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl (inv ((dNat β).app K) ≫ (derivedPullbackIdIso Λ X).hom.app K))
theorem frobeniusArrow_act (hβ : ∀ N, β.app ((cst Λ X).obj N) ≫ (constantSheafPullbackIso Λ Fr).hom.app N = (constantSheafPullbackIso Λ (𝟙 X)).hom.app N)
    (K : D Λ X) (n : ℤ) (c : EtaleHypercohomology K n) : (frobeniusArrow Fr β K).act c n = c := by
  have hb := (DerivedArrowOver.cst_isCartesianOfDegree (f := Fr) (ModuleCat.of Λ Λ)).bij (𝟙 X) Fr (Category.id_comp _) n n (add_zero n) K
  apply hb.1
  show ((frobeniusArrow Fr β K).act c n).comp (DerivedArrowOver.u Fr) Fr n _ _ = c.comp (DerivedArrowOver.u Fr) Fr n _ _
  rw [DerivedArrowOver.act_comp_u (frobeniusArrow Fr β K) c (zero_add n)]
  obtain ⟨c₀, rfl⟩ : ∃ c₀, DerivedArrowOver.ofD c₀ = c :=
    ⟨(ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).inv.app _)).comp c.hom (add_zero n), by
      show (ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app _)).comp
        ((ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).inv.app _)).comp c.hom (add_zero n)) (add_zero n) = c
      rw [ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp, Iso.hom_inv_id_app_assoc]
      rfl⟩
  have H : (c₀.map (derivedEtalePullback Λ (𝟙 X))).comp (ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app K)) (zero_add n) =
      (ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app (done Λ X))).comp c₀ (add_zero n) := by
    have := DerivedArrowOver.comp_ofD_hom (DerivedArrowOver.id K) c₀ (zero_add n)
    rw [DerivedArrowOver.id_comp] at this
    have hid : (DerivedArrowOver.id K).hom = ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app K) := by
      show (ShiftedHom.mk₀ 0 rfl _).comp (ShiftedHom.mk₀ 0 rfl (𝟙 _)) (add_zero 0) = _
      rw [ShiftedHom.mk₀_comp_mk₀]
      exact congrArg _ (Category.comp_id _)
    rw [hid] at this
    exact this.symm
  have e : ((frobeniusArrow Fr β K).comp (DerivedArrowOver.ofD c₀) Fr n).hom = ((DerivedArrowOver.ofD c₀).comp (DerivedArrowOver.u Fr) Fr n).hom := by
    rw [DerivedArrowOver.comp_ofD_hom _ c₀ (zero_add n), DerivedArrowOver.ofD_comp_hom c₀ _ (add_zero n)]
    have i1 : IsIso (((pb Λ Fr).mapDerivedCategorySingleFunctor 0).hom.app (one Λ X) ≫
        (singleTerm₂ Λ X).map ((constantSheafPullbackIso Λ Fr).hom.app (ModuleCat.of Λ Λ))) := inferInstance
    have i2 : IsIso ((derivedPullbackIdIso Λ X).hom.app (done Λ X)) := inferInstance
    exact shift_swap (dNat β) c₀ ((derivedPullbackIdIso Λ X).hom.app K) ((derivedPullbackIdIso Λ X).hom.app (done Λ X))
      (inv ((dNat β).app K) ≫ (derivedPullbackIdIso Λ X).hom.app K)
      (((pb Λ Fr).mapDerivedCategorySingleFunctor 0).hom.app (one Λ X) ≫
        (singleTerm₂ Λ X).map ((constantSheafPullbackIso Λ Fr).hom.app (ModuleCat.of Λ Λ)))
      H (by simp) (relativeFrobenius_single_constantSheaf Fr β hβ _)
  exact e
end FrobeniusArrowDerived
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace FrobeniusNatTransEtale
open RelativeFrobeniusEtaleIso FrobeniusArrowDerived
variable (Λ : Type) [CommRing Λ] {X : SmallScheme₂} {p : ℕ}
theorem natCast_etale_eq_zero (h : (p : Γ(X, ⊤)) = 0) (V : X.Etale) : (p : Γ(V.left, ⊤)) = 0 := by
  simpa using congrArg (eh V).appTop.hom h
variable (r : ℕ) (hp : p.Prime) (h : (p : Γ(X, ⊤)) = 0)
theorem frobNat {V W : X.Etale} (a : V ⟶ W) : frob V.left p r hp (natCast_etale_eq_zero h V) ≫ a.left =
    a.left ≫ frob W.left p r hp (natCast_etale_eq_zero h W) :=
  frob_sq _ _ _ (p ^ r) (frob_pt _ p r hp _) (frob_pt _ p r hp _) (frob_appLE _ p r hp _) (frob_appLE _ p r hp _)
theorem frobSq (V : X.Etale) : frob V.left p r hp (natCast_etale_eq_zero h V) ≫ eh V = eh V ≫ frob X p r hp h :=
  frob_sq _ _ _ (p ^ r) (frob_pt _ p r hp _) (frob_pt _ p r hp _) (frob_appLE _ p r hp _) (frob_appLE _ p r hp _)
def relativeFrobeniusSheafMap : pb Λ (𝟙 X) ⟶ pb Λ (frob X p r hp h) :=
  pullbackIdToPullbackFrobenius (frob X p r hp h) (fun V => frob V.left p r hp (natCast_etale_eq_zero h V)) (frobNat r hp h) (frobSq r hp h)
instance betaF_iso : IsIso (relativeFrobeniusSheafMap Λ r hp h) :=
  pullbackIdToPullbackFrobenius_iso _ _ (frobSq r hp h) (frobNat r hp h) Λ (universallyInjective_frob r hp h) (fun V => universallyInjective_frob r hp _) (fun V x => frob_pt _ p r hp _ x)
theorem relativeFrobeniusSheafMap_constant (N : ModuleCat.{0} Λ) : (relativeFrobeniusSheafMap Λ r hp h).app ((cst Λ X).obj N) ≫ (constantSheafPullbackIso Λ (frob X p r hp h)).hom.app N =
    (constantSheafPullbackIso Λ (𝟙 X)).hom.app N := pullbackIdToPullbackFrobenius_cst _ _ (frobNat r hp h) (frobSq r hp h) N
def schemeFrobeniusArrow (K : D Λ X) : DerivedArrowOver (frob X p r hp h) 0 K K := frobeniusArrow (frob X p r hp h) (relativeFrobeniusSheafMap Λ r hp h) K
theorem schemeFrobeniusArrow_act (K : D Λ X) (n : ℤ) (c : EtaleHypercohomology K n) : (schemeFrobeniusArrow Λ r hp h K).act c n = c :=
  frobeniusArrow_act _ _ (relativeFrobeniusSheafMap_constant Λ r hp h) K n c
end FrobeniusNatTransEtale
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Opposite
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace RelativePullbackConjugate
variable {X Y : SmallScheme₂} (g : Y ⟶ X) (FX : X ⟶ X) (FY : Y ⟶ Y) (G : Y ⟶ X) (hX : g ≫ FX = G) (hY : FY ≫ g = G)
  (ΦX : ∀ V : X.Etale, V.left ⟶ V.left) (ΦY : ∀ V : Y.Etale, V.left ⟶ V.left)
  (hNX : ∀ {V W : X.Etale} (a : V ⟶ W), ΦX V ≫ a.left = a.left ≫ ΦX W)
  (hSX : ∀ V : X.Etale, ΦX V ≫ eh V = eh V ≫ FX)
  (hNY : ∀ {V W : Y.Etale} (a : V ⟶ W), ΦY V ≫ a.left = a.left ≫ ΦY W)
  (hSY : ∀ V : Y.Etale, ΦY V ≫ eh V = eh V ≫ FY)
theorem relativeFrobenius_comp_etaleBaseChangeFst {Z : SmallScheme₂} (Fr : Z ⟶ Z) (Φ : ∀ V : Z.Etale, V.left ⟶ V.left)
    (hN : ∀ {V W : Z.Etale} (a : V ⟶ W), Φ V ≫ a.left = a.left ≫ Φ W) (hS : ∀ V : Z.Etale, Φ V ≫ eh V = eh V ≫ Fr)
    (V : Z.Etale) : ((relativeFrobeniusNatTrans Fr Φ hN hS).app V).left ≫ etaleBaseChangeFst Fr V = etaleBaseChangeFst (𝟙 Z) V ≫ Φ V := etaleRelativeFrobenius_fst Fr Φ hS V
theorem site_eq (hgΦ : ∀ V : X.Etale, ΦY ((bcE g).obj V) ≫ etaleBaseChangeFst g V = etaleBaseChangeFst g V ≫ ΦX V) (V : X.Etale) :
    (etaleBaseChangeCompIso g (𝟙 X) g (Category.comp_id g)).inv.app V ≫ (bcE g).map ((relativeFrobeniusNatTrans FX ΦX hNX hSX).app V) ≫
      (etaleBaseChangeCompIso g FX G hX).hom.app V =
    (etaleBaseChangeCompIso (𝟙 Y) g g (Category.id_comp g)).inv.app V ≫ (relativeFrobeniusNatTrans FY ΦY hNY hSY).app ((bcE g).obj V) ≫
      (etaleBaseChangeCompIso FY g G hY).hom.app V := by
  apply e_ext
  apply (etaleBaseChange_isPullback G V).hom_ext
  · simp only [e_comp_left, Category.assoc]
    rw [EtaleCohomologyTheory.etaleBaseChangeCompIso_hom_fst, etaleBaseChange_map_fst_assoc, EtaleCohomologyTheory.etaleBaseChangeCompIso_hom_fst, relativeFrobenius_comp_etaleBaseChangeFst,
      ← Category.assoc ((relativeFrobeniusNatTrans FY ΦY hNY hSY).app _).left, relativeFrobenius_comp_etaleBaseChangeFst, Category.assoc, hgΦ]
    have e1 := EtaleCohomologyTheory.etaleBaseChangeCompIso_inv_fst g (𝟙 X) g (Category.comp_id g) V
    have e2 := EtaleCohomologyTheory.etaleBaseChangeCompIso_inv_fst (𝟙 Y) g g (Category.id_comp g) V
    simp only [← Category.assoc] at e1 e2 ⊢
    rw [e1, e2]
  · exact (e_w _).trans (e_w _).symm
variable (Λ : Type) [CommRing Λ]
theorem push_eq (hgΦ : ∀ V : X.Etale, ΦY ((bcE g).obj V) ≫ etaleBaseChangeFst g V = etaleBaseChangeFst g V ≫ ΦX V) :
    (pushComp Λ g FX G hX).inv ≫ Functor.whiskerLeft (push Λ g) (relPush (Λ := Λ) FX ΦX hNX hSX) ≫
      (pushComp Λ g (𝟙 X) g (Category.comp_id g)).hom =
    (pushComp Λ FY g G hY).inv ≫ Functor.whiskerRight (relPush (Λ := Λ) FY ΦY hNY hSY) (push Λ g) ≫
      (pushComp Λ (𝟙 Y) g g (Category.id_comp g)).hom := by
  apply shNatExt
  intro H V
  have key := congrArg (fun m => H.obj.map m.op) (site_eq g FX FY G hX hY ΦX ΦY hNX hSX hNY hSY hgΦ V.unop)
  simp only [op_comp, Functor.map_comp] at key
  exact key
theorem conj_inv {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : L₂ ≅ L₁) (f : R₂ ≅ R₁) (h : conjugateEquiv adj₁ adj₂ e.hom = f.inv) :
    conjugateEquiv adj₂ adj₁ e.inv = f.hom := by
  have := conjugateEquiv_comp adj₁ adj₂ adj₁ e.hom e.inv
  rw [Iso.inv_hom_id, conjugateEquiv_id, h] at this
  rw [← Category.id_comp (conjugateEquiv adj₂ adj₁ e.inv), ← f.hom_inv_id, Category.assoc, this, Category.comp_id]
theorem pullbackIdToPullbackFrobenius_conj {Z : SmallScheme₂} (Fr : Z ⟶ Z) (Φ : ∀ V : Z.Etale, V.left ⟶ V.left)
    (hN : ∀ {V W : Z.Etale} (a : V ⟶ W), Φ V ≫ a.left = a.left ≫ Φ W) (hS : ∀ V : Z.Etale, Φ V ≫ eh V = eh V ≫ Fr) :
    conjugateEquiv (etalePullbackPushAdj Λ Fr) (etalePullbackPushAdj Λ (𝟙 Z)) (pullbackIdToPullbackFrobenius (Λ := Λ) Fr Φ hN hS) = relPush (Λ := Λ) Fr Φ hN hS := by
  unfold pullbackIdToPullbackFrobenius; exact Equiv.apply_symm_apply _ _
theorem pbComp_inv_comp_whiskerRight_frobenius (hgΦ : ∀ V : X.Etale, ΦY ((bcE g).obj V) ≫ etaleBaseChangeFst g V = etaleBaseChangeFst g V ≫ ΦX V) :
    (pbComp Λ g (𝟙 X) g (Category.comp_id g)).inv ≫ Functor.whiskerRight (pullbackIdToPullbackFrobenius (Λ := Λ) FX ΦX hNX hSX) (pb Λ g) ≫
      (pbComp Λ g FX G hX).hom =
    (pbComp Λ (𝟙 Y) g g (Category.id_comp g)).inv ≫ Functor.whiskerLeft (pb Λ g) (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY) ≫
      (pbComp Λ FY g G hY).hom := by
  apply (conjugateEquiv (etalePullbackPushAdj Λ G) (etalePullbackPushAdj Λ g)).injective
  rw [← Category.assoc, ← conjugateEquiv_comp _ ((etalePullbackPushAdj Λ FX).comp (etalePullbackPushAdj Λ g)),
    ← conjugateEquiv_comp _ ((etalePullbackPushAdj Λ (𝟙 X)).comp (etalePullbackPushAdj Λ g)), conj_pbComp, conjugateEquiv_whiskerRight,
    pullbackIdToPullbackFrobenius_conj, conj_inv _ _ _ _ (conj_pbComp Λ g (𝟙 X) g (Category.comp_id g))]
  conv_rhs => rw [← Category.assoc, ← conjugateEquiv_comp _ ((etalePullbackPushAdj Λ g).comp (etalePullbackPushAdj Λ FY)),
    ← conjugateEquiv_comp _ ((etalePullbackPushAdj Λ g).comp (etalePullbackPushAdj Λ (𝟙 Y))), conj_pbComp, conjugateEquiv_whiskerLeft,
    pullbackIdToPullbackFrobenius_conj, conj_inv _ _ _ _ (conj_pbComp Λ (𝟙 Y) g g (Category.id_comp g))]
  have := push_eq g FX FY G hX hY ΦX ΦY hNX hSX hNY hSY Λ hgΦ
  exact this
end RelativePullbackConjugate
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace DerivedCompNaturality
open EtaleCohomologyTheory
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
theorem dComp_naturality_left {F F' : A ⥤ B} {G : B ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ F') :
    Functor.whiskerRight (dNat τ) G.mapDerivedCategory ≫ (dComp F' G).hom =
      (dComp F G).hom ≫ dNat (Functor.whiskerRight τ G) := by
  refine Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K => ?_
  have h1 := congr_app (whiskerLeft_derivedComp F G) K
  have h1' := congr_app (whiskerLeft_derivedComp F' G) K
  have e0 : (mapHomologicalComplexCompHom F G).app K = 𝟙 _ := by ext; simp [mapHomologicalComplexCompHom]
  have e0' : (mapHomologicalComplexCompHom F' G).app K = 𝟙 _ := by ext; simp [mapHomologicalComplexCompHom]
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, e0, e0', Category.id_comp] at h1 h1'
  have hc : (G.mapHomologicalComplex (ComplexShape.up ℤ)).map ((NatTrans.mapHomologicalComplex τ _).app K) =
      (NatTrans.mapHomologicalComplex (Functor.whiskerRight τ G) _).app K := by
    ext n; simp
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, h1, h1', dNat_app_Q, CategoryTheory.Functor.map_comp,
    Category.assoc]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← CategoryTheory.Functor.map_comp_assoc G.mapDerivedCategory (F'.mapDerivedCategoryFactors.inv.app K),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
    Functor.mapDerivedCategoryFactors_hom_naturality_assoc, hc]
theorem dComp_naturality_right {F : A ⥤ B} {G G' : B ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G'] (σ : G ⟶ G') :
    Functor.whiskerLeft F.mapDerivedCategory (dNat σ) ≫ (dComp F G').hom =
      (dComp F G).hom ≫ dNat (Functor.whiskerLeft F σ) := by
  refine Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K => ?_
  have h1 := congr_app (whiskerLeft_derivedComp F G) K
  have h1' := congr_app (whiskerLeft_derivedComp F G') K
  have e0 : (mapHomologicalComplexCompHom F G).app K = 𝟙 _ := by ext; simp [mapHomologicalComplexCompHom]
  have e0' : (mapHomologicalComplexCompHom F G').app K = 𝟙 _ := by ext; simp [mapHomologicalComplexCompHom]
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, e0, e0', Category.id_comp] at h1 h1'
  have n1 := (dNat σ).naturality (F.mapDerivedCategoryFactors.hom.app K)
  have hc : (NatTrans.mapHomologicalComplex σ _).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      (NatTrans.mapHomologicalComplex (Functor.whiskerLeft F σ) _).app K := by
    ext n; simp
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, h1, h1', dNat_app_Q, Category.assoc]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Category.assoc]
  erw [← n1]
  simp only [Functor.comp_obj, dNat_app_Q, Category.assoc, Iso.inv_hom_id_app_assoc, hc]
end DerivedCompNaturality
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Opposite
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace DerivedPullbackIdentity
open RelativePullbackConjugate DerivedCompNaturality
variable {X Y : SmallScheme₂} (g : Y ⟶ X) (FX : X ⟶ X) (FY : Y ⟶ Y) (G : Y ⟶ X) (hX : g ≫ FX = G) (hY : FY ≫ g = G)
  (ΦX : ∀ V : X.Etale, V.left ⟶ V.left) (ΦY : ∀ V : Y.Etale, V.left ⟶ V.left)
  (hNX : ∀ {V W : X.Etale} (a : V ⟶ W), ΦX V ≫ a.left = a.left ≫ ΦX W)
  (hSX : ∀ V : X.Etale, ΦX V ≫ eh V = eh V ≫ FX)
  (hNY : ∀ {V W : Y.Etale} (a : V ⟶ W), ΦY V ≫ a.left = a.left ≫ ΦY W)
  (hSY : ∀ V : Y.Etale, ΦY V ≫ eh V = eh V ≫ FY) (Λ : Type) [CommRing Λ]
theorem derivedPullbackCompIso_inv_comp_frobenius (hgΦ : ∀ V : X.Etale, ΦY ((bcE g).obj V) ≫ etaleBaseChangeFst g V = etaleBaseChangeFst g V ≫ ΦX V) :
    (derivedPullbackCompIso Λ g (𝟙 X) g (Category.comp_id g)).inv ≫
        Functor.whiskerRight (dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FX ΦX hNX hSX)) (derivedEtalePullback Λ g) ≫ (derivedPullbackCompIso Λ g FX G hX).hom =
      (derivedPullbackCompIso Λ (𝟙 Y) g g (Category.id_comp g)).inv ≫
        Functor.whiskerLeft (derivedEtalePullback Λ g) (dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY)) ≫ (derivedPullbackCompIso Λ FY g G hY).hom := by
  have L : (derivedPullbackCompIso Λ g (𝟙 X) g (Category.comp_id g)).inv ≫
        Functor.whiskerRight (dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FX ΦX hNX hSX)) (derivedEtalePullback Λ g) ≫ (derivedPullbackCompIso Λ g FX G hX).hom =
      dNat ((pbComp Λ g (𝟙 X) g (Category.comp_id g)).inv ≫
        Functor.whiskerRight (pullbackIdToPullbackFrobenius (Λ := Λ) FX ΦX hNX hSX) (pb Λ g) ≫ (pbComp Λ g FX G hX).hom) := by
    show (dNat (pbComp Λ g (𝟙 X) g _).inv ≫ (dComp _ _).inv) ≫
        Functor.whiskerRight (dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FX ΦX hNX hSX)) (derivedEtalePullback Λ g) ≫
        ((dComp _ _).hom ≫ dNat (pbComp Λ g FX G hX).hom) = _
    rw [← Category.assoc (Functor.whiskerRight _ _), dComp_naturality_left]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, dNat_comp]
  have R : (derivedPullbackCompIso Λ (𝟙 Y) g g (Category.id_comp g)).inv ≫
        Functor.whiskerLeft (derivedEtalePullback Λ g) (dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY)) ≫ (derivedPullbackCompIso Λ FY g G hY).hom =
      dNat ((pbComp Λ (𝟙 Y) g g (Category.id_comp g)).inv ≫
        Functor.whiskerLeft (pb Λ g) (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY) ≫ (pbComp Λ FY g G hY).hom) := by
    show (dNat (pbComp Λ (𝟙 Y) g g _).inv ≫ (dComp _ _).inv) ≫
        Functor.whiskerLeft (derivedEtalePullback Λ g) (dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY)) ≫
        ((dComp _ _).hom ≫ dNat (pbComp Λ FY g G hY).hom) = _
    rw [← Category.assoc (Functor.whiskerLeft _ _), dComp_naturality_right]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, dNat_comp]
  rw [L, R, pbComp_inv_comp_whiskerRight_frobenius g FX FY G hX hY ΦX ΦY hNX hSX hNY hSY Λ hgΦ]
end DerivedPullbackIdentity
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Opposite
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace FrobeniusArrowComposition
open FrobeniusArrowDerived DerivedPullbackIdentity
variable {X Y : SmallScheme₂} (g : Y ⟶ X) (FX : X ⟶ X) (FY : Y ⟶ Y) (G : Y ⟶ X) (hX : g ≫ FX = G) (hY : FY ≫ g = G)
  (ΦX : ∀ V : X.Etale, V.left ⟶ V.left) (ΦY : ∀ V : Y.Etale, V.left ⟶ V.left)
  (hNX : ∀ {V W : X.Etale} (a : V ⟶ W), ΦX V ≫ a.left = a.left ≫ ΦX W)
  (hSX : ∀ V : X.Etale, ΦX V ≫ eh V = eh V ≫ FX)
  (hNY : ∀ {V W : Y.Etale} (a : V ⟶ W), ΦY V ≫ a.left = a.left ≫ ΦY W)
  (hSY : ∀ V : Y.Etale, ΦY V ≫ eh V = eh V ≫ FY) {Λ : Type} [CommRing Λ]
  [IsIso (pullbackIdToPullbackFrobenius (Λ := Λ) FX ΦX hNX hSX)] [IsIso (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY)]
theorem key_app (hgΦ : ∀ V : X.Etale, ΦY ((bcE g).obj V) ≫ etaleBaseChangeFst g V = etaleBaseChangeFst g V ≫ ΦX V) (K : D Λ X) :
    (derivedPullbackCompIso Λ g FX G hX).inv.app K ≫ (derivedEtalePullback Λ g).map (inv ((dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FX ΦX hNX hSX)).app K) ≫
      (derivedPullbackIdIso Λ X).hom.app K) =
    (derivedPullbackCompIso Λ FY g G hY).inv.app K ≫ inv ((dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY)).app ((derivedEtalePullback Λ g).obj K)) ≫
      (derivedPullbackIdIso Λ Y).hom.app ((derivedEtalePullback Λ g).obj K) := by
  have h := congr_app (derivedPullbackCompIso_inv_comp_frobenius g FX FY G hX hY ΦX ΦY hNX hSX hNY hSY Λ hgΦ) K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
  rw [Functor.map_comp, Functor.map_inv, ← derivedPullbackCompIso_id_right_app (Λ := Λ) g (Category.comp_id g),
    ← derivedPullbackCompIso_id_left_app (Λ := Λ) g (Category.id_comp g)]
  rw [← cancel_epi ((derivedPullbackCompIso Λ (𝟙 Y) g g (Category.id_comp g)).inv.app K ≫
      (dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY)).app ((derivedEtalePullback Λ g).obj K) ≫ (derivedPullbackCompIso Λ FY g G hY).hom.app K)]
  conv_lhs => rw [← h]
  simp
theorem exists_shiftedHom_eq_mk_zero {Z : SmallScheme₂} {P Q : D Λ Z} (x : ShiftedHom P Q (0 : ℤ)) :
    ∃ x₀ : P ⟶ Q, x = ShiftedHom.mk₀ 0 rfl x₀ :=
  ⟨x ≫ (shiftFunctorZero (D Λ Z) ℤ).hom.app Q, by simp [ShiftedHom.mk₀, shiftFunctorZero']⟩
theorem comp_frobeniusArrow (hgΦ : ∀ V : X.Etale, ΦY ((bcE g).obj V) ≫ etaleBaseChangeFst g V = etaleBaseChangeFst g V ≫ ΦX V) {J : D Λ Y} {K : D Λ X}
    (e : DerivedArrowOver g 0 J K) :
    e.comp (frobeniusArrow FX (pullbackIdToPullbackFrobenius (Λ := Λ) FX ΦX hNX hSX) K) G 0 hX =
      (frobeniusArrow FY (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY) J).comp e G 0 hY := by
  obtain ⟨e₀, he⟩ := exists_shiftedHom_eq_mk_zero e.hom
  have n1 := (dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY)).naturality e₀
  have n2 := (derivedPullbackIdIso Λ Y).hom.naturality e₀
  show DerivedArrowOver.mk _ = DerivedArrowOver.mk _
  simp only [DerivedArrowOver.hom, frobeniusArrow, DerivedArrowOver.mk] at he ⊢
  rw [he, ShiftedHom.map_mk₀, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀,
    ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀]
  congr 1
  have ka := key_app g FX FY G hX hY ΦX ΦY hNX hSX hNY hSY hgΦ K
  rw [← Category.assoc, ka]
  have n1' : (derivedEtalePullback Λ FY).map e₀ ≫ inv ((dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY)).app J) =
      inv ((dNat (pullbackIdToPullbackFrobenius (Λ := Λ) FY ΦY hNY hSY)).app ((derivedEtalePullback Λ g).obj K)) ≫ (derivedEtalePullback Λ (𝟙 Y)).map e₀ := by
    rw [IsIso.eq_inv_comp, ← Category.assoc]
    erw [← n1]
    simp
  simp only [Category.assoc]
  rw [← Category.assoc ((derivedEtalePullback Λ FY).map e₀), n1', Category.assoc, n2]
  rfl
end FrobeniusArrowComposition
end EichlerShimuraIwahori
end
end
section
open Polynomial TensorProduct
noncomputable section
namespace EichlerShimuraIwahori.IntertwiningBaseChange
variable {F : Type} [Field F] {V₁ V₂ : Type} [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]

def Intertwines₂ (Φ : V₁ →ₗ[F] V₂) (A : Module.End F V₁) (B : Module.End F V₂) : Prop := ∀ y, Φ (A y) = B (Φ y)

variable {Φ : V₁ →ₗ[F] V₂}

theorem Intertwines₂.one : Intertwines₂ Φ 1 1 := fun _ => rfl
theorem Intertwines₂.mul {A A' : Module.End F V₁} {B B' : Module.End F V₂} (h : Intertwines₂ Φ A B) (h' : Intertwines₂ Φ A' B') :
    Intertwines₂ Φ (A * A') (B * B') := fun y => by rw [Module.End.mul_apply, h, h']; rfl
theorem Intertwines₂.add {A A' : Module.End F V₁} {B B' : Module.End F V₂} (h : Intertwines₂ Φ A B) (h' : Intertwines₂ Φ A' B') :
    Intertwines₂ Φ (A + A') (B + B') := fun y => by rw [LinearMap.add_apply, map_add, h, h']; rfl
theorem Intertwines₂.sub {A A' : Module.End F V₁} {B B' : Module.End F V₂} (h : Intertwines₂ Φ A B) (h' : Intertwines₂ Φ A' B') :
    Intertwines₂ Φ (A - A') (B - B') := fun y => by rw [LinearMap.sub_apply, map_sub, h, h']; rfl
theorem Intertwines₂.smul (a : F) {A : Module.End F V₁} {B : Module.End F V₂} (h : Intertwines₂ Φ A B) :
    Intertwines₂ Φ (a • A) (a • B) := fun y => by rw [LinearMap.smul_apply, map_smul, h]; rfl
theorem Intertwines₂.pow {A : Module.End F V₁} {B : Module.End F V₂} (h : Intertwines₂ Φ A B) (n : ℕ) :
    Intertwines₂ Φ (A ^ n) (B ^ n) := by
  induction n with
  | zero => exact Intertwines₂.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem Intertwines₂.list {α : Type} (L : List α) (A : α → Module.End F V₁) (B : α → Module.End F V₂)
    (h : ∀ a ∈ L, Intertwines₂ Φ (A a) (B a)) : Intertwines₂ Φ (L.map A).prod (L.map B).prod := by
  induction L with
  | nil => exact Intertwines₂.one
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h a List.mem_cons_self).mul (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
theorem Intertwines₂.aeval {A : Module.End F V₁} {B : Module.End F V₂} (h : Intertwines₂ Φ A B) (Q : F[X]) :
    Intertwines₂ Φ (aeval A Q) (aeval B Q) := by
  induction Q using Polynomial.induction_on with
  | C a => intro y; rw [aeval_C, aeval_C, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval A) (C a * X ^ n) X, map_mul (Polynomial.aeval B) (C a * X ^ n) X,
      aeval_X, aeval_X]
    exact ih.mul h

def bcR (R A M : Type) [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] :
    Module.End R M →+* Module.End A (A ⊗[R] M) where
  toFun f := f.baseChange A
  map_one' := by
    show (LinearMap.id : M →ₗ[R] M).baseChange A = (LinearMap.id : A ⊗[R] M →ₗ[A] A ⊗[R] M)
    exact LinearMap.baseChange_id
  map_mul' f g := by
    show (f ∘ₗ g).baseChange A = f.baseChange A ∘ₗ g.baseChange A
    exact LinearMap.baseChange_comp (A := A) g f
  map_zero' := by
    show (0 : M →ₗ[R] M).baseChange A = (0 : A ⊗[R] M →ₗ[A] A ⊗[R] M)
    exact LinearMap.baseChange_zero
  map_add' f g := by
    show (f + g).baseChange A = f.baseChange A + g.baseChange A
    exact LinearMap.baseChange_add (A := A) f g

theorem bcR_eq_baseChange (R A M : Type) [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    (f : Module.End R M) : bcR R A M f = f.baseChange A := rfl
end EichlerShimuraIwahori.IntertwiningBaseChange
end
end
