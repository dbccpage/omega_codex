import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.NeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingPullback

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange law homAsPoint specAlongRingHom)

namespace WeilPairingValueSpecialise

theorem value_of_iso {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (.of k)) (L : RelativeGroupLaw k f) {𝓛 𝓜 : A.Modules} (j : 𝓜 ≅ 𝓛)
    (n : ℕ) (x y : RiemannForm.Pt f) (c : k) (h : RiemannForm.IsLevelPairingValue f L 𝓛 n x y c) :
    RiemannForm.IsLevelPairingValue f L 𝓜 n x y c := by
  obtain ⟨hx, β, hβ⟩ := h
  exact ⟨hx, _,
    FermatProofs.S_AlgebraicGeometry_RiemannForm_isLevelPairingValue_of_isLevelPairingValue_pushPt_of_iso_pullback.LevelAdjoint29.isConstScalar_sig_conj
      f hx β ((Scheme.Modules.pullback _).mapIso j) j hβ⟩

theorem exists_cancel {R S U : Type} [CommRing R] [CommRing S] [CommRing U] {f : R →+* S} (h : S →+* U) {X : Over (Spec (.of R))} [GrpObj X]
    {Y : Over (Spec (.of S))} [GrpObj Y] {Z : Over (Spec (.of U))} [GrpObj Z] {p : Y.left ⟶ X.left} {q : Z.left ⟶ X.left}
    (hp : IsBaseChange f X Y p) (hq : IsBaseChange (h.comp f) X Z q) : ∃ r : Z.left ⟶ Y.left, r ≫ p = q ∧ IsBaseChange h Y Z r := by
  have hs : sp (h.comp f) = sp h ≫ sp f := Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom h)
  have hw : q ≫ X.hom = (Z.hom ≫ sp h) ≫ sp f := by rw [hq.isPullback.w, Category.assoc, ← hs]
  have r1 := hp.isPullback.lift_fst q _ hw
  have r2 := hp.isPullback.lift_snd q _ hw
  generalize hp.isPullback.lift q _ hw = r at r1 r2
  refine ⟨r, r1, IsPullback.of_right (by rw [r1, ← hs]; exact hq.isPullback) r2 hp.isPullback, fun T x y x' y' hx hy => ?_⟩
  refine hp.isPullback.hom_ext ?_ ((Over.w (x' * y')).trans (by rw [Category.assoc, r2, Over.w_assoc]; rfl))
  have key : ∀ z : T.left ⟶ Z.left, 𝟙 T.left ≫ z ≫ q = (z ≫ r) ≫ p := fun z => by rw [Category.id_comp, Category.assoc, r1]
  have e1 := hp.mul_left (Over.mk (T.hom ≫ sp h)) (Over.mk (T.hom ≫ sp (h.comp f))) (𝟙 T.left)
    (by change 𝟙 _ ≫ T.hom ≫ _ = (T.hom ≫ _) ≫ _; rw [Category.id_comp, hs, Category.assoc]) x' y' (hq.down x) (hq.down y)
    ((key x.left).trans (congrArg (· ≫ p) hx.symm)) ((key y.left).trans (congrArg (· ≫ p) hy.symm))
  have e2 := hq.mul T x y (hq.down x) (hq.down y) rfl rfl
  exact e1.symm.trans ((congrArg (𝟙 T.left ≫ ·) e2).trans (key _))

end WeilPairingValueSpecialise

open WeilPairingValueSpecialise in
theorem wp (h₁ : LPairExists) (h₂ : LPairBase) : WeilPairingValuePasses := by
  intro R O _ _ _ _ 𝒳 𝓛 φ n x y _ h𝓛 hx hy
  obtain ⟨𝒜, p, hp⟩ := MainClauses.AbelianCuspForms.PModel.exists_baseChange φ 𝒳
  obtain ⟨e, he⟩ := hp.points (Over.mk (𝟙 (Spec (.of O)))) (sp φ) (Category.id_comp _).symm
  have tors : ∀ z : specAlongRingHom φ ⟶ 𝒳.X, z ^ n = 1 → (law 𝒜.X).nsmul _ n (homAsPoint (e.symm z)) = (law 𝒜.X).one _ := fun z hz =>
    (MainClauses.AbelianCuspForms.toPt_pow (e.symm z) n).symm.trans (congrArg homAsPoint (((map_pow e.symm z n).symm.trans (congrArg e.symm hz)).trans (map_one e.symm)))
  obtain ⟨c, hc⟩ := h₁ O 𝒜 _ n (homAsPoint (e.symm x)) (homAsPoint (e.symm y)) (MainClauses.AbelianCuspForms.PModel.isCommMonObj 𝒜) (h𝓛.pullback p) (tors x hx) (tors y hy)
  refine ⟨c, fun k _ h ψ F x' y' hψ hx' hy' => ?_⟩
  subst hψ
  obtain ⟨r, hr, hb⟩ := exists_cancel h hp F.isBase
  have lift : ∀ (z : specAlongRingHom φ ⟶ 𝒳.X) (z' : F.B.Pt), F.pt z' = sp h ≫ z.left → z'.left ≫ r = sp h ≫ (e.symm z).left := fun z z' hz => by
    have e1 : z.left = (e.symm z).left ≫ p := (congrArg (·.left) (e.apply_symm_apply z)).symm.trans (he _)
    have e2 : z'.left ≫ F.B.X.hom = 𝟙 _ := (Over.w z').trans RiemannForm.specMap_algebraMap_self
    have e3 : (e.symm z).left ≫ 𝒜.X.hom = 𝟙 _ := Over.w _
    refine hp.isPullback.hom_ext ?_ ?_
    · exact ((Category.assoc _ _ _).trans (congrArg (z'.left ≫ ·) hr)).trans (hz.trans ((congrArg (sp h ≫ ·) e1).trans (Category.assoc _ _ _).symm))
    · exact (((Category.assoc _ _ _).trans (congrArg (z'.left ≫ ·) hb.isPullback.w)).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ sp h) e2)).trans (Category.id_comp _))).trans
        (((Category.assoc _ _ _).trans (congrArg (sp h ≫ ·) e3)).trans (Category.comp_id _)).symm
  have hv := h₂ O k 𝒜 _ n _ _ c h ⟨F.B, r, hb⟩ x' y' (h𝓛.pullback p) hc (lift x x' hx') (lift y y' hy')
  exact value_of_iso _ _ ((Scheme.Modules.pullbackComp r p).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr hr).app 𝓛).symm n _ _ _ hv

end AbelianMotives.ClassicalResults₂.VersalFamily
