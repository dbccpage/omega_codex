import Gln.Results.Clauses.AbelianVarieties.Statements.SubgroupSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianCommutativity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianExtensionFromGenericFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianAbelianSchemeFinitelyGeneratedModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverLocalRing

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField Filter NeronModelInfra GoodReductionJacobian

namespace PModel

theorem eventually_mem {K : Type} [Field K] [NumberField K] (x : K) : ∀ᶠ v : Place K in cofinite, x ∈ ringAt v := by
  rw [Filter.eventually_cofinite]
  refine (IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 K) x).subset fun v hv => ?_
  exact not_le.1 fun h => hv ((Valuation.mem_valuationSubring_iff _ _).2 h)

theorem eventually_le {K : Type} [Field K] [NumberField K] (T : Subalgebra ℤ K) (hT : T.FG) : ∀ᶠ v : Place K in cofinite, ∀ x ∈ T, x ∈ ringAt v := by
  obtain ⟨S, rfl⟩ := hT
  filter_upwards [(Filter.eventually_all_finset S).2 fun x _ => eventually_mem x] with v hv x hx
  exact Algebra.adjoin_le (S := subalgebraOfSubring (ringAt v).toSubring) (fun y hy => hv y hy) hx

theorem isDiscreteValuationRing {K : Type} [Field K] [NumberField K] (v : Place K) : IsDiscreteValuationRing (ringAt v) :=
  Valuation.valuationSubring_isDiscreteValuationRing _

theorem exists_cancel {R S U : Type} [CommRing R] [CommRing S] [CommRing U] {f : R →+* S} (h : S →+* U) {X : Over (Spec (.of R))} [GrpObj X] {Y : Over (Spec (.of S))} [GrpObj Y]
    {Z : Over (Spec (.of U))} [GrpObj Z] {p : Y.left ⟶ X.left} {q : Z.left ⟶ X.left} (hp : IsBaseChange f X Y p) (hq : IsBaseChange (h.comp f) X Z q) :
    ∃ r : Z.left ⟶ Y.left, IsBaseChange h Y Z r := by
  have hs : Spec.map (CommRingCat.ofHom (h.comp f)) = Spec.map (CommRingCat.ofHom h) ≫ Spec.map (CommRingCat.ofHom f) := by
    rw [← Spec.map_comp]; rfl
  have hw : q ≫ X.hom = (Z.hom ≫ Spec.map (CommRingCat.ofHom h)) ≫ Spec.map (CommRingCat.ofHom f) := by rw [hq.isPullback.w, hs, Category.assoc]
  have r1 := hp.isPullback.lift_fst q _ hw
  have r2 := hp.isPullback.lift_snd q _ hw
  generalize hp.isPullback.lift q _ hw = r at r1 r2
  refine ⟨r, IsPullback.of_right (by rw [r1, ← hs]; exact hq.isPullback) r2 hp.isPullback, fun T x y x' y' hx hy => ?_⟩
  refine hp.isPullback.hom_ext ?_ ((Over.w (x' * y')).trans (by rw [Category.assoc, r2, Over.w_assoc]; rfl))
  let d : (T ⟶ Z) → (Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom (h.comp f))) ⟶ X) := fun z => Over.homMk (z.left ≫ q) (by
    change (z.left ≫ q) ≫ X.hom = T.hom ≫ _
    rw [Category.assoc, hq.isPullback.w, Over.w_assoc])
  let w : Over.mk ((Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom h))).hom ≫ Spec.map (CommRingCat.ofHom f)) ⟶ Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom (h.comp f))) :=
    Over.homMk (𝟙 T.left) (by
      change 𝟙 T.left ≫ T.hom ≫ _ = (T.hom ≫ _) ≫ _
      rw [Category.id_comp, hs, Category.assoc])
  have key : ∀ (z : T ⟶ Z) (z' : Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom h)) ⟶ Y), z'.left = z.left ≫ r → (w ≫ d z).left = z'.left ≫ p := fun z z' e => by
    rw [e]
    change 𝟙 T.left ≫ z.left ≫ q = (z.left ≫ r) ≫ p
    rw [Category.id_comp, Category.assoc, r1]
  have e1 := hp.mul _ x' y' _ _ (key x x' hx) (key y y' hy)
  have e2 := hq.mul T x y (d x) (d y) rfl rfl
  rw [← MonObj.comp_mul] at e1
  refine e1.symm.trans ((Category.id_comp _).trans (e2.trans ?_))
  rw [Category.assoc, r1]

theorem extension_transport (hb : St_base_hom) {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {X : Over (Spec (.of R))} [GrpObj X] {Y Z : Over (Spec (.of S))} [GrpObj Y] [GrpObj Z]
    {p : Y.left ⟶ X.left} {q : Z.left ⟶ X.left} (hp : IsBaseChange f X Y p) (hq : IsBaseChange f X Z q)
    (H : ∀ ψ : Y ⟶ Y, IsMonHom ψ → ∃! Φ : X ⟶ X, IsMonHom Φ ∧ ψ.left ≫ p = p ≫ Φ.left) (φ : Z ⟶ Z) (hφ : IsMonHom φ) :
    ∃! Φ : X ⟶ X, IsMonHom Φ ∧ φ.left ≫ q = q ≫ Φ.left := by
  obtain ⟨-, a1, a2⟩ := hb R S f X X Y Z p q hp hq
  obtain ⟨-, b1, b2⟩ := hb R S f X X Z Y q p hq hp
  obtain ⟨a, ha, -⟩ := a1 (𝟙 X)
  obtain ⟨b, hb', -⟩ := b1 (𝟙 X)
  have := (a2 _ a ha).1 inferInstance
  have := (b2 _ b hb').1 inferInstance
  have ha : a.left ≫ q = p := ha.trans (Category.comp_id _)
  have hb' : b.left ≫ p = q := hb'.trans (Category.comp_id _)
  have hba : b.left ≫ a.left = 𝟙 _ := hq.isPullback.hom_ext (by rw [Category.assoc, ha, hb', Category.id_comp]) (by rw [Category.assoc, Over.w, Over.w, Category.id_comp])
  have key : ∀ Φ : X ⟶ X, (a ≫ φ ≫ b).left ≫ p = p ≫ Φ.left ↔ φ.left ≫ q = q ≫ Φ.left := fun Φ => by
    have e : (a ≫ φ ≫ b).left ≫ p = a.left ≫ φ.left ≫ q := by
      change (a.left ≫ φ.left ≫ b.left) ≫ p = _
      simp only [Category.assoc, hb']
    rw [e]
    refine ⟨fun e' => ?_, fun e' => by rw [e', ← Category.assoc, ha]⟩
    have := congrArg (b.left ≫ ·) e'
    simpa only [← Category.assoc, hba, hb', Category.id_comp] using this
  simpa only [key] using H (a ≫ φ ≫ b) inferInstance

theorem isBaseChange_law {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (X : Over (Spec (.of R))) [GrpObj X] :
    @IsBaseChange R S _ _ f X _ (Over.mk (RelativeGroupLaw.baseChangeStr (Spec.map (CommRingCat.ofHom f)) X.hom))
      ((law X).baseChange (Spec.map (CommRingCat.ofHom f))).grpObjOverMk (pullback.fst X.hom (Spec.map (CommRingCat.ofHom f))) := by
  let _ := ((law X).baseChange (Spec.map (CommRingCat.ofHom f))).grpObjOverMk
  refine ⟨IsPullback.of_hasPullback _ _, fun T x y x' y' hx hy => ?_⟩
  have e1 := ((law X).baseChange (Spec.map (CommRingCat.ofHom f))).overHomEquivSchemeHomOver_mul T x y
  have e2 := (law X).baseChangePointToBase_mul (Spec.map (CommRingCat.ofHom f)) T.hom (overHomEquivSchemeHomOver T _ x) (overHomEquivSchemeHomOver T _ y)
  have ex : RelativeGroupLaw.baseChangePointToBase (Spec.map (CommRingCat.ofHom f)) (overHomEquivSchemeHomOver T _ x) = homAsPoint x' := Subtype.ext hx.symm
  have ey : RelativeGroupLaw.baseChangePointToBase (Spec.map (CommRingCat.ofHom f)) (overHomEquivSchemeHomOver T _ y) = homAsPoint y' := Subtype.ext hy.symm
  rw [ex, ey] at e2
  exact (congrArg Subtype.val (toPt_mul x' y')).trans ((congrArg Subtype.val e2).symm.trans
    (congrArg (fun z => z.1 ≫ pullback.fst X.hom (Spec.map (CommRingCat.ofHom f))) e1).symm)

theorem isCommMonObj {R : Type} [CommRing R] (𝒜 : AbelianScheme R) : IsCommMonObj 𝒜.X :=
  @isCommMonObj_of_relativeGroupLawOfGrpObj_comm R _ _ 𝒜.X.hom 𝒜.grp fun t x y => (bundle_of 𝒜.X).isCommutative (law 𝒜.X) t x y

theorem existsUnique_extension (hb : St_base_hom) {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (𝒜 : AbelianScheme R)
    {Z : Over (Spec (.of K))} [GrpObj Z] {q : Z.left ⟶ 𝒜.X.left} (hq : IsBaseChange (algebraMap R K) 𝒜.X Z q) (φ : Z ⟶ Z) (hφ : IsMonHom φ) :
    ∃! Φ : 𝒜.X ⟶ 𝒜.X, IsMonHom Φ ∧ φ.left ≫ q = q ≫ Φ.left := by
  let _ := ((law 𝒜.X).baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).grpObjOverMk
  refine extension_transport hb (isBaseChange_law (algebraMap R K) 𝒜.X) hq (fun ψ hψ => ?_) φ hφ
  have hψ' : Additive' (law _) (law _) (homAsPoint ψ) := ((law_spec K _).2.2 _ ψ).1 hψ
  have hl := law_grpObjOverMk ((law 𝒜.X).baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  have hψ'' : Additive' ((law 𝒜.X).baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((law 𝒜.X).baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (homAsPoint ψ) := by
    rw [← hl]
    exact hψ'
  obtain ⟨Φ, ⟨h1, h2⟩, h3⟩ := (bundle_of 𝒜.X).existsUnique_extension_hom_of_genericFibre R K (law 𝒜.X) (law 𝒜.X) (homAsPoint ψ) fun s x y => hψ'' s x y
  obtain ⟨Φ, rfl⟩ := toPt_surjective Φ
  refine ⟨Φ, ⟨((law_spec R _).2.2 _ Φ).2 fun s x y => h2 s x y, ?_⟩, fun Ψ hΨ => toPt_injective (h3 _ ⟨Subtype.ext (pullback.hom_ext ?_ ?_), fun s x y => ((law_spec R _).2.2 _ Ψ).1 hΨ.1 s x y⟩)⟩
  · exact (congrArg (fun z => z.1 ≫ pullback.fst 𝒜.X.hom (specGenericFibreInclusion R K)) h1).symm.trans (genericFibreRestrict_coe_comp_fst _ _ (homAsPoint Φ))
  · exact (genericFibreRestrict_coe_comp_fst _ _ (homAsPoint Ψ)).trans hΨ.2.symm
  · exact (genericFibreRestrict_coe_comp_snd _ _ (homAsPoint Ψ)).trans (Over.w ψ).symm

theorem exists_spread {K : Type} [Field K] (A : AbelianVariety K) : ∃ (T : Subalgebra ℤ K) (𝒳 : AbelianScheme T) (π : A.X.left ⟶ 𝒳.X.left), T.FG ∧ IsBaseChange (algebraMap T K) 𝒳.X A.X π := by
  obtain ⟨T, hT, -, X₀, f₀, L₀, π, hπ, hX, -, -, hmul⟩ :=
    RelativeGroupLaw.exists_fg_subalgebra_abelianSchemePropertyBundle_isPullback_of_isNoetherianRing (A₀ := ℤ) (law A.X) (to_bundle.1 K A).1 ∅
  obtain ⟨h₁, h₂, h₃, -⟩ := of_bundle.2 T X₀ f₀ L₀ hX
  let _ := L₀.grpObjOverMk
  refine ⟨T, @AbelianScheme.mk T _ (Over.mk f₀) L₀.grpObjOverMk h₁ h₂ h₃, π, hT, hπ, fun S x y x' y' hx hy => ?_⟩
  have e1 := congrArg Subtype.val (L₀.overHomEquivSchemeHomOver_mul _ x' y')
  refine e1.trans (Eq.trans ?_ (hmul S.hom (homAsPoint x) (homAsPoint y)).symm)
  exact congrArg Subtype.val (congrArg₂ (L₀.mul (S.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap T K)))) (Subtype.ext hx) (Subtype.ext hy))

theorem exists_baseChange {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (𝒳 : AbelianScheme R) : ∃ (𝒜 : AbelianScheme S) (p : 𝒜.X.left ⟶ 𝒳.X.left), IsBaseChange f 𝒳.X 𝒜.X p := by
  have h₁ : IsProper (Over.mk (RelativeGroupLaw.baseChangeStr (Spec.map (CommRingCat.ofHom f)) 𝒳.X.hom)).hom := inferInstanceAs (IsProper (pullback.snd _ _))
  have h₂ : Smooth (Over.mk (RelativeGroupLaw.baseChangeStr (Spec.map (CommRingCat.ofHom f)) 𝒳.X.hom)).hom := inferInstanceAs (Smooth (pullback.snd _ _))
  have h₃ : GeometricallyIntegral (Over.mk (RelativeGroupLaw.baseChangeStr (Spec.map (CommRingCat.ofHom f)) 𝒳.X.hom)).hom := inferInstanceAs (GeometricallyIntegral (pullback.snd _ _))
  exact ⟨@AbelianScheme.mk S _ _ ((law 𝒳.X).baseChange (Spec.map (CommRingCat.ofHom f))).grpObjOverMk h₁ h₂ h₃, _, isBaseChange_law f 𝒳.X⟩

end PModel

theorem good_model (h₁ : St_base_hom) : St_good_model := by
  intro K _ _ A g hg
  obtain ⟨T, 𝒳, π, hT, hπ⟩ := PModel.exists_spread A
  filter_upwards [PModel.eventually_le T hT] with v hv
  let i : T →+* ringAt v := (algebraMap T K).codRestrict (ringAt v) fun x => hv x x.2
  obtain ⟨𝒜, p, hp⟩ := PModel.exists_baseChange i 𝒳
  obtain ⟨pr, hpr⟩ := PModel.exists_cancel (ringAt v).subtype (q := π) hp hπ
  have := PModel.isDiscreteValuationRing v
  refine ⟨𝒜, pr, hpr, ?_, PModel.isCommMonObj 𝒜, fun φ hφ => PModel.existsUnique_extension h₁ 𝒜 hpr φ hφ⟩
  obtain ⟨d, hd⟩ := (law 𝒜.X).exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  obtain ⟨e, -, -, he⟩ := dimension K A
  have hd' : SmoothOfRelativeDimension d A.X.hom := (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback hpr.isPullback hd
  rwa [(he g hg).trans (he d hd').symm]

end MainClauses.AbelianCuspForms
