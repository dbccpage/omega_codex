import Gln.Results.Clauses.AbelianVarieties.Statements.SubgroupSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianSmoothOfCharZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityComponentGeometricallyConnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianImageOfHomomorphism

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MonoidalCategory NeronModelInfra GoodReductionJacobian

namespace KernelAndImage

theorem isMonHom_of_comp_mono {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y Z : C} [GrpObj X] [GrpObj Y] [GrpObj Z] (e : X ⟶ Y) (j : Y ⟶ Z)
    [Mono j] [IsMonHom j] [IsMonHom (e ≫ j)] : IsMonHom e where
  one_hom := by rw [← cancel_mono j, Category.assoc, IsMonHom.one_hom, IsMonHom.one_hom]
  mul_hom := by
    rw [← cancel_mono j, Category.assoc, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom, ← Category.assoc, tensorHom_comp_tensorHom]

theorem one_left {S : Scheme.{0}} {T B : Over S} [GrpObj B] : (1 : T ⟶ B).left = T.hom ≫ (1 : Over.mk (𝟙 S) ⟶ B).left :=
  (congrArg (fun z : T ⟶ B => z.left) (MonObj.comp_one (Over.homMk T.hom (Category.comp_id _) : T ⟶ Over.mk (𝟙 S)))).symm

theorem one_left_comp {S : Scheme.{0}} {T A B : Over S} [GrpObj A] [GrpObj B] (φ : A ⟶ B) [IsMonHom φ] : (1 : T ⟶ A).left ≫ φ.left = (1 : T ⟶ B).left :=
  congrArg (fun z : T ⟶ B => z.left) (MonObj.one_comp φ)

theorem locallyQuasiFinite_of_etale {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] : LocallyQuasiFinite f where
  quasiFinite_appLE {U} hU {V} hV e := by
    have h := Etale.etale_appLE f hU hV e
    let _ := (f.appLE U V e).hom.toAlgebra
    have : Algebra.Etale Γ(Y, U) Γ(X, V) := h
    exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

section
variable {K : Type} [Field K] {A B : AbelianVariety K}

abbrev kerι (φ : A.X ⟶ B.X) := pullback.fst φ.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left

theorem kerι_comp_hom (φ : A.X ⟶ B.X) : kerι φ ≫ A.X.hom = AbelianVariety.kerStr φ := by
  have h : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left ≫ B.X.hom = 𝟙 _ := Over.w _
  rw [← Over.w φ, ← Category.assoc, pullback.condition, Category.assoc, h]
  exact Category.comp_id _

theorem comp_eq_one_iff (φ : A.X ⟶ B.X) {T : Over (Spec (.of K))} (e : T ⟶ A.X) : e ≫ φ = 1 ↔ ∃ t, t ≫ kerι φ = e.left := by
  constructor
  · intro h
    have h1 : e.left ≫ φ.left = T.hom ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left :=
      (congrArg (fun z : T ⟶ B.X => z.left) h).trans one_left
    exact ⟨pullback.lift e.left T.hom h1, pullback.lift_fst _ _ _⟩
  · rintro ⟨t, ht⟩
    have h2 : T.hom = t ≫ AbelianVariety.kerStr φ := by rw [← kerι_comp_hom, ← Category.assoc, ht, Over.w e]
    refine Over.OverMorphism.ext ?_
    rw [one_left, h2, Over.comp_left, ← ht, Category.assoc, Category.assoc, pullback.condition]

theorem factor {C D : AbelianVariety K} {G : Scheme.{0}} (κ : G ⟶ A.X.left) [Mono κ] (k : C.X.left ⟶ G) [IsOpenImmersion k] [IsClosedImmersion k]
    (j : C.X ⟶ A.X) [IsMonHom j] (hj : k ≫ κ = j.left) (e : D.X ⟶ A.X) [IsMonHom e] (t : D.X.left ⟶ G) (ht : t ≫ κ = e.left) :
    ∃ e' : D.X ⟶ C.X, IsMonHom e' ∧ e' ≫ j = e := by
  have hD : IsIntegral D.X.left := GeometricallyIntegral.isIntegral_of_subsingleton D.X.hom
  have ho : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ D.X).left ≫ t = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.X).left ≫ k := by
    rw [← cancel_mono κ, Category.assoc, Category.assoc, ht, hj, one_left_comp, one_left_comp]
  have hr : Set.range t ⊆ Set.range k := by
    refine (isPreconnected_range t.continuous).subset_isClopen ⟨k.isClosedEmbedding.isClosed_range, k.isOpenEmbedding.isOpen_range⟩ ?_
    obtain ⟨x⟩ : Nonempty (Over.mk (𝟙 (Spec (.of K)))).left := ⟨IsLocalRing.closedPoint K⟩
    refine ⟨t ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ D.X).left x), ⟨_, rfl⟩, (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.X).left x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ho]
  have hl : IsOpenImmersion.lift k t hr ≫ j.left = e.left := by rw [← hj, IsOpenImmersion.lift_fac_assoc, ht]
  let e' : D.X ⟶ C.X := Over.homMk (IsOpenImmersion.lift k t hr) (by rw [← Over.w j, ← Category.assoc, hl, Over.w e])
  have he : e' ≫ j = e := Over.OverMorphism.ext hl
  have : Mono j.left := hj ▸ inferInstance
  have : Mono j := Over.mono_of_mono_left j
  have : IsMonHom (e' ≫ j) := he ▸ inferInstance
  exact ⟨e', isMonHom_of_comp_mono e' j, he⟩

theorem isIso_hom_of_mono_one {C : AbelianVariety K} (h : Mono (1 : C.X ⟶ A.X).left) : IsIso C.X.hom := by
  rw [one_left] at h
  have : Mono C.X.hom := mono_of_mono _ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.X).left
  have : IsSplitEpi C.X.hom := ⟨⟨(1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.X).left, Over.w _⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

theorem isFinite_of_dimension_zero {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] [SmoothOfRelativeDimension 0 f] : IsFinite f := by
  have : Etale f := (Etale.iff_smoothOfRelativeDimension_zero f).2 inferInstance
  have := locallyQuasiFinite_of_etale f
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

theorem toImage_surjective (φ : A.X ⟶ B.X) : Surjective φ.left.toImage ∧ QuasiCompact φ.left ∧ ConnectedSpace φ.left.image := by
  have hA : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsProper (φ.left ≫ B.X.hom) := by rw [Over.w φ]; infer_instance
  have : IsProper φ.left := IsProper.of_comp _ B.X.hom
  have h : Surjective φ.left.toImage := inferInstance
  exact ⟨h, inferInstance, h.1.connectedSpace φ.left.toImage.continuous⟩
end

theorem exists_subvariety {K : Type} [Field K] [CharZero K] (A : AbelianVariety K) {X : Scheme.{0}} (c : X ⟶ A.X.left) [IsClosedImmersion c] [ConnectedSpace X]
    (h : X ⟶ Spec (.of K)) (w : c ≫ A.X.hom = h) (L : RelativeGroupLaw K h) (hL : Additive' L (law A.X) ⟨c, w⟩) :
    ∃ (C : AbelianVariety K) (j : C.X ⟶ A.X) (u : C.X.left ⟶ X), IsMonHom j ∧ IsIso u ∧ u ≫ c = j.left := by
  have hp : IsProper h := w ▸ inferInstance
  have hb : AbelianSchemePropertyBundle K h :=
    { smooth := RelativeGroupLaw.smooth_of_charZero K h L
      proper := hp
      connectedFibres := fun s => by
        have e : h.base ⁻¹' {s} = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim (α := Spec (.of K)) _ _
        rw [e]
        exact isConnected_univ
      hasGroupLaw := ⟨L⟩ }
  obtain ⟨h₁, h₂, hl⟩ := of_bundle.1 K X h L hb
  have key : ∀ M : RelativeGroupLaw K h, M = L → Additive' M (law A.X) ⟨c, w⟩ := by
    rintro _ rfl T t x y
    exact hL t x y
  letI : GrpObj (Over.mk h) := L.grpObjOverMk
  have hj : IsMonHom (Over.homMk c w : Over.mk h ⟶ A.X) := ((law_spec K (Over.mk h)).2.2 A.X _).2 fun t x y => key _ hl t x y
  exact ⟨@AbelianVariety.mk K _ (Over.mk h) L.grpObjOverMk h₁ h₂, Over.homMk c w, 𝟙 X, hj, inferInstanceAs (IsIso (𝟙 X)), Category.id_comp c⟩

end KernelAndImage
open KernelAndImage

theorem kernel (hsub : St_subgroup_law) : St_kernel := by
  intro K _ _ A B φ hφ
  have hκ : IsSubgroupScheme A (kerι φ) := (hsub K A).2 B φ hφ
  obtain ⟨M, hM⟩ := (hsub K A).1 _ (kerι φ) hκ
  have : IsClosedImmersion (kerι φ) := hκ.1
  obtain ⟨G₀, i, L₀, hi₁, hi₂, hirr, -, -, -, -, hadd, -⟩ := RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent K M
  have hL : Additive' L₀ (law A.X) ⟨i ≫ kerι φ, Category.assoc _ _ _⟩ := by
    intro T t x y
    have e : ∀ z : SchemeHomOver t (i ≫ kerι φ ≫ A.X.hom), NeronModelInfra.schemeHomOverComp z (⟨i ≫ kerι φ, Category.assoc _ _ _⟩ : SchemeHomOver _ A.X.hom) =
        NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp z (⟨i, rfl⟩ : SchemeHomOver _ (kerι φ ≫ A.X.hom))) (⟨kerι φ, rfl⟩ : SchemeHomOver _ A.X.hom) :=
      fun z => Subtype.ext (Category.assoc z.1 i (kerι φ)).symm
    rw [e, e, e, hadd]
    exact hM t _ _
  obtain ⟨C, j, u, hj, hu, hw⟩ := exists_subvariety A (i ≫ kerι φ) _ (Category.assoc _ _ _) L₀ hL
  have hk : (u ≫ i) ≫ kerι φ = j.left := (Category.assoc _ _ _).trans hw
  have hc : IsClosedImmersion j.left := hk ▸ inferInstance
  refine ⟨C, j, hj, hc, (comp_eq_one_iff φ j).2 ⟨_, hk⟩, fun h1 => ?_, fun D e he h0 => ?_⟩
  · have : IsIso C.X.hom := isIso_hom_of_mono_one (A := A) (h1 ▸ inferInstance)
    have : Smooth (kerι φ ≫ A.X.hom) := RelativeGroupLaw.smooth_of_charZero K _ M
    obtain ⟨d, hd⟩ := M.exists_smoothOfRelativeDimension_of_smooth
    have hC : SmoothOfRelativeDimension (0 + d) C.X.hom := by
      rw [← Over.w j, ← hk, Category.assoc]
      infer_instance
    obtain ⟨g, -, -, hg⟩ := dimension K C
    obtain rfl : d = 0 := by
      have := (hg _ hC).trans (hg 0 inferInstance).symm
      omega
    rw [← kerι_comp_hom]
    exact isFinite_of_dimension_zero _
  · obtain ⟨t, ht⟩ := (comp_eq_one_iff φ e).1 h0
    exact factor (kerι φ) (u ≫ i) j hk e t ht

theorem image : St_image := by
  intro K _ _ A B φ hφ
  obtain ⟨hs, hq, hconn⟩ := toImage_surjective φ
  have : QuasiCompact (homAsPoint φ).1 := hq
  obtain ⟨L, hL, -⟩ := RelativeGroupLaw.exists_relativeGroupLaw_image_of_homomorphism_of_flat (law B.X) (law A.X) (homAsPoint φ) (((law_spec K A.X).2.2 B.X φ).1 hφ)
  obtain ⟨I, i, u, hi, hu, hw⟩ := exists_subvariety B φ.left.imageι _ rfl L hL
  have hc : IsClosedImmersion i.left := hw ▸ inferInstance
  have hl : (φ.left.toImage ≫ inv u) ≫ i.left = φ.left := by rw [← hw, Category.assoc, IsIso.inv_hom_id_assoc, Scheme.Hom.toImage_imageι]
  let q : A.X ⟶ I.X := Over.homMk (φ.left.toImage ≫ inv u) (by rw [← Over.w i, ← Category.assoc, hl, Over.w φ])
  have he : q ≫ i = φ := Over.OverMorphism.ext hl
  have : Mono i := Over.mono_of_mono_left i
  have : IsMonHom (q ≫ i) := he ▸ hφ
  exact ⟨I, q, i, isMonHom_of_comp_mono q i, hi, inferInstanceAs (Surjective (φ.left.toImage ≫ inv u)), hc, he⟩

end MainClauses.AbelianCuspForms
