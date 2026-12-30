import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory.Abelian CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Filter Topology

section
variable {R S : Scheme.{0}} (f : S ⟶ R) (X : Over R) [GrpObj X]

def pullRep : (((Over.map f).op ⋙ yonedaGrpObj X) ⋙ forget GrpCat).RepresentableBy
    (Over.mk (pullback.snd X.hom f)) where
  homEquiv {T} :=
    { toFun := fun x => (Over.homMk (x.left ≫ pullback.fst _ _) (by
        change (x.left ≫ pullback.fst _ _) ≫ X.hom = T.hom ≫ _
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ _) (Over.w x)) : (Over.map f).obj T ⟶ X)
      invFun := fun (x : (Over.map f).obj T ⟶ X) =>
        Over.homMk (pullback.lift x.left T.hom (Over.w x)) (pullback.lift_snd _ _ _)
      left_inv := fun x => Over.OverMorphism.ext
        (pullback.hom_ext (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Over.w x).symm))
      right_inv := fun x => Over.OverMorphism.ext (pullback.lift_fst _ _ _) }
  homEquiv_comp a b := Over.OverMorphism.ext (Category.assoc _ _ _)

theorem exists_pullback : ∃ _ : GrpObj (Over.mk (pullback.snd X.hom f)), ∀ (T : Over S) (t : T.left ⟶ R), t = T.hom ≫ f →
    ∃ e : (T ⟶ Over.mk (pullback.snd X.hom f)) ≃* (Over.mk t ⟶ X), ∀ y, (e y).left = y.left ≫ pullback.fst _ _ := by
  let this := GrpObj.ofRepresentableBy _ _ (pullRep f X)
  refine ⟨this, ?_⟩
  rintro T _ rfl
  exact ⟨⟨(pullRep f X).homEquiv, ((yonedaGrpObjIsoOfRepresentableBy _ _ (pullRep f X)).hom.app
    (Opposite.op T)).hom.map_mul⟩, fun _ => rfl⟩

end

variable {ℓ : ℕ} [Fact ℓ.Prime]

def transport {K K' Ω Ω' W : Type} [Field K] [Field K'] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω']
    [AddCommGroup W] [Module ℚ_[ℓ] W] {A : AbelianVariety K} {B : AbelianVariety K'}
    {τ : Representation ℚ_[ℓ] Gal(Ω/K) W} {τ' : Representation ℚ_[ℓ] Gal(Ω'/K') W} (t : TateModule A τ)
    (e : (specOver K' Ω' ⟶ B.X) ≃* (specOver K Ω ⟶ A.X))
    (h : ∀ σ', ∃ σ, τ' σ' = τ σ ∧ ∀ y, e (specAut σ' ≫ y) = specAut σ ≫ e y) : TateModule B τ' where
  point a := e.symm (t.point a)
  point_add a b := by rw [t.point_add, map_mul]
  range P := by
    simp only [e.symm_apply_eq, t.range, ← map_pow, e.map_eq_one_iff]
  kernel := by
    simpa only [e.symm.map_eq_one_iff] using t.kernel
  galois σ' a := by
    obtain ⟨σ, k, l⟩ := h σ'
    rw [e.symm_apply_eq, l, e.apply_symm_apply, k, t.galois]

variable (ℓ)

theorem u1a : GluedVarietyUntwist ℓ := by
  rintro K K' Ω _ _ _ _ _ _ _ _ _ W _ _ τ τ' h ⟨A, ⟨t⟩⟩
  let f := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  obtain ⟨g, hg⟩ := exists_pullback f A.X
  have h1 : IsProper (Over.mk (pullback.snd A.X.hom f)).hom := inferInstanceAs (IsProper (pullback.snd _ _))
  have h2 : GeometricallyIntegral (Over.mk (pullback.snd A.X.hom f)).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd _ _))
  obtain ⟨e, he⟩ := hg (specOver K' Ω) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) <| by
    rw [IsScalarTower.algebraMap_eq K K' Ω]
    exact Spec.map_comp (CommRingCat.ofHom (algebraMap K K')) (CommRingCat.ofHom (algebraMap K' Ω))
  refine ⟨@AbelianVariety.mk K' _ _ g h1 h2, ⟨transport t e fun σ => ⟨_, h σ, fun y => Over.OverMorphism.ext ?_⟩⟩⟩
  exact (he _).trans ((Category.assoc _ _ _).trans (congrArg ((specAut σ).left ≫ ·) (he y).symm))

def specHom {K Ω Ω' : Type} [Field K] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K Ω'] (e : Ω ≃ₐ[K] Ω') :
    specOver K Ω' ⟶ specOver K Ω :=
  Over.homMk (Spec.map (CommRingCat.ofHom (e : Ω →+* Ω'))) <| by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact e.commutes a

theorem specHom_trans {K Ω Ω' Ω'' : Type} [Field K] [Field Ω] [Field Ω'] [Field Ω''] [Algebra K Ω] [Algebra K Ω']
    [Algebra K Ω''] (e : Ω ≃ₐ[K] Ω') (e' : Ω' ≃ₐ[K] Ω'') : specHom e' ≫ specHom e = specHom (e.trans e') :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom (e : Ω →+* Ω')) (CommRingCat.ofHom (e' : Ω' →+* Ω''))).symm

theorem specHom_refl {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] : specHom (AlgEquiv.refl : Ω ≃ₐ[K] Ω) = 𝟙 _ :=
  Over.OverMorphism.ext (Spec.map_id (CommRingCat.of Ω))

theorem u1b : U1b ℓ := by
  intro K Ω Ω' _ _ _ _ _ e A W _ _ τ τ' h t
  let E : (specOver K Ω' ⟶ A.X) ≃* (specOver K Ω ⟶ A.X) :=
    { toFun y := specHom e.symm ≫ y
      invFun y := specHom e ≫ y
      left_inv y := by
        simp only [← Category.assoc, specHom_trans, e.symm_trans_self, specHom_refl, Category.id_comp]
      right_inv y := by
        simp only [← Category.assoc, specHom_trans, e.self_trans_symm, specHom_refl, Category.id_comp]
      map_mul' x y := MonObj.comp_mul .. }
  refine ⟨transport t E fun σ' => ?_⟩
  obtain ⟨σ, rfl⟩ := e.autCongr.surjective σ'
  refine ⟨σ, h σ, fun y => ?_⟩
  change specHom e.symm ≫ specHom (e.autCongr σ) ≫ y = specHom σ ≫ specHom e.symm ≫ y
  simp only [← Category.assoc, specHom_trans]
  congr 2
  ext a
  simp

theorem u1c : U1c ℓ := by
  rintro m β ⟨K, _, _, _, A, n, τ, i, t, inj, k⟩
  obtain ⟨F, _, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 k
  let φ : K →ₐ[ℚ] Qbar := (algebraMap K Qbar).toRatAlgHom
  have : FiniteDimensional ℚ φ.fieldRange := (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finiteDimensional
  refine ⟨F ⊔ φ.fieldRange, IntermediateField.finiteDimensional_sup _ _, fun K' _ le => ?_⟩
  have : NumberField K' := {}
  let _ : Algebra K K' := ((algebraMap K Qbar).codRestrict K' fun a => (sup_le_iff.1 le).2 ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower K K' Qbar := .of_algebraMap_eq fun _ => rfl
  let res : Gal(Qbar/K') →* Gal(Qbar/K) := ⟨⟨fun σ => σ.restrictScalars K, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨B, s⟩ := u1a ℓ K K' Qbar _ τ (τ.comp res) (fun _ => rfl) ⟨A, t⟩
  exact ⟨B, n, _, i, s, inj, fun σ g h =>
    @sub g (fun a => (h a).symm.trans (σ.commutes ⟨a, (sup_le_iff.1 le).1 a.2⟩)) (res σ) h⟩

end AbelianMotives.ClassicalResults₂.Hodge
