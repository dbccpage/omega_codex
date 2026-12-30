import Gln.GaussianModel.Ramanujan.Module.Large.Defs

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes
open CategoryTheory.Functor (whiskerLeft whiskerRight isoWhiskerLeft isoWhiskerRight)

set_option backward.isDefEq.respectTransparency false

section
variable {C C' D D' : Type*} [Category C] [Category C'] [Category D] [Category D'] {L : C ⥤ D} {L' : C' ⥤ D'} {S : C' ⥤ C} {T : C ⥤ C'}
  {S' : D' ⥤ D} {F : D ⥤ D'}

theorem exists_extension {c : C ⥤ C} (t : 𝟭 C ⟶ c) {P H H' : C ⥤ D} (η : P ⟶ H) (γ : P ⟶ H') (h : ∀ K, IsIso (η.app (c.obj K)))
    (k : ∀ K, IsIso (H'.map (t.app K))) : ∃ β : H ⟶ H', ∀ K, η.app K ≫ β.app K = γ.app K := by
  have : IsIso (whiskerLeft c η) := (NatTrans.isIso_iff_isIso_app _).2 h
  have : IsIso (whiskerRight t H') := (NatTrans.isIso_iff_isIso_app _).2 k
  refine ⟨H.leftUnitor.inv ≫ whiskerRight t H ≫ inv (whiskerLeft c η) ≫ whiskerLeft c γ ≫ inv (whiskerRight t H') ≫ H'.leftUnitor.hom, fun K => ?_⟩
  have a : η.app K ≫ H.map (t.app K) = P.map (t.app K) ≫ η.app _ := (η.naturality _).symm
  have b : P.map (t.app K) ≫ γ.app _ = γ.app K ≫ H'.map (t.app K) := γ.naturality _
  simp only [NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.leftUnitor_hom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    NatIso.isIso_inv_app, Category.id_comp, Functor.comp_obj, Functor.id_obj, Category.comp_id]
  rw [reassoc_of% a, IsIso.hom_inv_id_assoc, reassoc_of% b, IsIso.hom_inv_id]
  exact Category.comp_id _

theorem app_eq_id {H : D ⥤ D'} (τ : H ⟶ H) {X Y : D} (i : X ≅ Y) (h : τ.app Y = 𝟙 _) : τ.app X = 𝟙 _ := by
  rw [← NatIso.naturality_2 (Iso.refl H) (𝟙 X) |>.trans (H.map_id X), ← cancel_mono (H.map i.hom), ← τ.naturality, h]; simp

def derivedAdj (j : S ⊣ T) (e : L' ⋙ S' ≅ S ⋙ L) (η : T ⋙ L' ⟶ L ⋙ F) (α : 𝟭 D' ⟶ S' ⋙ F) (β : F ⋙ S' ⟶ 𝟭 D)
    (hα : ∀ K, α.app (L'.obj K) = L'.map (j.unit.app K) ≫ η.app (S.obj K) ≫ F.map (e.inv.app K))
    (hβ : ∀ K, S'.map (η.app K) ≫ β.app (L.obj K) = e.hom.app (T.obj K) ≫ L.map (j.counit.app K))
    (s' : ∀ X, ∃ K, Nonempty (X ≅ L'.obj K)) (s : ∀ X, ∃ K, IsIso (η.app K) ∧ Nonempty (X ≅ L.obj K)) : S' ⊣ F where
  unit := α
  counit := β
  left_triangle_components X := by
    obtain ⟨K, ⟨i⟩⟩ := s' X
    refine app_eq_id (H := S') (whiskerRight α S' ≫ whiskerLeft S' β) i ?_
    have a := β.naturality (e.inv.app K)
    have b := e.hom.naturality (j.unit.app K)
    dsimp at a b ⊢
    rw [hα, S'.map_comp, S'.map_comp, Category.assoc, Category.assoc, a, reassoc_of% hβ, reassoc_of% b, ← L.map_comp_assoc]
    simp
  right_triangle_components X := by
    obtain ⟨K, _, ⟨i⟩⟩ := s X
    refine app_eq_id (H := F) (whiskerLeft F α ≫ whiskerRight β F) i ((cancel_epi (η.app K)).1 ?_)
    have a := α.naturality (η.app K)
    have b := η.naturality (j.counit.app K)
    dsimp at a b ⊢
    rw [reassoc_of% a, ← F.map_comp, hβ, hα, Category.assoc, Category.assoc, ← F.map_comp, Iso.inv_hom_id_app_assoc, ← b, ← L'.map_comp_assoc]
    simp
end

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {r r' : ℕ} (𝔸 : Axes 𝒜 r) (𝔸' : Axes 𝒜' r') {R R' : Type} [Ring R] [BigLength R] [Ring R'] [BigLength R']
  (T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R')) [T.Additive]

theorem exists_natTrans {D : Type*} [Category D] {H H' : 𝔸.Large R ⥤ D} (τ : 𝔸.Q R ⋙ H ⟶ 𝔸.Q R ⋙ H') :
    ∃ β : H ⟶ H', ∀ K, β.app ((𝔸.Q R).obj K) = τ.app K := by
  obtain ⟨β, e⟩ := (Localization.fullyFaithfulWhiskeringLeft (𝔸.LargeLocalisation R) (𝔸.null R).trW D).map_surjective (X := H) (Y := H')
    (CategoryTheory.Quotient.natTransLift _ τ)
  exact ⟨β, fun K => NatTrans.congr_app e ((HomotopyCategory.quotient _ _).obj K)⟩

structure Right where
  F : 𝔸.Large R ⥤ 𝔸'.Large R'
  [shift : F.CommShift ℤ]
  [tri : F.IsTriangulated]
  η : T.mapHomologicalComplex _ ⋙ 𝔸'.Q R' ⟶ 𝔸.Q R ⋙ F
  isIso {K} : (∀ a, 𝔸.Saturated K a) → IsIso (η.app K)

attribute [instance] Right.shift Right.tri

section
attribute [local instance] HasDerivedCategory.standard

variable (R) in
theorem exists_fromDerived : ∃ (F : GrD 𝒜 R ⥤ 𝔸.Large R) (_ : F.CommShift ℤ) (_ : F.IsTriangulated), Nonempty (DerivedCategory.Q ⋙ F ≅ 𝔸.Q R) := by
  let W := HomotopyCategory.quasiIso (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ)
  have h : W.IsInvertedBy (𝔸.LargeLocalisation R) := by
    rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩ q
    have : QuasiIso f := (HomotopyCategory.quotient_map_mem_quasiIso_iff f).1 q
    exact inferInstanceAs (IsIso ((𝔸.Q R).map f))
  let F := Localization.lift (𝔸.LargeLocalisation R) h DerivedCategory.Qh
  let := Functor.commShiftOfLocalization DerivedCategory.Qh W ℤ (𝔸.LargeLocalisation R) F
  let e := Localization.Lifting.iso DerivedCategory.Qh W (𝔸.LargeLocalisation R) F
  have : NatTrans.CommShift e.hom ℤ := NatTrans.commShift_iso_hom_of_localization ..
  exact ⟨F, _, Functor.isTriangulated_of_precomp_iso e,
    ⟨isoWhiskerRight (DerivedCategory.quotientCompQhIso _).symm F ≪≫ isoWhiskerLeft (HomotopyCategory.quotient _ _) e⟩⟩

theorem exists_homotopic [PreservesFiniteLimits T] [PreservesFiniteColimits T] :
    ∃ (Φ : GradedHomotopyCategory 𝒜 R ⥤ 𝔸'.Large R') (_ : Φ.CommShift ℤ) (_ : Φ.IsTriangulated)
      (η : T.mapHomologicalComplex _ ⋙ 𝔸'.Q R' ⟶ HomotopyCategory.quotient _ _ ⋙ Φ), (∀ K, (∀ a, 𝔸.Saturated K a) → IsIso (η.app K)) ∧
        ∀ K, IsIso ((HomotopyCategory.quotient _ _ ⋙ Φ).map ((𝔸.toCech R).app K)) := by
  obtain ⟨Ψ, _, _, ⟨e⟩⟩ : ∃ (Ψ : GrD 𝒜 R ⥤ 𝔸'.Large R') (_ : Ψ.CommShift ℤ) (_ : Ψ.IsTriangulated),
      Nonempty (DerivedCategory.Q ⋙ 𝟭 _ ⋙ Ψ ≅ T.mapHomologicalComplex _ ⋙ 𝔸'.Q R') := by
    obtain ⟨F, _, _, ⟨e⟩⟩ := exists_fromDerived 𝔸' R'
    exact ⟨T.mapDerivedCategory ⋙ F, inferInstance, inferInstance,
      ⟨isoWhiskerRight T.mapDerivedCategoryFactors F ≪≫ isoWhiskerLeft (T.mapHomologicalComplex _) e⟩⟩
  obtain s := 𝔸.sat R
  have i : HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh ⋙ s.F ⋙ Ψ ≅ DerivedCategory.Q ⋙ s.F ⋙ Ψ :=
    isoWhiskerRight (DerivedCategory.quotientCompQhIso _) (s.F ⋙ Ψ)
  have l X := 𝔸.isLocal_of_trW (s.trW X)
  refine ⟨DerivedCategory.Qh ⋙ s.F ⋙ Ψ, inferInstance, inferInstance, e.inv ≫ whiskerLeft _ (whiskerRight s.η Ψ) ≫ i.inv, fun K h => ?_, fun K => ?_⟩
  · have := ((𝔸.loc R).isLocal_iff_isIso _ (loc_of_saturated h) (s.loc _)).1 (l (DerivedCategory.Q.obj K))
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]; infer_instance
  have key {X Y} (f : X ⟶ Y) (h : (𝔸.loc R).isLocal f) : IsIso (s.F.map f) :=
    ((𝔸.loc R).isLocal_iff_isIso _ (s.loc _) (s.loc _)).1 <| (𝔸.loc R).isLocal.of_precomp _ _ (l X) <|
      s.η.naturality f ▸ (𝔸.loc R).isLocal.comp_mem _ _ h (l Y)
  have := key _ (𝔸.isLocal_of_trW ((Serre.trW_Q _).2 (𝔸.isoMod_toCech K)))
  exact (NatIso.isIso_map_iff i _).2 (Ψ.map_isIso (s.F.map _))
end

theorem nonempty_right [PreservesFiniteLimits T] [PreservesFiniteColimits T] (n : ∀ M, nullParts 𝒜 R M → nullParts 𝒜' R' (T.obj M)) :
    Nonempty (Right 𝔸 𝔸' T) := by
  obtain ⟨Φ, _, _, η, i, c⟩ := exists_homotopic 𝔸 𝔸' T
  have z (K) (h : IsZero ((𝔸.Q R).obj K)) : IsZero ((HomotopyCategory.quotient _ _ ⋙ Φ).obj K) := by
    have := i _ (𝔸.saturated_cech K)
    have w : Serre.Within (nullParts 𝒜 R) ((𝔸.cech R).obj K) := fun j a => (objectLength_congr (𝔸.cechIso K a j)).symm.trans (isZero_Qh_iff.1 h a j)
    exact (isZero_Q_iff.2 (w.map (P' := 𝔸'.negligible R') T fun M h => negligible_of_null (n M h))).of_iso
      (asIso ((HomotopyCategory.quotient _ _ ⋙ Φ).map ((𝔸.toCech R).app K)) ≪≫ (asIso (η.app ((𝔸.cech R).obj K))).symm)
  let F := Localization.lift (W := (𝔸.null R).trW) Φ
    (fun _ _ _ ⟨E, _, w, t, k⟩ => (IsTri.map ⟨w, t⟩ Φ).isIso_left.2 (z E.as (isZero_Qh_iff.2 k))) (𝔸.LargeLocalisation R)
  have : Localization.Lifting (𝔸.LargeLocalisation R) (𝔸.null R).trW Φ F := Localization.liftingLift ..
  let := Functor.commShiftOfLocalization (𝔸.LargeLocalisation R) (𝔸.null R).trW ℤ Φ F
  let e := Localization.Lifting.iso (𝔸.LargeLocalisation R) (𝔸.null R).trW Φ F
  have : NatTrans.CommShift e.hom ℤ := NatTrans.commShift_iso_hom_of_localization ..
  have := Functor.isTriangulated_of_precomp_iso e
  have e : 𝔸.Q R ⋙ F ≅ HomotopyCategory.quotient _ _ ⋙ Φ := isoWhiskerLeft (HomotopyCategory.quotient _ _) e
  exact ⟨⟨F, η ≫ e.inv, fun h => IsIso.comp_isIso' (i _ h) inferInstance⟩⟩

namespace Right
variable {𝔸 𝔸' T} (D : Right 𝔸 𝔸' T) {K : GradedComplex 𝒜 R}

instance : IsIso (D.η.app ((𝔸.cech R).obj K)) := D.isIso (𝔸.saturated_cech K)

theorem isIso_of_cech (h : IsIso ((T.mapHomologicalComplex _ ⋙ 𝔸'.Q R').map ((𝔸.toCech R).app K))) : IsIso (D.η.app K) :=
  have : IsIso ((𝔸.Q R ⋙ D.F).map ((𝔸.toCech R).app K)) := D.F.map_isIso ((𝔸.Q R).map _)
  .of_isIso_fac_right (D.η.naturality ((𝔸.toCech R).app K)).symm

theorem sums {ι : Type} (h : PreservesColimitsOfShape (Discrete ι) (T.mapHomologicalComplex _ ⋙ 𝔸'.Q R')) :
    PreservesColimitsOfShape (Discrete ι) D.F := ⟨fun {F} => by
  obtain ⟨K, ⟨e⟩⟩ := Serre.exists_family (𝔸.Q R) F
  let s i : K i ⟶ (𝔸.cech R).obj (K i) := (𝔸.toCech R).app (K i)
  have : IsIso ((𝔸.Q R).map (Limits.Sigma.map s)) := (isIso_Q_iff _).2 fun j =>
    (𝔸.isoMod_sigma s (fun i => 𝔸.isoMod_toCech (K i)) j).imp negligible_of_torsion negligible_of_torsion
  have := preserves_of_replace D.η s (fun i => D.F.map_isIso ((𝔸.Q R).map ((𝔸.toCech R).app (K i)))) inferInstance
    (D.F.map_isIso ((𝔸.Q R).map _)) (D.isIso (𝔸.saturated_sigma_cech K))
  have := preservesColimit_of_preserves_colimit_cocone (F := D.F) (isColimitOfPreserves (𝔸.Q R) (coproductIsCoproduct K))
    (isColimitOfPreserves (𝔸.Q R ⋙ D.F) (coproductIsCoproduct K))
  exact preservesColimit_of_iso_diagram _ e⟩

theorem products [PreservesLimitsOfShape (Discrete ℕ) T] (s : ∀ (K : GradedComplex 𝒜' R') a, 𝔸'.Saturated K a) :
    PreservesLimitsOfShape (Discrete ℕ) D.F := ⟨fun {F} => by
  choose K h e using fun n => (F.obj ⟨n⟩).exists_saturated
  have key {P H : GradedComplex 𝒜 R ⥤ 𝔸'.Large R'} [PreservesLimit (Discrete.functor K) P] (τ : P ⟶ H) (_ : ∀ i, IsIso (τ.app (K i)))
      (_ : IsIso (τ.app (∏ᶜ K))) : PreservesLimit (Discrete.functor K) H :=
    have : IsIso (piComparison H K) :=
      .of_isIso_fac_left (f := τ.app _) (h := piComparison P K ≫ Limits.Pi.map fun i => τ.app (K i)) (Pi.hom_ext _ _ (by simp))
    PreservesProduct.of_iso_comparison H K
  have := 𝔸.preservesLimit_Q R K h
  have _i L := 𝔸'.preservesLimit_Q R' L fun _ => s _
  have := preservesLimitsOfShape_of_discrete (J := ℕ) (𝔸'.Q R')
  have : PreservesLimitsOfShape (Discrete ℕ) (T.mapHomologicalComplex (.up ℤ)) :=
    HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n => comp_preservesLimitsOfShape (HomologicalComplex.eval _ _ n) T
  have := comp_preservesLimit (K := Discrete.functor K) (T.mapHomologicalComplex (.up ℤ)) (𝔸'.Q R')
  have := key D.η (fun n => D.isIso (h n)) (D.isIso (𝔸.saturated_pi h))
  have := preservesLimit_of_preserves_limit_cone (F := D.F) (isLimitOfPreserves (𝔸.Q R) (productIsProduct K))
    (isLimitOfPreserves (𝔸.Q R ⋙ D.F) (productIsProduct K))
  exact preservesLimit_of_iso_diagram (K₁ := Discrete.functor K ⋙ 𝔸.Q R) _ (Discrete.natIso fun n => (e n.as).some.symm)⟩

theorem exists_adj {S : GrMod 𝒜' (ModuleCat.{0} R') ⥤ GrMod 𝒜 (ModuleCat.{0} R)} [S.Additive] [Derives 𝔸' 𝔸 S] (a : S ⊣ T) :
    ∃ j : derive 𝔸' 𝔸 S ⊣ D.F, ((∀ M, IsIso (a.counit.app M)) → IsIso j.counit) ∧
      ((∀ M, IsIso (a.unit.app M)) → (∀ K, IsIso (D.η.app ((S.mapHomologicalComplex _).obj K))) → IsIso j.unit) := by
  obtain ⟨j, u, c⟩ : ∃ j : S.mapHomologicalComplex (.up ℤ) ⊣ T.mapHomologicalComplex _,
      ((∀ M, IsIso (a.unit.app M)) → ∀ K, IsIso (j.unit.app K)) ∧ ((∀ M, IsIso (a.counit.app M)) → ∀ K, IsIso (j.counit.app K)) :=
    ⟨⟨a.unit.mapHomologicalComplex _, a.counit.mapHomologicalComplex _, fun K => HomologicalComplex.hom_ext _ _ fun n => a.left_triangle_components (K.X n),
      fun K => HomologicalComplex.hom_ext _ _ fun n => a.right_triangle_components (K.X n)⟩,
      fun h K => @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => h (K.X n),
      fun h K => @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => h (K.X n)⟩
  obtain e := deriveQ 𝔸' 𝔸 S
  generalize derive 𝔸' 𝔸 S = S' at e
  obtain ⟨α, hα⟩ := exists_natTrans 𝔸' (H := 𝟭 _) (H' := S' ⋙ D.F)
    (whiskerRight j.unit (𝔸'.Q R') ≫ whiskerLeft (S.mapHomologicalComplex _) D.η ≫ whiskerRight e.inv D.F)
  obtain ⟨γ, hγ⟩ := exists_extension (𝔸.toCech R) (H' := 𝔸.Q R) (whiskerRight D.η S')
    (whiskerLeft (T.mapHomologicalComplex _) e.hom ≫ whiskerRight j.counit (𝔸.Q R)) (fun K => S'.map_isIso (D.η.app _)) inferInstance
  obtain ⟨β, hβ⟩ := exists_natTrans 𝔸 (H := D.F ⋙ S') (H' := 𝟭 _) γ
  replace hα (K) : α.app ((𝔸'.Q R').obj K) = (𝔸'.Q R').map (j.unit.app K) ≫ D.η.app _ ≫ D.F.map (e.inv.app K) := hα K
  replace hβ (K) : S'.map (D.η.app K) ≫ β.app ((𝔸.Q R).obj K) = e.hom.app _ ≫ (𝔸.Q R).map (j.counit.app K) := hβ K ▸ hγ K
  have s (X : 𝔸.Large R) : ∃ K, IsIso (D.η.app K) ∧ Nonempty (X ≅ (𝔸.Q R).obj K) := X.exists_saturated.imp fun _ => .imp_left D.isIso
  refine ⟨derivedAdj j e D.η α β hα hβ (fun X => ⟨_, ⟨X.complexIso⟩⟩) s, fun h => (NatTrans.isIso_iff_isIso_app β).2 fun X => ?_,
    fun h k => (NatTrans.isIso_iff_isIso_app α).2 fun X => ?_⟩
  · obtain ⟨K, _, ⟨i⟩⟩ := s X
    have := c h K
    exact (NatTrans.isIso_app_iff_of_iso β i).2 (.of_isIso_fac_left (hβ K))
  · have := u h X.cx
    rw [NatTrans.isIso_app_iff_of_iso α X.complexIso, hα]; infer_instance

end Right
end FormsAsCovers.Shear
