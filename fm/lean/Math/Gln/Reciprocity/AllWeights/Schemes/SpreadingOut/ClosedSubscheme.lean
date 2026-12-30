import Mathlib

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Subscheme

theorem comap_map_eq {X Y : Scheme.{0}} (q : X ⟶ Y) [IsAffineHom q] (I : X.IdealSheafData)
    {ι : Type} (W : ι → X.affineOpens) (V : ι → Y.affineOpens) (hW : ⨆ i, (W i).1 = ⊤)
    (h : ∀ i, (W i).1 = q ⁻¹ᵁ (V i).1)
    (hI : ∀ i, ∃ s : Set Γ(X, W i), Ideal.span s = I.ideal (W i) ∧
      s ⊆ Set.range (q.appLE (V i) (W i) (h i).le)) :
    (I.map q).comap q = I := by
  refine le_antisymm (I.comap_map_le q) (Scheme.IdealSheafData.le_of_iSup_eq_top W hW fun i ↦ ?_)
  obtain ⟨s, hs, hs'⟩ := hI i
  have h1 := (I.map q).le_map_comap q (V i)
  generalize (I.map q).comap q = K at h1 ⊢
  have h2 := h i
  revert s
  generalize_proofs h3
  revert h3 h2
  generalize W i = W'
  obtain ⟨W', hW'⟩ := W'
  intro h2 h3 s hs hs'
  dsimp only at h2
  subst h2
  rw [Scheme.IdealSheafData.ideal_map _ _ _ hW', Scheme.IdealSheafData.ideal_map _ _ _ hW'] at h1
  rw [← hs, Ideal.span_le]
  intro x hx
  obtain ⟨y, rfl⟩ := hs' hx
  have h4 : q.appLE (V i) (q ⁻¹ᵁ (V i).1) le_rfl y = (q.app (V i)).hom y := by
    rw [Scheme.Hom.appLE_eq_app]
  have h5 : (q.app (V i)).hom y ∈ I.ideal ⟨_, hW'⟩ := by
    rw [← h4, ← hs]; exact Ideal.subset_span hx
  have h6 : (q.app (V i)).hom y ∈ K.ideal ⟨_, hW'⟩ := h1 h5
  rw [← h4] at h6
  exact h6

variable {P : Scheme.{0}} (π : P ⟶ Spec (.of ℚ)) {F : Type} [Field F] [CharZero F]

theorem spec_comp (A : Subalgebra ℚ F) :
    Spec.map (CommRingCat.ofHom (algebraMap A F)) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ A)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ F)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

def proj (A : Subalgebra ℚ F) :
    pullback π (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) ⟶
      pullback π (Spec.map (CommRingCat.ofHom (algebraMap ℚ A))) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A F)))
    (by rw [Category.assoc, spec_comp, pullback.condition])

theorem proj_fst (A : Subalgebra ℚ F) : proj π A ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem proj_snd (A : Subalgebra ℚ F) : proj π A ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A F)) :=
  pullback.lift_snd _ _ _

theorem isPullback_proj (A : Subalgebra ℚ F) :
    IsPullback (proj π A) (pullback.snd _ _) (pullback.snd _ _)
      (Spec.map (CommRingCat.ofHom (algebraMap A F))) := by
  refine IsPullback.of_right ?_ (proj_snd π A) (IsPullback.of_hasPullback _ _)
  rw [proj_fst, spec_comp]
  exact IsPullback.of_hasPullback _ _

instance isAffineHom_proj (A : Subalgebra ℚ F) : IsAffineHom (proj π A) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (isPullback_proj π A).flip inferInstance

instance isAffineHom_fst {R : CommRingCat.{0}} (f : Spec R ⟶ Spec (.of ℚ)) :
    IsAffineHom (pullback.fst π f) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback π f).flip
    inferInstance

theorem preimage_eq (A : Subalgebra ℚ F) (U : P.Opens) :
    pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) ⁻¹ᵁ U =
      proj π A ⁻¹ᵁ (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap ℚ A))) ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, proj_fst]

theorem appLE_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (U V e) :
    f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h; rfl

theorem exists_finset (U : P.Opens) (hU : IsAffineOpen U)
    (x : Γ(pullback π (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))),
      pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) ⁻¹ᵁ U)) :
    ∃ s : Set F, s.Finite ∧ ∀ A : Subalgebra ℚ F, s ⊆ A →
      x ∈ ((proj π A).appLE _ _ (preimage_eq π A U).le).hom.range := by
  have H := IsPullback.of_hasPullback π (Spec.map (CommRingCat.ofHom (algebraMap ℚ F)))
  have h1 := CommRingCat.closure_range_union_range_eq_top_of_isPushout
    ((isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U) le_top le_top
      (UY := pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) ⁻¹ᵁ U) (by simp)).mp
      (isIso_pushoutSection_of_isAffineOpen H _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hU))
  have hx := h1.ge (Subring.mem_top x)
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨b, rfl⟩ | ⟨c, rfl⟩
    · refine ⟨∅, Set.finite_empty, fun A _ ↦
        ⟨(pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap ℚ A)))).appLE U _ le_rfl b, ?_⟩⟩
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, appLE_congr (proj_fst π A)]
    · refine ⟨{(Scheme.ΓSpecIso (.of F)).hom c}, Set.finite_singleton _, fun A hA ↦
        ⟨(pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap ℚ A)))).appLE ⊤ _ (by simp)
          ((Scheme.ΓSpecIso (.of A)).inv ⟨_, hA rfl⟩), ?_⟩⟩
      have h2 : (Spec.map (CommRingCat.ofHom (algebraMap A F))).appTop
          ((Scheme.ΓSpecIso (.of A)).inv ⟨_, hA rfl⟩) = c := by
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
        exact (Scheme.ΓSpecIso (.of F)).hom_inv_id_apply c
      have h3 := ((Scheme.Hom.appLE_comp_appLE (proj π A) (pullback.snd π _) ⊤ _ _ le_top
        (preimage_eq π A U).le).trans (appLE_congr (proj_snd π A) _ _ _)).trans
        (Scheme.Hom.comp_appLE _ _ _ _ _)
      exact (ConcreteCategory.congr_hom h3 _).trans (congrArg
        ((pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap ℚ F)))).appLE ⊤ _ le_top) h2)
  | zero => exact ⟨∅, Set.finite_empty, fun A _ ↦ zero_mem _⟩
  | one => exact ⟨∅, Set.finite_empty, fun A _ ↦ one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨t, ht, hy⟩ := hy
    exact ⟨s ∪ t, hs.union ht, fun A hA ↦ add_mem (hx A (Set.subset_union_left.trans hA))
      (hy A (Set.subset_union_right.trans hA))⟩
  | neg x _ hx =>
    obtain ⟨s, hs, hx⟩ := hx
    exact ⟨s, hs, fun A hA ↦ neg_mem (hx A hA)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨t, ht, hy⟩ := hy
    exact ⟨s ∪ t, hs.union ht, fun A hA ↦ mul_mem (hx A (Set.subset_union_left.trans hA))
      (hy A (Set.subset_union_right.trans hA))⟩

theorem exists_comap_map_eq [LocallyOfFiniteType π] [QuasiCompact π]
    (I : (pullback π (Spec.map (CommRingCat.ofHom (algebraMap ℚ F)))).IdealSheafData) :
    ∃ A : Subalgebra ℚ F, A.FG ∧ (I.map (proj π A)).comap (proj π A) = I := by
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨S, hS, hS'⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens (X := P) (U := ⊤)).mp
    isCompact_univ
  have : Finite S := hS
  have hN : IsLocallyNoetherian (pullback π (Spec.map (CommRingCat.ofHom (algebraMap ℚ F)))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  let W : S → (pullback π (Spec.map (CommRingCat.ofHom (algebraMap ℚ F)))).affineOpens :=
    fun U ↦ ⟨pullback.fst π _ ⁻¹ᵁ U.1.1, U.1.2.preimage _⟩
  have hfg : ∀ U, (I.ideal (W U)).FG := fun U ↦
    have := hN.component_noetherian (W U)
    IsNoetherian.noetherian _
  choose t ht using hfg
  choose s hs hs' using fun U : S ↦ exists_finset (F := F) π U.1.1 U.1.2
  have hfin : (⋃ U : S, ⋃ x ∈ t U, s U x).Finite :=
    Set.finite_iUnion fun U ↦ (t U).finite_toSet.biUnion fun x _ ↦ hs U x
  refine ⟨Algebra.adjoin ℚ (⋃ U : S, ⋃ x ∈ t U, s U x), Subalgebra.fg_def.mpr ⟨_, hfin, rfl⟩, ?_⟩
  refine comap_map_eq _ I W (fun U ↦ ⟨pullback.fst π _ ⁻¹ᵁ U.1.1, U.1.2.preimage _⟩) ?_
    (fun U ↦ preimage_eq π _ _) fun U ↦ ⟨t U, ht U, fun x hx ↦ hs' U x _ ?_⟩
  · refine Scheme.Hom.iSup_preimage_eq_top _ ?_
    rw [hS', iSup_subtype]
  · refine Set.Subset.trans ?_ Algebra.subset_adjoin
    exact Set.subset_iUnion_of_subset U (Set.subset_biUnion_of_mem (u := fun x ↦ s U x) hx)

end Subscheme

theorem exists_closed_model {P X : Scheme.{0}} (π : P ⟶ Spec (.of ℚ)) [LocallyOfFiniteType π] [QuasiCompact π]
    {F : Type} [Field F] [CharZero F] (e : X ⟶ pullback π (Spec.map (CommRingCat.ofHom (algebraMap ℚ F)))) [IsClosedImmersion e] :
    ∃ (A : Subalgebra ℚ F) (_ : A.FG) (Y : Scheme.{0}) (e₀ : Y ⟶ pullback π (Spec.map (CommRingCat.ofHom (algebraMap ℚ A))))
      (g : X ⟶ Y), IsClosedImmersion e₀ ∧
      IsPullback g (e ≫ pullback.snd _ _) (e₀ ≫ pullback.snd _ _) (Spec.map (CommRingCat.ofHom (algebraMap A F))) := by
  obtain ⟨A, hA, h⟩ := Subscheme.exists_comap_map_eq π e.ker
  rw [Scheme.IdealSheafData.map_ker] at h
  refine ⟨A, hA, _, (e ≫ Subscheme.proj π A).imageι, (e ≫ Subscheme.proj π A).toImage,
    inferInstance, ?_⟩
  refine (isPullback_of_isClosedImmersion e _ _ (Subscheme.proj π A) ?_ ?_).flip.paste_vert
    (Subscheme.isPullback_proj π A)
  · rw [Scheme.Hom.toImage_imageι]
  · rw [← h]
    congr 1
    exact Scheme.IdealSheafData.ker_subschemeι _

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
