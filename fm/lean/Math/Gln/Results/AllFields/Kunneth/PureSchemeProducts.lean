import Gln.Results.Clauses.Motives.CorrespondenceRing.ChowMain
import Gln.Results.Clauses.Motives.ChowCorrespondences.GradedGaloisDescent

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Kun

theorem components {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] {a : W → X} {b : W → Y} (ha : Continuous a) (hb : Continuous b)
    (onto : ∀ x y, ∃ w, a w = x ∧ b w = y) (irr : ∀ (C : irreducibleComponents X) (D : irreducibleComponents Y), _root_.IsIrreducible (a ⁻¹' C.1 ∩ b ⁻¹' D.1)) :
    ∃ σ : irreducibleComponents X × irreducibleComponents Y ≃ irreducibleComponents W, ∀ p, (σ p).1 = a ⁻¹' p.1.1 ∩ b ⁻¹' p.2.1 := by
  have l (C : irreducibleComponents X) (D : irreducibleComponents Y) : a '' (a ⁻¹' C.1 ∩ b ⁻¹' D.1) = C.1 ∧ b '' (a ⁻¹' C.1 ∩ b ⁻¹' D.1) = D.1 := by
    refine ⟨(Set.image_subset_iff.2 Set.inter_subset_left).antisymm fun x hx => ?_, (Set.image_subset_iff.2 Set.inter_subset_right).antisymm fun y hy => ?_⟩
    · obtain ⟨y, hy⟩ := D.2.1.1
      obtain ⟨w, rfl, rfl⟩ := onto x y
      exact ⟨w, ⟨hx, hy⟩, rfl⟩
    · obtain ⟨x, hx⟩ := C.2.1.1
      obtain ⟨w, rfl, rfl⟩ := onto x y
      exact ⟨w, ⟨hx, hy⟩, rfl⟩
  refine ⟨.ofBijective (fun p => ⟨_, irr p.1 p.2, fun T hT le => Set.subset_inter
    (Set.image_subset_iff.1 (p.1.2.2 (hT.image a ha.continuousOn) ((l p.1 p.2).1.ge.trans (Set.image_mono le))))
    (Set.image_subset_iff.1 (p.2.2.2 (hT.image b hb.continuousOn) ((l p.1 p.2).2.ge.trans (Set.image_mono le))))⟩) ⟨fun p q e => ?_, fun T => ?_⟩, fun _ => rfl⟩
  · have e : a ⁻¹' p.1.1 ∩ b ⁻¹' p.2.1 = a ⁻¹' q.1.1 ∩ b ⁻¹' q.2.1 := congrArg Subtype.val e
    exact Prod.ext (Subtype.ext (by rw [← (l p.1 p.2).1, e, (l _ _).1])) (Subtype.ext (by rw [← (l p.1 p.2).2, e, (l _ _).2]))
  · obtain ⟨C, hC, c⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ (T.2.1.image a ha.continuousOn)
    obtain ⟨D, hD, d⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ (T.2.1.image b hb.continuousOn)
    have le := Set.subset_inter (Set.image_subset_iff.1 c) (Set.image_subset_iff.1 d)
    exact ⟨(⟨C, hC⟩, ⟨D, hD⟩), Subtype.ext ((T.2.2 (irr ⟨C, hC⟩ ⟨D, hD⟩) le).antisymm le)⟩

variable {κ : Type} [Field κ] {W X Y X' Y' : Scheme.{0}} {f : X ⟶ Sp κ} {g : Y ⟶ Sp κ} {a : W ⟶ X} {b : W ⟶ Y} (sq : IsPullback a b f g) {d e : ℕ}
include sq

theorem exists_map (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] {i : X' ⟶ X} {j : Y' ⟶ Y} (hi : P i) (hj : P j) :
    ∃ m : pullback (i ≫ f) (j ≫ g) ⟶ W, P m ∧ m ≫ a = pullback.fst _ _ ≫ i ∧ m ≫ b = pullback.snd _ _ ≫ j ∧ Set.range m = a ⁻¹' Set.range i ∩ b ⁻¹' Set.range j := by
  refine ⟨pullback.map _ _ f g i j (𝟙 _) (Category.comp_id _) (Category.comp_id _) ≫ sq.isoPullback.inv,
    (P.cancel_right_of_respectsIso _ _).2 (P.pullbackMap hi hj rfl rfl), by rw [Category.assoc, sq.isoPullback_inv_fst, pullback.lift_fst],
    by rw [Category.assoc, sq.isoPullback_inv_snd, pullback.lift_snd], ?_⟩
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Pullback.range_map, ← sq.isoPullback_inv_fst, ← sq.isoPullback_inv_snd]
  exact Set.image_preimage_eq (a ⁻¹' Set.range i ∩ b ⁻¹' Set.range j) sq.isoPullback.inv.surjective

theorem projective (hf : IsProjective f) (hg : IsProjective g) : IsProjective (a ≫ f) := by
  obtain ⟨n, m, _, hm⟩ := Model.product st_maps hf hg
  exact ⟨n, sq.isoPullback.hom ≫ m, inferInstance, by rw [Category.assoc, hm, sq.isoPullback_hom_snd_assoc, sq.w]⟩

theorem smooth (hf : SmoothOfRelativeDimension d f) (hg : SmoothOfRelativeDimension e g) : SmoothOfRelativeDimension (d + e) (a ≫ f) := by
  have : SmoothOfRelativeDimension d b := MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) sq hf
  rw [sq.w]
  infer_instance

theorem variety (hf : IsVariety d f) (hg : IsVariety e g) : IsVariety (d + e) (a ≫ f) := ⟨smooth sq hf.1 hg.1, projective sq hf.2 hg.2⟩

theorem pure (hf : IsPure d f) (hg : IsPure e g) : IsPure (d + e) (a ≫ f) := by
  obtain ⟨U, hU, s⟩ := hf.2
  obtain ⟨V, hV, t⟩ := hg.2
  obtain ⟨m, (_ : IsOpenImmersion m), ma, -, r⟩ := exists_map sq @IsOpenImmersion (i := U.ι) (j := V.ι) inferInstance inferInstance
  have : UniversallyOpen a := MorphismProperty.of_isPullback (P := @UniversallyOpen) sq.flip inferInstance
  have : UniversallyOpen b := MorphismProperty.of_isPullback (P := @UniversallyOpen) sq inferInstance
  refine ⟨projective sq hf.1 hg.1, m.opensRange, ?_, ?_⟩
  · rw [Scheme.Hom.coe_opensRange, r, U.range_ι, V.range_ι]
    exact (hU.preimage a.isOpenMap).inter_of_isOpen_left (hV.preimage b.isOpenMap) (U.2.preimage a.continuous)
  · have := smooth (IsPullback.of_hasPullback _ _) s t
    rw [← m.isoOpensRange_inv_comp, Category.assoc, reassoc_of% ma, ← zero_add (d + e)]
    infer_instance

theorem exists_equiv [IsAlgClosed κ] (hf : IsPure d f) (hg : IsPure e g) : ∃ σ : irreducibleComponents X × irreducibleComponents Y ≃ irreducibleComponents W,
    ∀ p : irreducibleComponents X × irreducibleComponents Y, ∃ ε : pullback (component (Z := X) p.1 ≫ f) (component (Z := Y) p.2 ≫ g) ⟶ _, IsIso ε ∧
      ε ≫ component (Z := W) (σ p) ≫ a = pullback.fst (component p.1 ≫ f) (component p.2 ≫ g) ≫ component p.1 ∧
      ε ≫ component (Z := W) (σ p) ≫ b = pullback.snd (component p.1 ≫ f) (component p.2 ≫ g) ≫ component p.2 := by
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion.{0} := ⟨fun f g _ _ => inferInstanceAs (IsClosedImmersion (f ≫ g))⟩
  choose m cl ma mb r using fun (C : irreducibleComponents X) (D : irreducibleComponents Y) =>
    exists_map sq @IsClosedImmersion (inferInstance : IsClosedImmersion (component C)) (inferInstance : IsClosedImmersion (component D))
  simp only [Sheets.range_component] at r
  have int (C D) := (Product.isPrime st_maps (((st_sheets κ d X).2 f hf).2.1 C) (((st_sheets κ e Y).2 g hg).2.1 D)).1
  obtain ⟨σ, hσ⟩ := components a.continuous b.continuous (fun x y => Scheme.exists_preimage_of_isPullback sq x y (Subsingleton.elim (α := PrimeSpectrum κ) _ _)) fun C D => by
    rw [← r, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (m C D).continuous.continuousOn
  refine ⟨σ, fun p => ?_⟩
  have : IsClosedImmersion (m p.1 p.2) := cl _ _
  obtain ⟨ε, iso, h⟩ := GradedGaloisDescent.iso_component (m p.1 p.2) (σ p) ((r _ _).trans (hσ p).symm)
  exact ⟨ε, iso, by rw [reassoc_of% h, ma], by rw [reassoc_of% h, mb]⟩

end MainClauses.ArithmeticGeometry.Chow.Tensor.Kun
