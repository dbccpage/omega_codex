import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps
import Gln.Results.Clauses.Motives.ChowGeometry.GraphClosureLemmas

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

theorem st_graph (maps : St_maps) : St_graph := by
  intro κ _
  refine ⟨fun Y y U n σ hy w => ?_, fun d Z z U n σ hz ne w => ?_, fun T P _ _ ψ _ V O => Graph.exists_avoid ψ V O⟩
  · have := Space.isProper κ n
    have := LocallyOfFiniteType.isLocallyNoetherian y
    obtain ⟨B, c, s, hc, hs, dense, sq, snd, -⟩ := Graph.exists_closure y (Space.π κ n) U σ w
    refine ⟨B, c, s, hc, hs, dense, sq, snd, fun T _ g O ne h => Graph.exists_factor c g O ne fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x' : O.toScheme, O.ι x' = x := ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨u, hu⟩ := h (O.toScheme.residueField x) (O.toScheme.fromSpecResidueField x)
    have := congrArg (fun f => f (IsLocalRing.closedPoint _)) hu
    simp only [Scheme.Hom.comp_apply] at this
    refine ⟨_, this.trans (congrArg g ?_)⟩
    exact congrArg O.ι (O.toScheme.fromSpecResidueField_apply x _)
  · obtain ⟨int, ⟨m, e, he, rfl⟩, W, hW, smooth⟩ := hz
    have := Space.isProper κ n
    have := Space.isProper κ m
    have := LocallyOfFiniteType.isLocallyNoetherian (e ≫ Space.π κ m)
    obtain ⟨B, c, s, hc, hs, dense, sq, snd, red⟩ := Graph.exists_closure (e ≫ Space.π κ m) (Space.π κ n) U σ w
    obtain ⟨iso, fac⟩ := Graph.restrict_section sq
    have : Nonempty U.toScheme := ne
    have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    have := red inferInstance
    have : IrreducibleSpace B := by
      rw [irreducibleSpace_def, Set.top_eq_univ, ← dense.closure_eq, ← Set.image_univ]
      exact ((IrreducibleSpace.isIrreducible_univ _).image s s.continuous.continuousOn).closure
    have h : (c ≫ pullback.fst _ _) ≫ e ≫ Space.π κ m = (c ≫ pullback.snd _ _) ≫ Space.π κ n := by
      rw [Category.assoc, pullback.condition, Category.assoc]
    refine ⟨B, c ≫ pullback.fst _ _, c ≫ pullback.snd _ _, h, ⟨isIntegral_of_irreducibleSpace_of_isReduced B, ?_, ?_⟩, iso, ?_, ?_⟩
    · obtain ⟨k, hk, cl, -⟩ := (maps κ).2.1 B m n ((c ≫ pullback.fst _ _) ≫ e) (c ≫ pullback.snd _ _) (by rw [Category.assoc, h])
        ((m + 1) * n + m) ((finCongr (by ring)).trans (finProdFinEquiv (m := m + 1) (n := n + 1)).symm)
      refine ⟨_, k, cl ?_, by rw [hk.1, Category.assoc]⟩
      let j : pullback (e ≫ Space.π κ m) (Space.π κ n) ⟶ pullback (Space.π κ m) (Space.π κ n) :=
        pullback.lift (pullback.fst _ _ ≫ e) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
      have j₁ : j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e := pullback.lift_fst _ _ _
      have j₂ : j ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
      have : IsClosedImmersion j := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
        (IsPullback.of_bot (by rw [j₂]; exact IsPullback.of_hasPullback _ _) j₁.symm (IsPullback.of_hasPullback _ _)) he
      convert (inferInstance : IsClosedImmersion (c ≫ j)) using 1
      apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, j₁, j₂]
    · refine ⟨(c ≫ pullback.fst _ _) ⁻¹ᵁ (U ⊓ W), ?_, ?_⟩
      · obtain ⟨u⟩ := ne
        obtain ⟨x, hx⟩ := hW.inter_open_nonempty U U.isOpen ⟨u.1, u.2⟩
        refine ((c ≫ pullback.fst _ _) ⁻¹ᵁ (U ⊓ W)).isOpen.dense ⟨s ⟨x, hx.1⟩, ?_⟩
        change (s ≫ c ≫ pullback.fst _ _) ⟨x, hx.1⟩ ∈ U ⊓ W
        rw [sq.w]
        exact hx
      · have := Graph.isIso_le _ (inf_le_left : U ⊓ W ≤ U) iso
        have := smoothOfRelativeDimension_comp 0 d ((c ≫ pullback.fst _ _) ∣_ (U ⊓ W) ≫ Z.homOfLE (inf_le_right : U ⊓ W ≤ W))
          (W.ι ≫ e ≫ Space.π κ m)
        rwa [zero_add, Category.assoc, Scheme.homOfLE_ι_assoc, morphismRestrict_ι_assoc] at this
    · rw [← fac, Category.assoc, snd]
    · convert hc using 1
      apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd]

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem st_keep (graph : St_graph) : St_keep := by
  intro κ _ d Z Z' _ ρ φ _ m ⟨U, hU, iso⟩ ⟨V, hV, fin, et, card⟩
  have : IsIntegral (Space κ d) := DeRhamComparison.integral_proj κ d
  obtain ⟨V', le, ne, sub⟩ := (graph κ).2.2 Z _ φ V U hV hU et
  have := Graph.isIso_le ρ sub iso
  have := Graph.restrict_le @IsFinite φ le fin
  have := Graph.restrict_le @Etale φ le et
  refine ⟨V', ne, ?_, ?_, fun p hp hr => ?_⟩
  · rw [morphismRestrict_comp]
    exact inferInstanceAs (IsFinite (ρ ∣_ φ ⁻¹ᵁ V' ≫ φ ∣_ V'))
  · rw [morphismRestrict_comp]
    exact inferInstanceAs (Etale (ρ ∣_ φ ⁻¹ᵁ V' ≫ φ ∣_ V'))
  · rw [← card p hp (hr.trans le)]
    refine Nat.card_eq_of_bijective (fun x => ⟨x.1 ≫ ρ, by rw [Category.assoc, x.2]⟩) ((Function.bijective_iff_existsUnique _).mpr ?_)
    rintro ⟨x, rfl⟩
    obtain ⟨x', rfl, uniq⟩ := Graph.existsUnique_lift ρ U x (by
      rintro _ ⟨t, rfl⟩
      exact sub (hr ⟨t, rfl⟩))
    exact ⟨⟨x', (Category.assoc _ _ _).symm⟩, rfl, fun y hy => Subtype.ext (uniq y.1 (congrArg Subtype.val hy))⟩

end MainClauses.ArithmeticGeometry.Chow
