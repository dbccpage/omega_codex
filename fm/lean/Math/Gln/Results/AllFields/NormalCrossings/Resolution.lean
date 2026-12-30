import Gln.Results.AllFields.NormalCrossings.Crossings
import Gln.Results.AllFields.NormalCone.Statement
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothBaseChangeSNC

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties Hironaka AffineSpace MainClauses.ArithmeticGeometry.Resolution Scheme.IdealSheafData

namespace MainClauses.ArithmeticGeometry.Mixed

theorem smooth_reindex (S : Scheme.{0}) {ι σ : Type} [Finite σ] {τ : ι → σ} (inj : Function.Injective τ) : Smooth (reindex τ S) := by
  classical
  have sq : IsPullback (reindex (Subtype.val : {t // t ∉ Set.range τ} → σ) S) (reindex τ S) (𝔸({t // t ∉ Set.range τ}; S) ↘ S) (𝔸(ι; S) ↘ S) := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => homOfVector (c.snd ≫ 𝔸(ι; S) ↘ S)
      fun t => if h : t ∈ Set.range τ then c.snd.appTop (coord S h.choose) else c.fst.appTop (coord S ⟨t, h⟩)) (fun c => ?_) (fun c => ?_) fun c b h₁ h₂ => ?_⟩⟩
    · refine hom_ext (by rw [Category.assoc, reindex_over, homOfVector_over, c.condition]) fun t => ?_
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord, homOfVector_appTop_coord, dite_eq_right t.2]
    · refine hom_ext (by rw [Category.assoc, reindex_over, homOfVector_over]) fun a => ?_
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord, homOfVector_appTop_coord, dite_eq_left ⟨a, rfl⟩,
        inj (Exists.choose_spec (show τ a ∈ Set.range τ from ⟨a, rfl⟩))]
    · refine hom_ext (by rw [homOfVector_over, ← h₂, Category.assoc, reindex_over]) fun t => ?_
      rw [homOfVector_appTop_coord]
      split_ifs with h
      · rw [← h₂, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord, h.choose_spec]
      · rw [← h₁, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord]
  exact MorphismProperty.of_isPullback (P := @Smooth) sq inferInstance

theorem isCrossing {k : Type} [Field k] {Y : Scheme.{0}} {p : Y ⟶ Spec (.of k)} {n : ℕ} {D : Fin n → Y.IdealSheafData} (h : HasCharts p D) : IsCrossing p D := by
  intro x
  obtain ⟨U, hU, mem, m, c, I, τ, inj, no, so⟩ := h x
  have : IsAffine U := hU
  have := c.isEtale
  have := smooth_reindex (Spec (.of k)) (τ := fun a => ULift.up.{0} (τ a)) (ULift.up_injective.comp inj)
  refine ⟨U, ‹_›, U.ι, fun a => if q : a ∈ I then c.map.appTop (coord _ (ULift.up (τ ⟨a, q⟩))) else 1, ⟨⟨x, mem⟩, rfl⟩, inferInstance, fun a => ?_, I, fun a q => ?_,
    𝔸(I; Spec (.of k)), 𝔸(I; Spec (.of k)) ↘ Spec (.of k), coord _, c.map ≫ reindex (fun a => ULift.up.{0} (τ a)) _, fun T g s => ?_, ?_, inferInstance, fun a => ?_⟩
  · beta_reduce
    by_cases q : a ∈ I
    · rw [so ⟨a, q⟩, coordIdeal_top, Finset.coe_singleton, Set.image_singleton, dite_eq_left q]
    · rw [no a q, dite_eq_right q, Ideal.span_singleton_one]
      rfl
  · beta_reduce
    rw [dite_eq_right q]
    exact isUnit_one
  · exact ⟨homOfVector g s, ⟨homOfVector_over g s, homOfVector_appTop_coord g s⟩,
      fun b hb => hom_ext (hb.1.trans (homOfVector_over g s).symm) fun a => (hb.2 a).trans (homOfVector_appTop_coord g s a).symm⟩
  · rw [Category.assoc, reindex_over, c.comp_struct]
  · beta_reduce
    rw [dite_eq_left a.2]
    exact congrArg c.map.appTop (reindex_appTop_coord _ _ a)

theorem crossing : SchemeModifications.St_chart → St_Crossing := by
  intro chart κ _ _ A a N t W aff ne
  obtain ⟨hA, sm, X, f, i, _, hX, hf, rfl, -⟩ := chart κ A a N t aff
  have smU : SmoothOfRelativeDimension N ((i ''ᵁ W).ι ≫ f) := by
    have : SmoothOfRelativeDimension (0 + (0 + N)) ((i.isoImage W).inv ≫ W.ι ≫ i ≫ f) := inferInstance
    simpa using this
  obtain ⟨Y, σ, E, hY, var, iso, snc, eq⟩ := position (d := N) hf (i ''ᵁ W) (ne.image i)
  have := var.isProper
  have := var.1.smooth
  have : IsProper f := by
    obtain ⟨m, e, _, rfl⟩ := hf
    have := Space.isProper κ m
    infer_instance
  have : IsProper σ := .of_comp σ f
  have back : i ⁻¹ᵁ i ''ᵁ W = W := i.preimage_image_eq W
  have w : pullback.fst σ i ≫ σ ≫ f = pullback.snd σ i ≫ i ≫ f := pullback.condition_assoc ..
  have iso' : IsIso (pullback.snd σ i ∣_ W) := by
    rw [← back]
    have big := (isPullback_morphismRestrict (pullback.snd σ i) (i ⁻¹ᵁ i ''ᵁ W)).paste_vert (IsPullback.of_hasPullback σ i).flip
    rw [← morphismRestrict_ι i (i ''ᵁ W)] at big
    exact (big.of_bot' (isPullback_morphismRestrict σ _)).isIso_fst_of_isIso
  have : Nonempty (pullback σ i : Scheme.{0}) := ⟨(SchemeModifications.nonempty_preimage (pullback.snd σ i) W ne).choose⟩
  have pre : pullback.snd σ i ⁻¹ᵁ W = pullback.fst σ i ⁻¹ᵁ σ ⁻¹ᵁ i ''ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage, back]
  refine ⟨pullback σ i, pullback.snd σ i, _, (E.map fun D => D.comap (pullback.fst σ i)).get, isIntegral_of_isOpenImmersion (pullback.fst σ i),
    SchemeModifications.isRelProj var _ _ w, iso', ?_, Set.ext fun y => ?_⟩
  · rw [← w]
    exact isCrossing (hasCharts (coordinates_lemma24 _ _ E snc))
  · rw [pre, mem_iUnion_get]
    refine (eq (pullback.fst σ i y)).trans ⟨fun ⟨D, hD, h⟩ => ⟨_, List.mem_map_of_mem hD, mem_support_comap.2 h⟩, fun ⟨_, hD, h⟩ => ?_⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hD
    exact ⟨B, hB, mem_support_comap.1 h⟩

end MainClauses.ArithmeticGeometry.Mixed
