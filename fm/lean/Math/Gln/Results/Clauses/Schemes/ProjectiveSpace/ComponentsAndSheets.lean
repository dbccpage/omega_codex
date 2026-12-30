import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Sheets

variable {T : Scheme.{0}} {κ : Type} [Field κ] {d : ℕ}

theorem range_component (C : irreducibleComponents T) : Set.range (component C) = C.1 := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem isIntegral (C : irreducibleComponents T) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal (X := T) ⟨C.1, isClosed_of_mem_irreducibleComponents C.1 C.2⟩).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := T) ⟨C.1, isClosed_of_mem_irreducibleComponents C.1 C.2⟩
  have (U : I.subschemeCover.openCover.I₀) : IsReduced (I.subschemeCover.openCover.X U) :=
    (affine_isReduced_iff _).2 ((Ideal.isRadical_iff_quotient_reduced _).1 (PrimeSpectrum.isRadical_vanishingIdeal _))
  have := IsReduced.of_openCover _ I.subschemeCover.openCover
  have h : IsIrreducible (Set.range (component C)) := by rw [range_component]; exact C.2.1
  have : IrreducibleSpace (Set.range (component C)) := isIrreducible_iff_irreducibleSpace.1 h
  have : IrreducibleSpace I.subscheme :=
    (component C).isEmbedding.toHomeomorph.symm.surjective.irreducibleSpace (component C).isEmbedding.toHomeomorph.symm.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem eq_of_mem {x : T} (hx : IsDomain (T.presheaf.stalk x)) {C C' : irreducibleComponents T} (h : x ∈ C.1) (h' : x ∈ C'.1) : C = C' := by
  have irr : IsIrreducible (closure (Set.range (T.fromSpecStalk x))) := by
    rw [← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ (T.fromSpecStalk x).continuous.continuousOn).closure
  have key (C : irreducibleComponents T) (h : x ∈ C.1) : C.1 = closure (Set.range (T.fromSpecStalk x)) := by
    obtain ⟨η, hη⟩ := QuasiSober.sober C.2.1 (isClosed_of_mem_irreducibleComponents C.1 C.2)
    have sub : C.1 ⊆ closure (Set.range (T.fromSpecStalk x)) := by
      rw [← hη.def, Scheme.range_fromSpecStalk]
      exact closure_mono (Set.singleton_subset_iff.2 (hη.specializes h))
    exact sub.antisymm (C.2.2 irr sub)
  exact Subtype.ext ((key C h).trans (key C' h').symm)

theorem isDomain {t : T ⟶ Sp κ} {O : T.Opens} (h : SmoothOfRelativeDimension d (O.ι ≫ t)) {x : T} (hx : x ∈ O) :
    IsDomain (T.presheaf.stalk x) := by
  have := SmoothOfRelativeDimension.smooth d (O.ι ≫ t)
  obtain ⟨y, rfl⟩ : ∃ y : O.toScheme, O.ι y = x := ⟨⟨x, hx⟩, rfl⟩
  have := PerfectRingCohomology.T.stalk_dom (O.ι ≫ t) y
  exact (asIso (O.ι.stalkMap y)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _

theorem exists_mem (x : T) : ∃ C : irreducibleComponents T, x ∈ C.1 :=
  ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩

def complOtherComponents [Finite (irreducibleComponents T)] (C : irreducibleComponents T) : T.Opens :=
  ⟨(⋃ C' : {C' : irreducibleComponents T // C' ≠ C}, C'.1.1)ᶜ,
    (isClosed_iUnion_of_finite fun C' => isClosed_of_mem_irreducibleComponents _ C'.1.2).isOpen_compl⟩

theorem mem_complOtherComponents [Finite (irreducibleComponents T)] {C : irreducibleComponents T} {x : T} :
    x ∈ complOtherComponents C ↔ ∀ C' : irreducibleComponents T, x ∈ C'.1 → C' = C := by
  change x ∈ (⋃ C' : {C' : irreducibleComponents T // C' ≠ C}, C'.1.1)ᶜ ↔ _
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  exact ⟨fun h C' m => by_contra fun n => h ⟨C', n⟩ m, fun h C' m => C'.2 (h _ m)⟩

theorem mem_component_of_mem_own [Finite (irreducibleComponents T)] {C : irreducibleComponents T} {x : T} (h : x ∈ complOtherComponents C) : x ∈ C.1 := by
  obtain ⟨C', m⟩ := exists_mem x
  exact mem_complOtherComponents.1 h C' m ▸ m

theorem meets [Finite (irreducibleComponents T)] (C : irreducibleComponents T) {U : Set T} (h : Dense U) : ∃ x ∈ C.1, x ∈ U := by
  obtain ⟨η, hη⟩ := QuasiSober.sober C.2.1 (isClosed_of_mem_irreducibleComponents C.1 C.2)
  have m : η ∈ complOtherComponents C := mem_complOtherComponents.2 fun C' m => by
    have sub : C.1 ⊆ C'.1 := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.2 m) (isClosed_of_mem_irreducibleComponents _ C'.2)
    exact Subtype.ext (Set.Subset.antisymm (C.2.2 C'.2.1 sub) sub)
  obtain ⟨x, h1, h2⟩ := h.inter_open_nonempty _ (complOtherComponents C).2 ⟨η, m⟩
  exact ⟨x, mem_component_of_mem_own h1, h2⟩

theorem isOpenImmersion [Finite (irreducibleComponents T)] (C : irreducibleComponents T) {O : T.Opens}
    (h : ∀ x ∈ O, IsDomain (T.presheaf.stalk x)) : IsOpenImmersion ((component C ⁻¹ᵁ O).ι ≫ component C) := by
  have e : component C ⁻¹ᵁ O = component C ⁻¹ᵁ (O ⊓ complOtherComponents C) := by
    ext y
    refine ⟨fun m => ⟨m, mem_complOtherComponents.2 fun C' m' => eq_of_mem (h _ m) m' ?_⟩, fun m => m.1⟩
    exact (range_component C).le ⟨y, rfl⟩
  have (x : (O ⊓ complOtherComponents C).toScheme) : _root_.IsReduced ((O ⊓ complOtherComponents C).toScheme.presheaf.stalk x) := by
    have : IsDomain (T.presheaf.stalk ((O ⊓ complOtherComponents C).ι x)) := h x.1 x.2.1
    have := (asIso ((O ⊓ complOtherComponents C).ι.stalkMap x)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
    infer_instance
  have := isReduced_of_isReduced_stalk (O ⊓ complOtherComponents C).toScheme
  have : Surjective (component C ∣_ (O ⊓ complOtherComponents C)) := ⟨fun x => by
    obtain ⟨y, hy⟩ : x.1 ∈ Set.range (component C) := by rw [range_component]; exact mem_component_of_mem_own x.2.2
    refine ⟨⟨y, ?_⟩, Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hy)⟩
    change component C y ∈ O ⊓ complOtherComponents C
    rw [hy]
    exact x.2⟩
  have := isIso_of_isClosedImmersion_of_surjective (component C ∣_ (O ⊓ complOtherComponents C))
  rw [e, ← morphismRestrict_ι]
  infer_instance

theorem isOpenImmersion_restrict [Finite (irreducibleComponents T)] (C : irreducibleComponents T) {O : T.Opens}
    (h : ∀ x ∈ O, IsDomain (T.presheaf.stalk x)) : IsOpenImmersion (component C ∣_ O) := by
  have := isOpenImmersion C h
  rw [← morphismRestrict_ι] at this
  exact IsOpenImmersion.of_comp _ O.ι

theorem finite {t : T ⟶ Sp κ} (h : IsProjective t) : Finite (irreducibleComponents T) := by
  obtain ⟨n, e, he, rfl⟩ := h
  have := Space.isProper κ n
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace (e ≫ Space.π κ n)
  have : IsNoetherian T := { __ := LocallyOfFiniteType.isLocallyNoetherian (e ≫ Space.π κ n) }
  exact NoetherianSpace.finite_irreducibleComponents

theorem nonempty (C : irreducibleComponents T) {O : T.Opens} (h : ∃ x ∈ C.1, x ∈ O) : Nonempty (component C ⁻¹ᵁ O) := by
  obtain ⟨x, h1, h2⟩ := h
  rw [← range_component] at h1
  obtain ⟨y, rfl⟩ := h1
  exact ⟨⟨y, h2⟩⟩

theorem isPrime {t : T ⟶ Sp κ} (h : IsProjective t) {O : T.Opens} (smooth : SmoothOfRelativeDimension d (O.ι ≫ t))
    (C : irreducibleComponents T) (m : ∃ x ∈ C.1, x ∈ O) : IsPrime d (component C ≫ t) := by
  have := finite h
  have := isIntegral C
  obtain ⟨⟨y, hy⟩⟩ := nonempty C m
  obtain ⟨n, e, he, ht⟩ := h
  refine ⟨this, ⟨n, component C ≫ e, inferInstance, by rw [Category.assoc, ht]⟩, component C ⁻¹ᵁ O,
    (component C ⁻¹ᵁ O).2.dense ⟨y, hy⟩, ?_⟩
  have := isOpenImmersion_restrict C fun x => isDomain smooth
  have := smoothOfRelativeDimension_comp 0 d (component C ∣_ O) (O.ι ≫ t)
  rwa [zero_add, morphismRestrict_ι_assoc] at this

theorem baseChange {t : T ⟶ Sp κ} (h : IsPure d t) {L : Type} [Field L] (ρ : κ →+* L) : IsPure d (pullback.snd t (spectrumMap₂ ρ)) := by
  obtain ⟨⟨N, e, he, hf⟩, U, dense, smooth⟩ := h
  obtain ⟨m, hm, -⟩ := Space.exists_isPullback ρ N
  have square := IsPullback.of_hasPullback t (spectrumMap₂ ρ)
  have w : (pullback.fst t (spectrumMap₂ ρ) ≫ e) ≫ Space.π κ N = pullback.snd t (spectrumMap₂ ρ) ≫ Spec.map (CommRingCat.ofHom ρ) := by
    rw [Category.assoc, hf]
    exact square.w
  have top : IsPullback (pullback.fst t (spectrumMap₂ ρ)) (hm.lift _ _ w) e m :=
    IsPullback.of_bot (by rw [hm.lift_snd, hf]; exact square) (hm.lift_fst _ _ w).symm hm
  have : Subsingleton (Sp κ) := inferInstanceAs (Subsingleton (PrimeSpectrum κ))
  have : UniversallyOpen (spectrumMap₂ ρ) := inferInstance
  refine ⟨⟨N, hm.lift _ _ w, IsClosedImmersion.isStableUnderBaseChange.of_isPullback top he, hm.lift_snd _ _ w⟩,
    pullback.fst t (spectrumMap₂ ρ) ⁻¹ᵁ U, dense.preimage (pullback.fst t (spectrumMap₂ ρ)).isOpenMap, ?_⟩
  exact (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback
    ((isPullback_morphismRestrict (pullback.fst t (spectrumMap₂ ρ)) U).paste_vert square) smooth

theorem smooth_preimage (φ : T ⟶ Space κ d) (V : (Space κ d).Opens) [Etale (φ ∣_ V)] :
    SmoothOfRelativeDimension d ((φ ⁻¹ᵁ V).ι ≫ φ ≫ Space.π κ d) := by
  have : SmoothOfRelativeDimension d (Space.π κ d) := DeRhamComparison.smooth_proj κ d
  have := smoothOfRelativeDimension_comp 0 d ((φ ∣_ V) ≫ V.ι) (Space.π κ d)
  rwa [zero_add, morphismRestrict_ι, Category.assoc] at this

theorem etale {φ : T ⟶ Space κ d} (h : IsProjective (φ ≫ Space.π κ d)) (V : (Space κ d).Opens) [Etale (φ ∣_ V)]
    (C : irreducibleComponents T) : Etale ((component C ≫ φ) ∣_ V) := by
  have := finite h
  have := isOpenImmersion_restrict C fun x => isDomain (smooth_preimage φ V)
  rw [morphismRestrict_comp]
  exact inferInstanceAs (Etale (component C ∣_ (φ ⁻¹ᵁ V) ≫ φ ∣_ V))

end Sheets

open Sheets in
theorem st_sheets : SheetsOfFiniteMap := by
  intro κ _ d T
  refine ⟨fun φ V proj _ ne et => ?_, fun t h => ?_⟩
  · have := finite proj
    have smooth := smooth_preimage φ V
    refine ⟨⟨{ I := {C : irreducibleComponents T // ∃ x ∈ C.1, x ∈ φ ⁻¹ᵁ V}
               fin := Fintype.ofFinite _
               Z := _
               ι := fun C => component C.1
               prime := fun C => isPrime proj smooth C.1 C.2 },
      fun C => inferInstanceAs (IsClosedImmersion (component C.1)), V, ne, et, fun C => ⟨etale proj V C.1, nonempty C.1 C.2⟩, fun x hx => ?_⟩,
      fun dense => ⟨Fintype.ofFinite _, fun C => isPrime proj smooth C (meets C dense),
        fun C => inferInstanceAs (IsClosedImmersion (component C)), V, ne, et, fun C => ⟨etale proj V C, nonempty C (meets C dense)⟩, fun x hx => ?_⟩⟩
    · obtain ⟨C, m⟩ := exists_mem x
      exact ⟨⟨C, x, m, hx⟩, (range_component C).ge m, fun C' m' => Subtype.ext (eq_of_mem (isDomain smooth hx) ((range_component C'.1).le m') m)⟩
    · obtain ⟨C, m⟩ := exists_mem x
      exact ⟨C, (range_component C).ge m, fun C' m' => eq_of_mem (isDomain smooth hx) ((range_component C').le m') m⟩
  · have := finite h.1
    obtain ⟨U, dense, smooth⟩ := h.2
    refine ⟨this, fun C => isPrime h.1 smooth C (meets C dense), fun s C => ?_, fun L _ ρ => baseChange h ρ⟩
    have := SmoothOfRelativeDimension.smooth d t
    have := isOpenImmersion C (O := ⊤) fun x _ => PerfectRingCohomology.T.stalk_dom t x
    exact (MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion (Scheme.topIso _).hom _).1 this

end MainClauses.ArithmeticGeometry.Chow
