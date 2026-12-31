import Mathlib

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Smooth

theorem isIso_stalkMap {X Y : Scheme.{0}} (p : X ⟶ Y) [Flat p] [SurjectiveOnStalks p] (x : X) :
    IsIso (p.stalkMap x) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, p.stalkMap_surjective x⟩
  have hflat := Flat.stalkMap p x
  algebraize [(p.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (p x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (p.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (p x)) (X.presheaf.stalk x)

theorem formallySmooth_iff {Y S S' : Scheme.{0}} (f : Y ⟶ S) (j : S' ⟶ S) [Flat j]
    [SurjectiveOnStalks j] (y : (pullback f j : Scheme.{0})) :
    ((pullback.snd f j).stalkMap y).hom.FormallySmooth ↔
      (f.stalkMap (pullback.fst f j y)).hom.FormallySmooth := by
  have : SurjectiveOnStalks (pullback.fst f j) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (self := SurjectiveOnStalks.stableUnderBaseChange) (IsPullback.of_hasPullback f j).flip
      inferInstance
  have h1 := isIso_stalkMap (pullback.fst f j) y
  have h2 := isIso_stalkMap j (pullback.snd f j y)
  have e1 : (f.stalkMap (pullback.fst f j y)).hom.FormallySmooth ↔
      ((pullback.fst f j ≫ f).stalkMap y).hom.FormallySmooth := by
    refine (RingHom.FormallySmooth.respectsIso.cancel_right_isIso _
      ((pullback.fst f j).stalkMap y)).symm.trans ?_
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    rfl
  have e2 : ((pullback.snd f j).stalkMap y).hom.FormallySmooth ↔
      ((pullback.snd f j ≫ j).stalkMap y).hom.FormallySmooth := by
    refine (RingHom.FormallySmooth.respectsIso.cancel_left_isIso
      (j.stalkMap (pullback.snd f j y)) _).symm.trans ?_
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    rfl
  have e3 : ∀ u v : pullback f j ⟶ S, u = v →
      ((u.stalkMap y).hom.FormallySmooth ↔ (v.stalkMap y).hom.FormallySmooth) := by
    rintro u v rfl
    rfl
  exact e2.trans ((e3 _ _ pullback.condition.symm).trans e1.symm)

end Smooth

variable {A F : Type} [CommRing A] [Field F] {a : A →+* F} {X Y : Scheme.{0}} {g : X ⟶ Y} {f : X ⟶ Spec (.of F)} {f₀ : Y ⟶ Spec (.of A)}

theorem exists_smooth_away [IsNoetherianRing A] (inj : Function.Injective a) [IsProper f₀]
    (square : IsPullback g f f₀ (Spec.map (CommRingCat.ofHom a))) [Smooth f] :
    ∃ s : A, s ≠ 0 ∧ Smooth (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))))) := by
  have : IsDomain A := inj.isDomain a
  let K := FractionRing A
  let b : K →+* F := IsFractionRing.lift inj
  have hb : b.comp (algebraMap A K) = a := by
    ext x
    exact IsFractionRing.lift_algebraMap inj x
  let j : Spec (.of K) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let i : Spec (.of F) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom b)
  have hij : Spec.map (CommRingCat.ofHom a) = i ≫ j := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hb]
  rw [hij] at square
  have jflat : Flat j := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors A))
  have jsurj : SurjectiveOnStalks j := by
    rw [SurjectiveOnStalks.Spec_iff]
    exact RingHom.surjectiveOnStalks_of_isLocalization (nonZeroDivisors A) K
  have sq : IsPullback (pullback.lift g (f ≫ i) (by simpa using square.w)) f
      (pullback.snd f₀ j) i :=
    IsPullback.of_right (by rw [pullback.lift_fst]; exact square) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback f₀ j)
  have hK : Smooth (pullback.snd f₀ j) := by
    refine MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip ⟨⟨?_, inferInstance⟩, inferInstance⟩
      inferInstance
    exact ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have hclosed : IsClosed (f₀ '' (f₀.smoothLocus : Set Y)ᶜ) :=
    f₀.isClosedMap _ f₀.smoothLocus.2.isClosed_compl
  let η : PrimeSpectrum A := j (Classical.arbitrary _)
  have hη : η ∈ (f₀ '' (f₀.smoothLocus : Set Y)ᶜ)ᶜ := by
    rintro ⟨y, hy, hyη⟩
    obtain ⟨z, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f₀) (g := j) y _ hyη
    refine hy ((Smooth.formallySmooth_iff f₀ j z).mp ?_)
    exact (pullback.snd f₀ j).smoothLocus_eq_top.ge (Set.mem_univ z)
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hη hclosed.isOpen_compl
  refine ⟨s, ?_, ?_⟩
  · rintro rfl
    exact hs η.asIdeal.zero_mem
  · rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
    rintro z -
    rw [Scheme.Hom.mem_smoothLocus, Smooth.formallySmooth_iff]
    by_contra hz
    refine hsub ?_ ⟨_, hz, rfl⟩
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
      ← PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
    exact ⟨_, rfl⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
