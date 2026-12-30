import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace
import Gln.Reciprocity.AllWeights.Schemes.SpreadingOut.Smoothness
import Gln.Reciprocity.AllWeights.Schemes.SpreadingOut.RelativeDimension

noncomputable section

open NumberField IsDedekindDomain Filter AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace GoodModelAlmostAllPrimes

theorem dominant_toImage {X P : Scheme.{0}} (g : X ⟶ P) : IsSchemeTheoreticallyDominant g.toImage := by
  refine ⟨(Scheme.isIso_subschemeι_iff_eq_bot _).mp ?_⟩
  refine IsClosedImmersion.isIso_of_ker_eq (g.toImage.imageι ≫ g.imageι) g.imageι _ rfl ?_
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι, ← Scheme.Hom.ker_comp,
    Scheme.Hom.toImage_imageι]

theorem isPullback_toImage {X P' P : Scheme.{0}} (e : X ⟶ P') (m : P' ⟶ P) [IsClosedImmersion e] [Flat m] [Mono m] [QuasiCompact m] :
    IsPullback (e ≫ m).toImage e (e ≫ m).imageι m := by
  have := dominant_toImage (e ≫ m)
  let j : X ⟶ pullback (e ≫ m).imageι m := pullback.lift (e ≫ m).toImage e (e ≫ m).toImage_imageι
  have fst : j ≫ pullback.fst _ _ = (e ≫ m).toImage := pullback.lift_fst _ _ _
  have snd : j ≫ pullback.snd _ _ = e := pullback.lift_snd _ _ _
  have sq : IsPullback (𝟙 X) j (e ≫ m).toImage (pullback.fst _ _) :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, fst]⟩
  have dom := IsSchemeTheoreticallyDominant.of_isPullback sq
  have : IsClosedImmersion (j ≫ pullback.snd _ _) := by rwa [snd]
  have : IsClosedImmersion j := IsClosedImmersion.of_comp_isClosedImmersion j (pullback.snd _ _)
  have : IsIso j := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr dom.ker_eq_bot
  exact IsPullback.of_iso_pullback ⟨(e ≫ m).toImage_imageι⟩ (asIso j) fst snd

theorem exists_factor {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {Y YB YC : Scheme.{0}} {g : Y ⟶ Spec (.of A)}
    {gB : YB ⟶ Spec (.of B)} {gC : YC ⟶ Spec (.of C)} {pB : YB ⟶ Y} {pC : YC ⟶ Y} {b : A →+* B} {c : A →+* C} {φ : B →+* C}
    (comp : φ.comp b = c) (sB : IsPullback pB gB g (Spec.map (CommRingCat.ofHom b)))
    (sC : IsPullback pC gC g (Spec.map (CommRingCat.ofHom c))) : ∃ p : YC ⟶ YB, IsPullback p gC gB (Spec.map (CommRingCat.ofHom φ)) := by
  rw [← comp, CommRingCat.ofHom_comp, Spec.map_comp] at sC
  refine ⟨sB.lift pC (gC ≫ Spec.map (CommRingCat.ofHom φ)) (by rw [sC.w, Category.assoc]), IsPullback.of_right ?_ (sB.lift_snd _ _ _) sB⟩
  rwa [sB.lift_fst]

end GoodModelAlmostAllPrimes

theorem IsVariety.eventually_model {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {d : ℕ} (h : IsVariety d f) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 k) in cofinite, ∀ φ : Localization.AtPrime w.asIdeal →+* k, (∀ a : 𝓞 k, φ (algebraMap (𝓞 k) _ a) = a) →
      ∃ (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of (Localization.AtPrime w.asIdeal))) (p : X ⟶ Y),
        IsVariety d f₀ ∧ IsPullback p f f₀ (Spec.map (CommRingCat.ofHom φ)) := by
  obtain ⟨hs, n, e, he, hf⟩ := h
  obtain ⟨m, sq, -⟩ := Space.exists_isPullback (algebraMap (𝓞 k) k) n
  have pre := IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 k)) (S := k)
  have flat : Flat (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 k) k))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat k (nonZeroDivisors (𝓞 k))))
  have : IsPreimmersion m := MorphismProperty.of_isPullback (P := @IsPreimmersion) sq.flip pre
  have : Flat m := MorphismProperty.of_isPullback (P := @Flat) sq.flip flat
  have : QuasiCompact m := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have square := (GoodModelAlmostAllPrimes.isPullback_toImage e m).paste_vert sq
  rw [show e ≫ Space.π k n = f from hf] at square
  have := Space.isProper (𝓞 k) n
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  obtain ⟨s, ne, smooth⟩ := exists_smooth_away (IsFractionRing.injective (𝓞 k) k) square
  have fin := Ideal.finite_factors (I := Ideal.span {s}) (by simpa using ne)
  filter_upwards [fin.compl_mem_cofinite] with w hw φ hφ
  have notMem : s ∈ w.asIdeal.primeCompl := fun mem => hw (Ideal.dvd_span_singleton.mpr mem)
  obtain ⟨m', sq', -⟩ := Space.exists_isPullback (algebraMap (𝓞 k) (Localization.AtPrime w.asIdeal)) n
  have square' := (IsPullback.of_hasPullback (e ≫ m).imageι m').paste_vert sq'
  obtain ⟨p, hp⟩ := GoodModelAlmostAllPrimes.exists_factor (φ := φ) (RingHom.ext hφ) square' square
  obtain ⟨r, hr⟩ := GoodModelAlmostAllPrimes.exists_factor
    (IsLocalization.Away.lift_comp (S := Localization.Away s) s
      (IsLocalization.map_units (Localization.AtPrime w.asIdeal) (⟨s, notMem⟩ : w.asIdeal.primeCompl)))
    (IsPullback.of_hasPullback _ _) square'
  have := MorphismProperty.of_isPullback (P := @Smooth) hr smooth
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective w.asIdeal.primeCompl x
    have zero := congrArg φ (IsLocalization.mk'_spec (Localization.AtPrime w.asIdeal) a b)
    rw [map_mul, hx, zero_mul, hφ] at zero
    obtain rfl : a = 0 := IsFractionRing.injective (𝓞 k) k (zero.symm.trans (map_zero _).symm)
    exact IsLocalization.mk'_zero b
  exact ⟨_, _, p, ⟨smoothOfRelativeDimension_of_generic inj hp, n, _, inferInstance, rfl⟩, hp⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
