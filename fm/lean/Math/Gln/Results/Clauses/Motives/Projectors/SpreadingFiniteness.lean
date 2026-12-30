import Gln.Results.Clauses.Motives.Projectors.Steps
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter UnitarySimilitudeShimura

namespace MainClauses.ArithmeticGeometry.Projector

namespace Finite

variable {Z Y Z' Y' : Scheme.{0}} {a : Z ⟶ Y} {b : Z' ⟶ Y'} {p : Z' ⟶ Z} {q : Y' ⟶ Y}

theorem finite_fibre_of_baseChange (h : IsPullback p b a q) (t : Y') (ht : (b ⁻¹' {t}).Finite) : (a ⁻¹' {q t}).Finite := by
  refine (ht.image p).subset fun x hx => ?_
  obtain ⟨w, h1, h2⟩ := Scheme.exists_preimage_of_isPullback h x t hx
  exact ⟨w, h2, h1⟩

theorem isOpen_finite_fibre (a : Z ⟶ Y) [IsProper a] : IsOpen {t : Y | (a ⁻¹' {t}).Finite} := by
  rw [isOpen_iff_forall_mem_open]
  intro t ht
  obtain ⟨V, hV, fin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton a t ht
  exact ⟨V, fun u hu => finite_fibre_of_baseChange (isPullback_morphismRestrict a V).flip (⟨u, hu⟩ : V)
    ((a ∣_ V).finite_preimage_singleton _), V.isOpen, hV⟩

theorem isFinite_baseChange [IsProper a] (h : IsPullback p b a q) (inj : Function.Injective p)
    (fin : ∀ t, (a ⁻¹' {q t}).Finite) : IsFinite b := by
  have : IsProper b := MorphismProperty.of_isPullback (P := @IsProper) h ‹_›
  have : LocallyQuasiFinite b := by
    refine locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun t => ((fin t).preimage inj.injOn).subset fun w hw => ?_
    obtain rfl : b w = t := hw
    change a (p w) = q (b w)
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
  exact .of_isProper_of_locallyQuasiFinite b

theorem exists_away {A F : Type} [CommRing A] [Field F] (φ : A →+* F) {z : Z ⟶ Sp A} {y : Y ⟶ Sp A} (h : a ≫ y = z) [IsProper a] [IsProper y]
    [IsFinite (bcMap φ a h)] : ∃ s : A, s ≠ 0 ∧ ∀ t : Y, s ∉ PrimeSpectrum.asIdeal (R := A) (y t) → (a ⁻¹' {t}).Finite := by
  have hclosed : IsClosed (y '' {t : Y | (a ⁻¹' {t}).Finite}ᶜ) := y.isClosedMap _ (isOpen_finite_fibre a).isClosed_compl
  let η : PrimeSpectrum A := spectrumMap₂ φ (Classical.arbitrary _)
  have hη : η ∈ (y '' {t : Y | (a ⁻¹' {t}).Finite}ᶜ)ᶜ := by
    rintro ⟨t, ht, htη⟩
    obtain ⟨w, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := y) (g := spectrumMap₂ φ) t _ htη
    exact ht (finite_fibre_of_baseChange (ShimuraTowerCohomology.bcMap_isPullback a h) w ((bcMap φ a h).finite_preimage_singleton w))
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hη hclosed.isOpen_compl
  refine ⟨s, ?_, fun t ht => ?_⟩
  · rintro rfl
    exact hs η.asIdeal.zero_mem
  · by_contra hn
    exact hsub ht ⟨t, hn, rfl⟩

end Finite

theorem st_finite : St_finite := by
  intro k _ Z Y z y a h hz hy hk
  have : IsProper (a ≫ y) := h ▸ hz
  have : IsProper a := .of_comp a y
  obtain ⟨s, hs, fin⟩ := Finite.exists_away (algebraMap (𝓞 k) k) h
  refine (Ideal.finite_factors (I := Ideal.span {s}) (by simpa using hs)).eventually_cofinite_notMem.mono fun v hv => ?_
  have hv' : s ∉ v.asIdeal := fun m => hv (Ideal.dvd_span_singleton.mpr m)
  have : IsPreimmersion (spectrumMap₂ (algebraMap (𝓞 k) (LocalizedIntegers v))) := IsPreimmersion.of_isLocalization v.asIdeal.primeCompl
  refine Finite.isFinite_baseChange (ShimuraTowerCohomology.bcMap_isPullback a h) (pullback.fst z _).isEmbedding.injective fun t => fin _ ?_
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  generalize pullback.snd y (spectrumMap₂ (algebraMap (𝓞 k) (LocalizedIntegers v))) t = P
  intro m
  have m' : algebraMap (𝓞 k) (LocalizedIntegers v) s ∈ PrimeSpectrum.asIdeal (R := LocalizedIntegers v) P := m
  exact (PrimeSpectrum.isPrime (R := LocalizedIntegers v) P).ne_top
    (Ideal.eq_top_of_isUnit_mem _ m' (IsLocalization.map_units (LocalizedIntegers v) (⟨s, hv'⟩ : v.asIdeal.primeCompl)))

end MainClauses.ArithmeticGeometry.Projector
