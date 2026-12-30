import Mathlib

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Dimension

theorem eq_of_isStandardSmooth {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {φ : R →+* S} {n m : ℕ} (hn : φ.IsStandardSmoothOfRelativeDimension n)
    (hm : φ.IsStandardSmoothOfRelativeDimension m) : n = m := by
  letI := φ.toAlgebra
  have h1 : Algebra.IsStandardSmoothOfRelativeDimension n R S := hn
  have h2 : Algebra.IsStandardSmoothOfRelativeDimension m R S := hm
  have e1 := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := R) (S := S) n
  have e2 := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := R) (S := S) m
  exact_mod_cast e1.symm.trans e2

theorem eq_of_locally {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {φ : R →+* S} {n m : ℕ} (hn : φ.IsStandardSmoothOfRelativeDimension n)
    (hm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension m) φ) : n = m := by
  obtain ⟨s, hs, h⟩ := hm
  obtain ⟨t, ht, hnil⟩ : ∃ t ∈ s, ¬ IsNilpotent t := by
    by_contra! H
    have hle : Ideal.span s ≤ nilradical S := Ideal.span_le.mpr fun t ht => H t ht
    have h1 : IsNilpotent (1 : S) := hle (hs ▸ Submodule.mem_top)
    exact not_isNilpotent_one h1
  have : Nontrivial (Localization.Away t) := by
    rw [← not_subsingleton_iff_nontrivial,
      IsLocalization.subsingleton_iff (M := Submonoid.powers t)]
    exact hnil
  have h0 := (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
    (Rᵣ := Localization.Away t) t).comp hn
  rw [zero_add] at h0
  exact eq_of_isStandardSmooth h0 (h t ht)

theorem eq_of_smooth {W Z : Scheme.{0}} {p : W ⟶ Z} (w : W) {n m : ℕ}
    (hn : SmoothOfRelativeDimension n p) (hm : SmoothOfRelativeDimension m p) : n = m := by
  obtain ⟨U, hU, V, hV, hw, e, h⟩ := hn.exists_isStandardSmoothOfRelativeDimension w
  have : Nonempty V := ⟨⟨w, hw⟩⟩
  exact eq_of_locally h
    (HasRingHomProperty.appLE (@SmoothOfRelativeDimension m) p hm ⟨U, hU⟩ ⟨V, hV⟩ e)

theorem smooth_ι_comp {W Z : Scheme.{0}} {p : W ⟶ Z} {U : Z.Opens} (hU : IsAffineOpen U)
    {V : W.Opens} (hV : IsAffineOpen V) (e : V ≤ p ⁻¹ᵁ U) {n : ℕ}
    (h : (p.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (V.ι ≫ p) := by
  have : IsAffine _ := hU
  have : IsAffine _ := hV
  have : SmoothOfRelativeDimension n (p.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_respectsIso.arrow_mk_iso_iff
        (arrowResLEAppIso p U V e)).mpr h)
  rw [← Scheme.Hom.resLE_comp_ι p e]
  exact smoothOfRelativeDimension_comp n 0 _ _

end Dimension

variable {A F : Type} [CommRing A] [Field F] {a : A →+* F} {X Y : Scheme.{0}} {g : X ⟶ Y} {f : X ⟶ Spec (.of F)} {f₀ : Y ⟶ Spec (.of A)}

theorem smoothOfRelativeDimension_of_generic (inj : Function.Injective a) [Smooth f₀]
    (square : IsPullback g f f₀ (Spec.map (CommRingCat.ofHom a))) {d : ℕ} [SmoothOfRelativeDimension d f] :
    SmoothOfRelativeDimension d f₀ := by
  refine ⟨fun y => ?_⟩
  obtain ⟨U, hU, V, hV, hy, e, h⟩ := Smooth.exists_isStandardSmooth f₀ y
  obtain ⟨n, hn⟩ : ∃ n, (f₀.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n := by
    letI := (f₀.appLE U V e).hom.toAlgebra
    obtain ⟨_, _, _, _, ⟨P⟩⟩ := h
    exact ⟨_, P.isStandardSmoothOfRelativeDimension rfl⟩
  have hV' := Dimension.smooth_ι_comp hU hV e hn
  have sq := (IsPullback.of_hasPullback V.ι g).paste_vert square
  have h1 : SmoothOfRelativeDimension n (pullback.snd V.ι g ≫ f) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback sq hV'
  have h2 : SmoothOfRelativeDimension (0 + d) (pullback.snd V.ι g ≫ f) :=
    smoothOfRelativeDimension_comp 0 d _ _
  have dense : DenseRange (Spec.map (CommRingCat.ofHom a)) := by
    refine (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical a).mpr ?_
    rw [(RingHom.injective_iff_ker_eq_bot a).mp inj]
    exact bot_le
  obtain ⟨q, v, hv⟩ := dense.exists_mem_open (V.ι ≫ f₀).isOpenMap.isOpen_range
    ⟨_, ⟨y, hy⟩, rfl⟩
  obtain ⟨w, -⟩ := Scheme.exists_preimage_of_isPullback sq v q hv
  obtain rfl : n = d := (Dimension.eq_of_smooth w h1 h2).trans (zero_add d)
  exact ⟨U, hU, V, hV, hy, e, hn⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
