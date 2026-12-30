import Gln.Results.AllFields.DeRham.UnionDefs
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.RestrictionOfScalars
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

theorem range_of_isPullback {P X Y Z : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) :
    Set.range b = g ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨a x, by rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback h x y hx
    exact ⟨z, hz⟩

theorem stable : St_Stable where
  proj f := by
    rintro ⟨Y, g, d, e, 𝒯, ⟨-, N, n, hn, base⟩, he, rfl, -⟩
    exact ⟨N, e ≫ n, inferInstance, by rw [Functor.π_eq, Category.assoc, base]⟩
  bc f a f' j sq := by
    rintro ⟨Y, g, d, e, 𝒯, hg, he, rfl, fin, inf, sm, un⟩
    have hm := IsPullback.of_hasPullback g (UnitarySimilitudeShimura.spectrumMap₂ a)
    have w : (j ≫ e) ≫ g = f' ≫ UnitarySimilitudeShimura.spectrumMap₂ a := by rw [Category.assoc, sq.w]
    have top : IsPullback j (hm.lift _ _ w) e (pullback.fst g (UnitarySimilitudeShimura.spectrumMap₂ a)) :=
      IsPullback.of_bot (by rw [hm.lift_snd]; exact sq) (hm.lift_fst _ _ w).symm hm
    refine ⟨_, _, d, hm.lift _ _ w, (fun T => pullback.fst g (UnitarySimilitudeShimura.spectrumMap₂ a) ⁻¹' T) '' 𝒯, hg.baseChange hm,
      IsClosedImmersion.isStableUnderBaseChange.of_isPullback top he, hm.lift_snd _ _ w, fin.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩
      exact ⟨_, inf hT hT', rfl⟩
    · rintro _ ⟨T, hT, rfl⟩
      obtain ⟨Z, i, c, hi, hZ, rfl⟩ := sm T hT
      have s := IsPullback.of_hasPullback i (pullback.fst g (UnitarySimilitudeShimura.spectrumMap₂ a))
      exact ⟨_, pullback.snd i _, c, inferInstance, hZ.baseChange (s.paste_vert hm), range_of_isPullback s⟩
    · rw [range_of_isPullback top, un, Set.preimage_sUnion, Set.sUnion_image]
  restrict f := by
    rintro ⟨Y, g, d, e, 𝒯, hg, he, rfl, fin, inf, sm, un⟩
    refine ⟨Y, _, d, e, 𝒯, isVariety_restrict hg, he, (Category.assoc ..).symm, fin, inf, fun T hT => ?_, un⟩
    obtain ⟨Z, i, c, hi, hZ, e⟩ := sm T hT
    exact ⟨Z, i, c, hi, by rw [← Category.assoc]; exact isVariety_restrict hZ, e⟩

end MainClauses.ArithmeticGeometry.Mixed.Dr
