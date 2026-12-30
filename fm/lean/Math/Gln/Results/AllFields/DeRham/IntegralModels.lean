import Gln.Results.AllFields.DeRham.UnionDefs
import Gln.Reciprocity.AllWeights.Schemes.Bertini.GoodModels
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

section

variable {p : ℕ} [Fact p.Prime] {P P' X : Scheme.{0}} {π : P ⟶ Spec (.of ℤ_[p])} {π' : P' ⟶ Spec (.of ℚ_[p])} {m : P' ⟶ P}

theorem Model.generic (q : Spec (.of ℤ_[p])) (h : (p : ℤ_[p]) ∉ q.asIdeal) :
    ∃ y, q = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])) y := by
  have e : q.asIdeal = ⊥ := by
    by_contra e
    have e' : q.asIdeal = Ideal.span {(p : ℤ_[p])} :=
      (IsLocalRing.eq_maximalIdeal (R := ℤ_[p]) (Ideal.IsPrime.isMaximal (R := ℤ_[p]) q.isPrime e)).trans PadicInt.maximalIdeal_eq_span_p
    exact h (e' ▸ Ideal.mem_span_singleton_self _)
  exact ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ_[p]), PrimeSpectrum.ext
    (e.trans (Ideal.comap_bot_of_injective (algebraMap ℤ_[p] ℚ_[p]) (IsFractionRing.injective ℤ_[p] ℚ_[p])).symm)⟩

theorem Model.pre (sq : IsPullback m π' π (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])))) : IsPreimmersion m :=
  MorphismProperty.of_isPullback (P := @IsPreimmersion) sq.flip (IsPreimmersion.of_isLocalization (nonZeroDivisors ℤ_[p]) (S := ℚ_[p]))

theorem Model.closure (sq : IsPullback m π' π (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])))) (i : X ⟶ P') [IsClosedImmersion i] :
    ∃ (X₀ : Scheme.{0}) (c : X₀ ⟶ P) (j : X ⟶ X₀), IsPullback j (i ≫ π') (c ≫ π) (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))) ∧
      Cuts π (Set.range (i ≫ m)) c := by
  have flat : Flat (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])))
  have := Model.pre sq
  have : Flat m := MorphismProperty.of_isPullback (P := @Flat) sq.flip flat
  have : QuasiCompact m := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have top := GoodModelAlmostAllPrimes.isPullback_toImage i m
  refine ⟨_, (i ≫ m).imageι, _, top.paste_vert sq, inferInstance, fun x hx => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(i ≫ m).toImage z, by rw [← Scheme.Hom.comp_apply, top.w]⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Model.generic _ hx
    obtain ⟨x', rfl, -⟩ := Scheme.exists_preimage_of_isPullback sq x y hy
    obtain ⟨w, -, rfl⟩ := Scheme.exists_preimage_of_isPullback top z x' hz
    exact ⟨w, Scheme.Hom.comp_apply ..⟩

theorem Model.special (π : P ⟶ Spec (.of ℤ_[p])) : IsClosed {x : P | (p : ℤ_[p]) ∈ (π x).asIdeal} := by
  have h : IsClosed {q : PrimeSpectrum ℤ_[p] | (p : ℤ_[p]) ∈ q.asIdeal} := by
    convert PrimeSpectrum.isClosed_zeroLocus {(p : ℤ_[p])}
    ext q
    simp
  exact h.preimage π.continuous

end

theorem model : St_Model := by
  rintro p _ E _ ⟨Y, g, d, e, 𝒯, ⟨-, N, n, hn, base⟩, he, rfl, fin, inf, sm, un⟩
  obtain ⟨m, sq, -⟩ := Space.exists_isPullback (algebraMap ℤ_[p] ℚ_[p]) N
  obtain rfl : n ≫ Space.π ℚ_[p] N = g := base
  have := Model.pre sq
  obtain ⟨E₀, c, j, s, hc, cut⟩ := Model.closure sq (e ≫ n)
  refine ⟨N, E₀, c, j, (fun T => (n ≫ m) '' T ∪ {x | (p : ℤ_[p]) ∈ (Space.π ℤ_[p] N x).asIdeal}) '' 𝒯, ?_⟩
  rw [show ProjSpace.π ℤ_[p] N = Space.π ℤ_[p] N from Functor.π_eq _ _]
  refine ⟨by rwa [Category.assoc] at s, ⟨fin.image _, ?_, ?_⟩, hc, fun x hx => ?_⟩
  · rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩
    refine ⟨_, inf hT hT', ?_⟩
    simp only [Set.inf_eq_inter]
    rw [Set.image_inter (n ≫ m).isEmbedding.injective, Set.inter_union_distrib_right]
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨Z, i, a, hi, ⟨hZ, -⟩, rfl⟩ := sm T hT
    obtain ⟨Z₀, b, k, s', hb, cut'⟩ := Model.closure sq (i ≫ n)
    have im : (n ≫ m) '' Set.range i = Set.range ((i ≫ n) ≫ m) := by
      rw [Category.assoc, Scheme.Hom.comp_base i, TopCat.coe_comp, Set.range_comp]
    refine ⟨a, ?_, Z₀, b, ⟨hb, fun x hx => ?_⟩, ?_⟩
    · convert b.isClosedEmbedding.isClosed_range.union (Model.special (Space.π ℤ_[p] N)) using 1
      ext x
      exact or_congr_left' fun hx => im ▸ cut' x hx
    · exact (or_iff_left hx).trans (im ▸ cut' x hx)
    · rw [← s'.isoPullback_inv_snd]
      have := smoothOfRelativeDimension_comp 0 a s'.isoPullback.inv (i ≫ n ≫ Space.π ℚ_[p] N)
      rwa [zero_add, ← Category.assoc i] at this
  · rw [← cut x hx, Category.assoc, Scheme.Hom.comp_base e, TopCat.coe_comp, Set.range_comp, un]
    constructor
    · rintro ⟨_, ⟨T, hT, rfl⟩, ⟨y, hy, rfl⟩ | h⟩
      exacts [⟨y, ⟨T, hT, hy⟩, rfl⟩, absurd h hx]
    · rintro ⟨y, ⟨T, hT, hy⟩, rfl⟩
      exact ⟨_, ⟨T, hT, rfl⟩, .inl ⟨y, hy, rfl⟩⟩

end MainClauses.ArithmeticGeometry.Mixed.Dr
