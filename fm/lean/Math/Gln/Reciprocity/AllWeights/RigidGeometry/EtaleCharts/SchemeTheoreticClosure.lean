import Gln.Reciprocity.AllWeights.Schemes.Bertini.GoodModels

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem exists_closure {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ_[p])} {d : ℕ} (h : IsVariety d f) :
    ∃ (N : ℕ) (Y : Scheme.{0}) (e : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ_[p])) (f₀ : Y ⟶ Spec (.of ℤ_[p])) (g : X ⟶ Y),
      IsClosedImmersion e ∧ e ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] _)) = f₀ ∧
      IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))) ∧
      SmoothOfRelativeDimension d (Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])))) := by
  obtain ⟨hs, n, e, he, hf⟩ := h
  obtain ⟨m, sq, -⟩ := Space.exists_isPullback (algebraMap ℤ_[p] ℚ_[p]) n
  have pre := IsPreimmersion.of_isLocalization (nonZeroDivisors ℤ_[p]) (S := ℚ_[p])
  have flat : Flat (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])))
  have : IsPreimmersion m := MorphismProperty.of_isPullback (P := @IsPreimmersion) sq.flip pre
  have : Flat m := MorphismProperty.of_isPullback (P := @Flat) sq.flip flat
  have : QuasiCompact m := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have square := (GoodModelAlmostAllPrimes.isPullback_toImage e m).paste_vert sq
  rw [show e ≫ Space.π ℚ_[p] n = f from hf] at square
  refine ⟨n, _, (e ≫ m).imageι, (e ≫ m).imageι ≫ Space.π ℤ_[p] n, _, inferInstance, rfl, square, ?_⟩
  rw [← square.isoPullback_inv_snd]
  have := smoothOfRelativeDimension_comp 0 d square.isoPullback.inv f
  rwa [zero_add] at this

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
