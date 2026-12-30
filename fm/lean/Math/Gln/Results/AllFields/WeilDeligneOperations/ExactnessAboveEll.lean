import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FontaineSemisimplification

set_option autoImplicit false

open PeriodRingTheory NumberField Matrix FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above

namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂

open ReciprocityAllWeights.EtaleCohomologyOfVarieties in
theorem exists_semisimplification {k : CharactersWithLocalConditions.Fld} [NumberField k] (ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : PureGeometricRepresentations.Rep k ℓ r} (cont : Continuous ρ) :
    ∃ ρ', ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification ρ ρ' ∧ PureGeometricRepresentations.IsImage ρ' ρ ∧ (FontaineMazurTheory.IsDeRham (ρ'.comp ι.autCongr.symm.toMonoidHom) →
      ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) V, IsFontaine (WeilDeligneTheory.ptV k v) (matrixOf ρ) V → ∃ V', IsFontaine (WeilDeligneTheory.ptV k v) (matrixOf ρ') V' ∧
        ∀ g, (V'.ρ g).trace = (V.ρ g).trace) := by
  obtain ⟨P, lam, ρ', pos, tri, graded, ss⟩ := exists_graded cont
  refine ⟨ρ', ss, ⟨grade lam lam ∘ₗ LinearMap.mulRight _ (P⁻¹).val ∘ₗ LinearMap.mulLeft _ P.val, graded⟩, fun deRham v V hV => ?_⟩
  obtain ⟨e, A, periods⟩ := exists_isPeriodsOf hV
  have both (g : CharactersWithLocalConditions.G) : IsTri lam lam (P.val * matrixOf ρ g * (P⁻¹).val) ∧
      grade lam lam (P.val * matrixOf ρ g * (P⁻¹).val) = matrixOf ρ' g := by
    by_cases m : g ∈ CharactersWithLocalConditions.Gal k
    · obtain ⟨σ, rfl⟩ := (ReciprocityAllWeights.EtaleCohomologyOfVarieties.range_inclusion k).ge m
      rw [ReciprocityAllWeights.EtaleCohomologyOfVarieties.matrixOf_apply, ReciprocityAllWeights.EtaleCohomologyOfVarieties.matrixOf_apply]
      exact ⟨tri σ, (graded σ).symm⟩
    · rw [(ReciprocityAllWeights.EtaleCohomologyOfVarieties.isExtended_matrixOf ρ).zero g m, (ReciprocityAllWeights.EtaleCohomologyOfVarieties.isExtended_matrixOf ρ').zero g m, mul_zero, zero_mul, _root_.map_zero]
      exact ⟨fun _ _ _ => rfl, rfl⟩
  obtain ⟨Q, μ, V₁, A₁, ρ₁, -, periods₁, triA, triρ, triN, free⟩ := exists_triangular pos (fun g => (both g).1) (periods_left periods P)
  obtain ⟨V₂, ρ₂, -, periods₂⟩ := periods_grade (fun g => (both g).1) periods₁ triA triρ triN free
  rw [funext fun g => (both g).2] at periods₂
  refine ⟨V₂, PureGeometricRepresentations.isFontaine_of_isPeriodsOf ss.1 ι deRham periods₂, fun g => ?_⟩
  have diagonal : (grade μ μ (V₁.ρ g)).trace = (V₁.ρ g).trace := Finset.sum_congr rfl fun a _ => ite_eq_left rfl
  rw [ρ₂, diagonal, ρ₁, trace_units_conj']

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
