import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.Defs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.SemisimplificationDeRham
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.BlockPurity
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.PeriodFlag
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.GradedPeriods
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.PureExtension
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.JordanHolder

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem eachIsPure (eleven : ArithmeticRepresentationsAreDeRham) : EachIsPure := by
  intro k _ ℓ _ r w ρ cont weight v above V hV Φ neg
  obtain ⟨e, A, periods⟩ := FontaineMazurTheory.Automorphy.CMFields.Above.exists_isPeriodsOf hV
  obtain ⟨P, lam, ρ', pos, tri, graded, ss⟩ := exists_graded cont
  have both (g : CharactersWithLocalConditions.G) : IsTri lam lam (P.val * FontaineMazurTheory.Automorphy.CMFields.matrixOf ρ g * (P⁻¹).val) ∧
      grade lam lam (P.val * FontaineMazurTheory.Automorphy.CMFields.matrixOf ρ g * (P⁻¹).val) = FontaineMazurTheory.Automorphy.CMFields.matrixOf ρ' g := by
    by_cases m : g ∈ CharactersWithLocalConditions.Gal k
    · obtain ⟨σ, rfl⟩ := (range_inclusion k).ge m
      rw [matrixOf_apply, matrixOf_apply]
      exact ⟨tri σ, (graded σ).symm⟩
    · rw [(isExtended_matrixOf ρ).zero g m, (isExtended_matrixOf ρ').zero g m, mul_zero, zero_mul, map_zero]
      exact ⟨fun _ _ _ => rfl, rfl⟩
  obtain ⟨Q, μ, V₁, A₁, ρ₁, N₁, periods₁, triA, triρ, triN, free⟩ := exists_triangular pos (fun g => (both g).1) (periods_left periods P)
  obtain ⟨V₂, ρ₂, N₂, periods₂⟩ := periods_grade (fun g => (both g).1) periods₁ triA triρ triN free
  rw [funext fun g => (both g).2] at periods₂
  have : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  have ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k := IsAlgClosure.equiv k _ _
  have pure := (weight.of_isSemisimplification ss).isPureWeilDeligne_of_isPeriodsOf ss.1 ι (weight.isDeRham_of_isSemisimplification eleven ss ι) above periods₂ Φ neg
  rw [ρ₂, N₂] at pure
  have size : GaloisComparison.qq k (WeilDeligneTheory.ptV k v).P = Ideal.absNorm v.asIdeal :=
    (congrArg (fun I : Ideal (𝓞 k) => Nat.card (𝓞 k ⧸ I)) (WeilDeligneTheory.ptV k v).ov).trans (Submodule.cardQuot_apply v.asIdeal).symm
  have rel : V₁.ρ Φ * V₁.N = ((Ideal.absNorm v.asIdeal : ℕ) : PadicAlgCl ℓ)⁻¹ • (V₁.N * V₁.ρ Φ) :=
    (V₁.rel Φ).trans (congrArg (· • (V₁.N * V₁.ρ Φ)) ((congrArg₂ (fun (q : ℕ) (m : ℤ) => (q : PadicAlgCl ℓ) ^ m) size neg).trans (zpow_neg_one _)))
  have pure₁ := isPure_of_grade (triρ Φ) triN (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot) rel pure
  rw [ρ₁, N₁] at pure₁
  have back (T : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) : T * Q.val = Q.val * ((Q⁻¹).val * T * Q.val) := by
    rw [mul_assoc, Units.mul_inv_cancel_left]
  exact pure₁.of_retract (X := (Q⁻¹).val) (Y := Q.val) Q.mul_inv (Units.mul_inv_cancel_right _ Q) (back _)
    (Units.mul_inv_cancel_right _ Q) (back _)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
