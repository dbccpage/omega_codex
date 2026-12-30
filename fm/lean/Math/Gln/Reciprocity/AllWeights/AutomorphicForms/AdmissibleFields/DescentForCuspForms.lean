import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.CuspidalityCriterion
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.Transfers
import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.CuspForms

noncomputable section

open Filter
open NumberField hiding Place

namespace CuspFormDescent

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Completion FontaineMazurTheory.Automorphy.Completion.Descent FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Automorphy.EllipticTwists

theorem within (fields : ReciprocityAllWeights.AdmissibleFields₃.Fields) (transfers : ReciprocityAllWeights.AdmissibleFields₃.Transfers) : setting.Within fun K _ _ => SolubleTowers.Admissible K where
  means := means
  field F _ _ :=
    { prime v := v.residueChar_prime
      char_mem v := v.natCast_mem_iff.2 dvd_rfl
      mem_above := mem_primesAbove_singleton
      card_le := card_degreeOne_le
      mean_card := primeMean_card_degreeOneAbove F
      frequently := frequently_residueDegree_eq_one F
      sum_induced := OtherFields.sum_inducedAt
      reciprocity := hasInner_restriction_iff
      mono := EllipticTwists.IsAutomorphic.mono
      congr := fun ⟨ι, a, b, f, h⟩ eq => ⟨ι, a, b, f, fun v good => eq v good ▸ h v good⟩
      bound := EllipticTwists.IsAutomorphic.exists_bound
      unit := CuspFormDescent.unit
      parts := CuspFormDescent.parts
      one := CuspFormDescent.one F
      exists_inner := EllipticTwists.IsAutomorphic.exists_inner
      one_le := EllipticTwists.IsAutomorphic.one_le
      apply_eq h h' := EllipticTwists.IsAutomorphic.apply_eq h h' }
  quadratic hF two := fields.quadratic hF two
  mul hF := EllipticTwists.IsAutomorphic.mul (transfers.tensor _ hF)
  induce hF := EllipticTwists.IsAutomorphic.induce (transfers.pair ℚ _ fields.rat hF).1
  restrict hF := EllipticTwists.IsAutomorphic.restrict (transfers.pair ℚ _ fields.rat hF).2
  change K _ _ _ hF hK := CuspFormDescent.baseChange (transfers.pair _ K hF hK).2
  permute K _ _ _ hF hK := CuspFormDescent.permutation (transfers.pair _ K hF hK).1
  cuspidal_induction hF := hasInner_inducedAt_of_one_mem (transfers.pair ℚ _ fields.rat hF).1 (transfers.pair ℚ _ fields.rat hF).2

end CuspFormDescent
