import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.MackeyFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.ProductFunctionOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.TensorAndDual
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.NineEulerProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
section
open scoped NumberField Classical
open NumberField Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace TensorDualLaws
open DworkFamily.St (Fld Zb Qb AbsGaloisRat Off)
open World
theorem sum_toType {α : Type} (A : Multiset α) (F : α → ℕ) : ∑ u : A.ToType, F u.1 = (A.map F).sum := by
  have := congrArg (fun m => (m.map F).sum) (Multiset.map_univ_coe A)
  simp only [Multiset.map_map, Function.comp_def] at this
  exact this
theorem card_pairs {α β : Type} (X : Multiset α) (Y : Multiset β) (f : α → β) :
    (Finset.univ.filter fun u : X.ToType × Y.ToType => f u.1.1 = u.2.1).card = (X.map fun x => Y.count (f x)).sum := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine (sum_toType X fun a => ∑ y : Y.ToType, if f a = y.1 then 1 else 0).trans ?_
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  refine (sum_toType Y fun b => if f x = b then 1 else 0).trans ?_
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons b Y ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]; by_cases h : f x = b <;> simp [h, add_comm]
variable {k : Fld} [NumberField k]
def dF (x : AutomorphicTensorProduct.CF k) : AutomorphicTensorProduct.CF k := AutomorphicTensorProduct.cf x.f.dual x.2
theorem dF_involutive (x : AutomorphicTensorProduct.CF k) : dF (dF x) = x := by
  obtain ⟨⟨n, f⟩, h⟩ := x
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (AutomorphicRepresentationsGL.Cusp.dual_dual f)))
theorem dF_injective : Function.Injective (dF (k := k)) := fun a b e => by rw [← dF_involutive a, e, dF_involutive]
theorem pole_iff (x y : AutomorphicTensorProduct.CF k) ux uy : (DworkFamily.BrauerCharacterPairing.pr0 x y ux uy).Pole ↔ dF x = y := by
  show AutomorphicTensorProduct.dualI {x} = {y} ↔ _
  rw [AutomorphicTensorProduct.dualI, Multiset.map_singleton, Multiset.singleton_inj]; rfl
theorem card_pole (X Y : AutomorphicTensorProduct.Isob k) (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit (AutomorphicTensorProduct.dualI Y)) :
    (Finset.univ.filter fun u : X.ToType × (AutomorphicTensorProduct.dualI Y).ToType =>
      (DworkFamily.BrauerCharacterPairing.pr0 u.1.1 u.2.1 (uX _ Multiset.coe_mem) (uY _ Multiset.coe_mem)).Pole).card = BaseChangeAndInduction.ipI X Y := by
  simp only [pole_iff]
  rw [card_pairs, BaseChangeAndInduction.ipI]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  exact Multiset.count_map_eq_count' _ _ dF_injective _
theorem poleCountCongruence_of (I : AutomorphicTensorProduct.In) (PX : BaseChangeAndInduction.PoleOrderAtOneComparison) : W0.PoleCountCongruence := by
  rintro k ⟨_, -⟩ A B A' B' e
  have uX := toI_unitary A
  have uX' := toI_unitary A'
  have uY := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (toI_unitary B)
  have uY' := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (toI_unitary B')
  have h := PX k _ _ (fun u : (toI A).ToType × (AutomorphicTensorProduct.dualI (toI B)).ToType =>
      DworkFamily.BrauerCharacterPairing.pr0 u.1.1 u.2.1 (uX _ Multiset.coe_mem) (uY _ Multiset.coe_mem))
    (fun u : (toI A').ToType × (AutomorphicTensorProduct.dualI (toI B')).ToType =>
      DworkFamily.BrauerCharacterPairing.pr0 u.1.1 u.2.1 (uX' _ Multiset.coe_mem) (uY' _ Multiset.coe_mem)) (by
    have e' := cof_of (Q := fun v => AutomorphicTensorProduct.tens (AutomorphicTensorProduct.satI (toI A) v) ((AutomorphicTensorProduct.satI (toI B) v).map (·⁻¹)) =
      AutomorphicTensorProduct.tens (AutomorphicTensorProduct.satI (toI A') v) ((AutomorphicTensorProduct.satI (toI B') v).map (·⁻¹))) e fun P hP e => by
        rw [← satake_eq_satake_toI, ← satake_eq_satake_toI, ← satake_eq_satake_toI, ← satake_eq_satake_toI]; exact e
    filter_upwards [e', NonSolubleDescent.SatakeConjugation.isobaricSatake_dual I (toI B), NonSolubleDescent.SatakeConjugation.isobaricSatake_dual I (toI B')] with v a b c
    rw [DworkFamily.BrauerCharacterPairing.eul_all, DworkFamily.BrauerCharacterPairing.eul_all, b, c]
    exact congrArg _ a)
  rw [innerProduct_eq_innerProduct_toI, innerProduct_eq_innerProduct_toI, ← card_pole _ _ uX uY, ← card_pole _ _ uX' uY']
  convert h
end TensorDualLaws
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField
noncomputable section
namespace RegularReciprocity
open TensorDualLaws
theorem w0_bas : W0.CuspFormBasicLaws :=
  w0_bas' CyclicBaseChange.Top.inn CyclicBaseChange.Top.inn.exp fun _ _ π u τ => CyclicBaseChange.L.AnalyticConductorInequalities.card_inf π u τ
theorem strongMultiplicityOneLaw_holds : W0.StrongMultiplicityOneLaw := strongMultiplicityOneLaw_of_In CyclicBaseChange.Top.inn
theorem tensorProductExists_holds : W0.TensorProductExists := tensorProductExists_of_TPu CyclicBaseChange.Top.inn SolubleTowers.M.tpu
theorem w0_tensorInfinityType₂ : W0.TensorInfinityType :=
  tensorInfinityType_of_admissible SolubleTowers.M.infta fun k _ h => h.elim (SolubleTowers.Tw.adm_tr k) (SolubleTowers.Tw.adm_cm k)
theorem dual_law_holds : W0.LDu := w0_du' CyclicBaseChange.Top.inn CyclicBaseChange.Top.inn.exp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal))
theorem w0_down : W0.LDown := w0_down' RamanujanSelberg.dnF
theorem w0_up : W0.LUp := w0_up' RamanujanSelberg.up
theorem poleCountCongruence_holds : W0.PoleCountCongruence := poleCountCongruence_of CyclicBaseChange.Top.inn BaseChangeAndInduction.Main.poleX
theorem w0_ram : W0.RamanujanPurityLaw := w0_ram' CyclicBaseChange.ramAlg RamanujanSelberg.up CyclicBaseChange.Top.pInf
theorem conjugate_law_holds (B : Basic) : W0.LCj := w0_cj' B RamanujanSelberg.tr
end RegularReciprocity
end
end
