import Gln.GaussianModel.TensorProducts.LocalCalculus.ExceptionalPlaces

namespace GaussianTensorProducts
open Theory

section
variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R c : ι → ℝ} {𝒯 : Theory R P} {u U : ι → P → ℝ}

theorem Theory.Below.div_bounded (a : 𝒯.Below u U) (b : Grand.Limit.Bounded R fun i => (c i)⁻¹) : 𝒯.Below (fun i p => u i p / c i) U :=
  (a.const_mul b).congr fun _ _ _ => inv_mul_eq_div ..

theorem Theory.Label.slim {w} (a : 𝒯.Label U w) : 𝒯.Slim U := a.isTest.slim

end

macro "tame_by " t:term : tactic => `(tactic| (with_reducible_and_instances apply $t) <;> (intros; tame))
macro "tame_from " t:term : tactic => `(tactic| (with_reducible_and_instances apply $t) <;>
  first | with_reducible assumption | (with_reducible apply_assumption -exfalso -symm) <;> with_reducible assumption)

macro_rules | `(tactic| tame) => `(tactic| (intros; first
  | with_reducible assumption
  | (with_reducible apply_assumption -exfalso -symm) <;> with_reducible assumption
  | (with_reducible show Step _); first
    | tame_by Step.add | tame_by Step.sub | tame_by Step.mul | tame_by Step.neg | tame_by Step.pow | tame_by Step.smul | tame_by Step.sum | tame_by Step.prod
    | tame_by Step.dv | tame_by Step.divisorCondition | tame_by Step.cut | tame_by Step.lab | tame_by Step.poly | tame_by Step.one | tame_by Step.zero
    | tame_by Step.natCast | tame_by Step.ofNat | tame_by Step.algebraMap | exact Tame.step (by with_reducible assumption) _ | exact Step.poly _
    | (with_reducible apply IsTest.step); with_reducible assumption
  | (with_reducible show Theory.Tame _ _); first
    | tame_by Theory.Tame.add | tame_by Theory.Tame.sub | tame_by Theory.Tame.mul | tame_by Theory.Tame.neg | tame_by Theory.Tame.pow
    | tame_by Theory.Tame.smul | tame_by Theory.Tame.sum | tame_by Theory.Tame.prod | tame_by Theory.Tame.dv | tame_by Theory.Tame.divisorCondition
    | tame_by Theory.Tame.cut | tame_by Theory.Tame.one | tame_by Theory.Tame.zero | tame_by Theory.Tame.natCast | tame_by Theory.Tame.ofNat
    | tame_by Theory.Tame.const | tame_by IsTest.tame | tame_from Null.tame
  | (with_reducible show IsTest _ _ _); first
    | tame_by IsTest.add | tame_by IsTest.sub | tame_by IsTest.mul | tame_by IsTest.neg | tame_by IsTest.pow | tame_by IsTest.smul | tame_by IsTest.sum
    | tame_by IsTest.prod | tame_by IsTest.dv | tame_by IsTest.divisorCondition | tame_by IsTest.one | tame_by IsTest.zero | tame_by IsTest.natCast
    | tame_by IsTest.ofNat | tame_by IsTest.const | tame_by Label.isTest
  | (with_reducible show Label _ _ _); first
    | tame_by Label.const | tame_by Label.add | tame_by Label.sub | tame_by Label.mul | tame_by Label.neg | tame_by Label.sum | tame_by Label.prod
    | tame_by Label.conj
  | (with_reducible show Cong _ _ _ _); first
    | tame_by Cong.refl | tame_by Cong.add | tame_by Cong.sub | tame_by Cong.mul | tame_by Cong.neg | tame_by Cong.pow | tame_by Cong.smul
    | tame_by Cong.sum | tame_by Cong.prod
  | (with_reducible show Good _ _); first
    | tame_from Slim.good | tame_from Actual.good | tame_by Good.zero | tame_by Good.add | tame_by Good.sub | tame_by Good.neg | tame_by Good.const_mul
    | tame_by Good.div_const | tame_by Good.sum | tame_by Good.min | tame_by Good.max | tame_by Good.abs
  | (with_reducible show GoodComplex _ _); first
    | tame_by GoodComplex.ofReal | tame_by GoodComplex.add | tame_by GoodComplex.sub | tame_by GoodComplex.const_mul
  | (with_reducible show Actual _ _); first
    | tame_by Actual.zero | tame_by Actual.add | tame_by Actual.sub | tame_by Actual.neg | tame_by Actual.const_mul | tame_by Actual.sum
    | tame_by Actual.min | tame_by Actual.max
  | (with_reducible show Slim _ _); first
    | tame_by Slim.zero | tame_by Slim.add | tame_by Slim.min | tame_by Slim.min_good | tame_by Slim.posPart | tame_by Slim.max | tame_by Slim.const_mul
    | tame_by Slim.div_const | tame_by Slim.sum | tame_by Slim.abs | tame_from IsTest.slim | tame_from Label.slim
  | (with_reducible show Below _ _ _); first
    | tame_from Slim.vertical | tame_by Below.refl | tame_by Below.zero | tame_by Below.add | tame_by Below.sub | tame_by Below.neg | tame_by Below.min
    | tame_by Below.max | tame_by Below.abs | tame_by Below.const_mul | tame_by Below.sum | tame_by Below.div_bounded | tame_by Slim.vertical
  | (with_reducible show _ ≤ _); positivity
  | bounded))

end GaussianTensorProducts
