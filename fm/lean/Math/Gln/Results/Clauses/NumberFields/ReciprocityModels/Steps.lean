import Gln.Results.Clauses.AutomorphicForms.AbstractNumberField.Statement
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Statement
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalityStatements

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentation (Fam)

structure ReciprocityModelsHypotheses : Prop where
  auxiliaryHypotheses₂ : AutomorphicRepComparison.AutomorphicHypotheses
  xt : AutomorphicRepresentation.Main
  checks : AutomorphicRepresentation.Checks
  relations : AutomorphicRepresentation.RelUnique
  models : AutomorphicRepComparison.Models
  xh : CompletedLFunctionResults.Main
  more : CompletedLFunctionResults.Complements
  words : Words
  poles : Poles
  pairs : Pairs
  grand : Grand
  transfers : MainClauses.ArithmeticGeometry.Transfers
  artin : Artin.Correspondence
  semi : IsobaricReciprocity
  consequences : LocalLanglandsTheory.Consequences

def AllForms : Prop := AutomorphicRepComparison.AllL fun rec _ _ _ _ _ σ => Forms rec σ
def AllLocal : Prop := CompletedLFunctionTheory.ForallLocalLanglands fun ε _ => WeilDeligneDictionary.ForAllNumberFieldModels fun _ _ F _ _ σ => ∀ n (ψ : Fam F n) A, Has σ ψ A → LocalFactors ε σ ψ A
def AllGlobal : Prop := CompletedLFunctionTheory.ForallLocalLanglands fun ε _ => WeilDeligneDictionary.ForAllNumberFieldModels fun _ _ F _ _ σ => ∀ n (ψ : Fam F n) A, Has σ ψ A →
  GlobalFactors ε ψ A ∧ (AutomorphicTensorProduct.Unit A → 0 < n → Riemann ε ψ (MainClauses.ArithmeticGeometry.poles A))
def OverAll (P : LocalCorrespondence.EpsilonFactorFunction → LocalCorrespondence.Rec → ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  CompletedLFunctionTheory.ForallLocalLanglands fun ε rec => ∀ (F : Type) [Field F] [NumberField F], P ε rec F

def St_forms : Prop := ReciprocityModelsHypotheses → AllForms
def St_local : Prop := ReciprocityModelsHypotheses → AllForms → AllLocal
def St_global : Prop := ReciprocityModelsHypotheses → AllForms → AllLocal → AllGlobal
def St_transfer : Prop := ReciprocityModelsHypotheses → AllForms → Extensions ∧ OverAll fun _ rec F _ _ => Transfers rec F ∧ MultiplicityOne rec F
def St_galois : Prop := ReciprocityModelsHypotheses → AllForms → WeilDeligneDictionary.ForAllNumberFieldModels fun _ _ _ _ _ σ => GaloisRepresentations σ
def St_artin : Prop := ReciprocityModelsHypotheses → AllForms → AllGlobal → (WeilDeligneDictionary.ForAllNumberFieldModels fun _ _ _ _ _ σ => GaloisRepresentations σ) → OverAll StrongArtin
def GrandRiemannInModel : Prop := ReciprocityModelsHypotheses → AllForms → AllLocal → AllGlobal → OverAll fun ε rec F _ _ => Ramanujan rec F ∧ GrandRiemann ε rec F

theorem glue (H : ReciprocityModelsHypotheses) (a : St_forms) (b : St_local) (c : St_global) (d : St_transfer) (e : St_galois) (f : St_artin) (g : GrandRiemannInModel) : Models :=
  have a := a H
  have b := b H a
  have c := c H a b
  have d := d H a
  have e := e H a
  ⟨H.words, H.xt.1, H.xh.2.2.1, d.1, fun x ε r L =>
    ⟨fun k _ F _ _ σ => ⟨a x ε r L k F σ, e k F σ, fun n ψ A h => ⟨b x ε r L k F σ n ψ A h, (c x ε r L k F σ n ψ A h).1⟩⟩,
      fun F _ _ => ⟨(g H a b c x ε r L F).1, (d.2 x ε r L F).2, (g H a b c x ε r L F).2, (d.2 x ε r L F).1, f H a c e x ε r L F⟩⟩⟩

end MainClauses.ArithmeticGeometry.Model
