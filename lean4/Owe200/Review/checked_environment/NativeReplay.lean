import FivePrinciples
import DeclarationJudgment

namespace Owe200.PublishedPrinciples

open Lean Lean4Lean Owe200.TargetEnvironment Owe200.CorrectedHost Owe200.DeclarationBridge

universe u

def idFamily (A : Sort u) (x : A) := x

theorem keepProof (P : Prop) (h : P) : P := h

opaque keepData (A : Sort u) (x : A) : A := x

noncomputable opaque selectFromNonempty {A : Sort u} (h : Nonempty A) : A := Classical.choice h

def ordinaryCases : List Declaration :=
  [sourceDecl% idFamily, sourceDecl% keepProof, sourceDecl% keepData]

private def extended : VEnv := (build formulaEnv ordinaryCases).getD .empty

theorem three_kinds_checked : build formulaEnv ordinaryCases = some extended := by rfl

theorem three_kinds_ordered : extended.Ordered :=
  (certified_stream three_kinds_checked).ordered environment_ordered

#print axioms three_kinds_checked
#print axioms three_kinds_ordered
#print axioms WitnessedDifference.LocatedCellPrices.EM
#print axioms WitnessedDifference.ApartnessSchemaPrices.WLEM
#print axioms WitnessedDifference.LocatedCellPrices.BoolComp
#print axioms WitnessedDifference.LocatedCellPrices.UniqueChoiceBool
#print axioms WitnessedDifference.PointingExtraction.UniqueChoice

run_cmd do
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  unless seed.header.trustLevel == 0 && !seed.quotInit && seed.constants.toList.isEmpty do
    throwError "Unexpected initial kernel environment"
  let mut kernel := seed
  let declarations := formers ++ bodies ++ ordinaryCases ++
    [.quotDecl, sourceDecl% propext, sourceDecl% Quot.sound]
  for d in declarations do
    unless allowed d do throwError "Policy rejected {d.getNames}"
    let some next := step kernel d | throwError "Kernel did not install {d.getNames}"
    kernel := next
  logInfo m!"{declarations.length} declarations replayed from a trust-zero empty environment"
  let ambient ← getEnv
  for d in principles do
    let .defnDecl info := d | throwError "Expected a definition"
    let some (.defnInfo original) := ambient.find? info.name | throwError "Missing source definition"
    let some (.defnInfo replayed) := kernel.find? info.name | throwError "Missing replayed definition"
    unless original == info && replayed == info do throwError "Source metadata differs for {info.name}"
    let ok ← run (formers ++ bodies) [] [] (.const info.name []) info.value (.sort .zero)
    unless ok do throwError "Typed unfolding rejected for {info.name}"
    logInfo m!"{info.name} unfolds at Prop"
  unless allowed (sourceDecl% propext) && allowed (sourceDecl% Quot.sound) do
    throwError "Canonical primitive signatures were rejected"
  let .axiomDecl pe := sourceDecl% propext | throwError "Unexpected propext"
  let .axiomDecl qs := sourceDecl% Quot.sound | throwError "Unexpected Quot.sound"
  unless !allowed (.axiomDecl {pe with type := .sort .zero}) &&
      !allowed (.axiomDecl {qs with type := .sort .zero}) do
    throwError "The signature control failed"
  unless !allowed (sourceDecl% Classical.choice) do throwError "The axiom policy control failed"
  let some withNonempty := step kernel (sourceDecl% Nonempty) | throwError "Nonempty did not replay"
  let hidden := sourceDecl% selectFromNonempty
  unless allowed hidden && (step withNonempty hidden).isNone do
    throwError "The opaque dependency control failed"
  logInfo "Both primitive signatures checked; both changed signatures rejected"
  logInfo "Classical.choice excluded; a safe opaque body depending on it cannot replay"

end Owe200.PublishedPrinciples
