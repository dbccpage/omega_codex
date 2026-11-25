import ChoiceAsSections
import FivePrinciples

namespace Owe200.ChoiceAsSections.Native

open Lean Owe200.TargetEnvironment Owe200.CorrectedHost Owe200.PublishedPrinciples

/- Replay the proof dependencies in order, including the imported private
    matcher used by the standard Subtype.ext theorem. -/
run_cmd do
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  unless seed.constants.toList.isEmpty && !seed.quotInit && seed.header.trustLevel == 0 do
    throwError "Expected an empty trust-zero environment"
  let source ← getEnv
  let privateName := Name.str (.str (.str (.num `_private.Init.Core 0) "Subtype") "ext") "match_1_1"
  let some (.defnInfo matcher) := source.find? privateName | throwError "Missing the native private subtype matcher"
  let before := [sourceDecl% Iff, sourceDecl% Exists, sourceDecl% Eq,
    sourceDecl% Owe200.ChoiceAsSections.Into, sourceDecl% Nonempty, sourceDecl% Subtype,
    sourceDecl% And, sourceDecl% Owe200.ChoiceAsSections.Singletons, sourceDecl% Subtype.val,
    sourceDecl% Owe200.ChoiceAsSections.Descriptions, sourceDecl% Exists.casesOn, sourceDecl% And.left,
    sourceDecl% Subtype.property, sourceDecl% And.right, sourceDecl% Nonempty.casesOn,
    sourceDecl% Owe200.ChoiceAsSections.into_iff_descriptions, sourceDecl% Bool, sourceDecl% WitnessedDifference.LocatedCellPrices.UniqueChoiceBool,
    sourceDecl% Owe200.ChoiceAsSections.uniqueBool_iff_descriptions, sourceDecl% WitnessedDifference.PointingExtraction.UniqueChoice, sourceDecl% Iff.mp,
    sourceDecl% Iff.mpr, sourceDecl% Owe200.ChoiceAsSections.unique_iff_descriptions, sourceDecl% Subsingleton,
    sourceDecl% Owe200.ChoiceAsSections.SubsingletonSections, sourceDecl% Sigma, sourceDecl% Sigma.fst,
    sourceDecl% rfl, sourceDecl% Sigma.casesOn, sourceDecl% Eq.casesOn,
    sourceDecl% HEq, sourceDecl% Eq.ndrec, sourceDecl% congrArg,
    sourceDecl% Subsingleton.allEq, sourceDecl% Eq.symm, sourceDecl% Sigma.snd,
    sourceDecl% Subtype.casesOn, sourceDecl% cast, sourceDecl% eq_of_heq]
  let finalDecls := [sourceDecl% Subtype.ext, sourceDecl% Owe200.ChoiceAsSections.unique_iff_subsingleton_sections, sourceDecl% Owe200.ChoiceAsSections.unique_of_subsingleton_elimination]
  let stream := before ++ .defnDecl matcher :: finalDecls
  let mut accepted := seed
  for d in stream do
    let some next := step accepted d | throwError "Could not install {d.getNames} in the permitted environment"
    accepted := next
  for (_,c) in accepted.constants.toList do
    if c.isAxiom then throwError "Unexpected object axiom {c.name}"
  unless (accepted.find? ``Classical.choice).isNone && (accepted.find? ``sorryAx).isNone do
    throwError "Unexpected disallowed dependency"
  let observed := Environment.ofKernelEnv accepted
  for n in [``uniqueBool_iff_descriptions,``unique_iff_descriptions,``unique_iff_subsingleton_sections,
      ``unique_of_subsingleton_elimination] do
    let some (.thmInfo checked) := accepted.find? n | throwError "Missing checked theorem {n}"
    let original ← getConstInfo n
    let .thmInfo h := original | throwError "Expected native theorem {n}"
    unless h.type == checked.type && h.value == checked.value && h.levelParams == checked.levelParams &&
        observes observed checked.levelParams [] (mkConst n (checked.levelParams.map .param)) checked.value checked.type do
      throwError "Published proof, type or native typing differs for {n}"
    logInfo m!"{n}: the original type and proof checked in the axiom-free native environment"
  logInfo m!"Installed {stream.length} declaration inputs in the trust-zero kernel, producing {accepted.constants.toList.length} constants and zero object axioms"

end Owe200.ChoiceAsSections.Native
