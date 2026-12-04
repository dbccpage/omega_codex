import Lean
import Reasoning.GradeOne.Remaining.OriginalGateSignatures
import Reasoning.GradeOne.RationalGates.SignatureAgreement

/-! Audit the proposition independently of its proof. Each check fails elaboration on
    an unexpected axiom. The historical checks also require choice to be present. -/

namespace RationalGatesAudit

open Lean Elab Command

elab "#audit_decl " mode:ident decl:ident : command => do
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo decl)
  let deps ← liftCoreM (collectAxioms n)
  let allowed := #[``propext, ``Quot.sound]
  let ok := match mode.getId.eraseMacroScopes with
    | `clean => deps.all allowed.contains
    | `historical => deps.size == 3 && (allowed.push ``Classical.choice).all deps.contains
    | _ => false
  unless ok do throwErrorAt decl "{n}: {deps} failed the {mode} audit"
  elabCommand (← `(#print axioms $decl))

macro "audit_pair " mode:ident prop:ident decl:ident : command => do
  return ⟨mkNullNode #[← `(def $prop : Prop := type_of% @$decl),
    ← `(#audit_decl $mode $prop), ← `(#audit_decl $mode $decl)]⟩

private def auditGate (row n : Ident) : CommandElabM Unit := do
  let rootProof := mkIdent (`_root_ ++ n.getId)
  let originalProp := mkIdent (Name.mkSimple ("signature_" ++ n.getId.toString))
  let wrapper := mkIdent (`Reasoning.GradeOne.OriginalRationalGates ++ n.getId)
  let fixed := mkIdent (`Reasoning.GradeOne.RationalGates ++ n.getId)
  let equivalence := mkIdent (fixed.getId.appendAfter "_iff")
  let fixedProp := mkIdent (row.getId.appendAfter "_constructive")
  let equivalenceProp := mkIdent (row.getId.appendAfter "_agreement")
  elabCommand <| mkNullNode #[← `(#audit_decl historical $originalProp),
    ← `(#audit_decl historical $rootProof), ← `(#audit_decl historical $wrapper),
    ← `(audit_pair clean $fixedProp $fixed),
    ← `(example : $fixedProp ↔ $originalProp := @$equivalence),
    ← `(audit_pair historical $equivalenceProp $equivalence)]

private def worksheetAssignment? (line : String) : Option (String × String) := do
  let [id, _, "original-host", receipt, decl] := line.trimAscii.toString.splitOn "\t" | none
  guard (receipt == "dag/derivations/integration/agent3_grade_one_fixtures/OriginalRationalGates.json")
  return (id.replace "-" "_", decl)

declare_syntax_cat gateAssignment
syntax "audit_gate " ident ident : gateAssignment

private def gateNames : TSyntax `gateAssignment → CommandElabM (Ident × Ident)
  | `(gateAssignment| audit_gate $row:ident $decl:ident) => pure (row, decl)
  | _ => throwUnsupportedSyntax

elab "audit_gates" rows:(ppLine colGt gateAssignment)+ : command => do
  let worksheet := include_str "../agent3_grade_one_fixtures/WORKSHEET.tsv"
  let expected := (worksheet.splitOn "\n").filterMap worksheetAssignment?
  let pairs ← rows.mapM gateNames
  let actual := pairs.toList.map fun (id, n) => (id.getId.toString, n.getId.toString)
  let byId (a b : String × String) := decide (a.1 ≤ b.1)
  unless actual.length == 15 && (actual.map Prod.fst).eraseDups.length == 15 &&
      actual.mergeSort byId == expected.mergeSort byId do
    let missing := expected.filter (!actual.contains ·)
    let unexpected := actual.filter (!expected.contains ·)
    throwError "expected 15 distinct historical worksheet assignments. Missing {missing}, unexpected {unexpected}"
  for (id, n) in pairs do
    auditGate id n

#audit_decl clean _root_.Rat
#audit_decl clean _root_.Rat.blt
#audit_decl historical _root_.Rat.sub
#audit_decl historical _root_.Rat.add
#audit_decl historical _root_.Rat.mul
#audit_decl historical _root_.Rat.div
#audit_decl historical _root_.half
#audit_decl historical String.instLT
#audit_decl historical String.decidableLT

audit_gates
  audit_gate OWE_4640 guardrail_rejects_before_primary
  audit_gate OWE_4643 primary_decrease_accepts
  audit_gate OWE_4644 primary_increase_rejects
  audit_gate OWE_4645 secondary_increase_rejects
  audit_gate OWE_4649 collapsed_pair_passes
  audit_gate OWE_4650 deletion_shaped_passes
  audit_gate OWE_4653 lift_accepts
  audit_gate OWE_4654 lift_rejects
  audit_gate OWE_4655 lower_xi_in_score_tie
  audit_gate OWE_4657 name_orders_exact_tie
  audit_gate OWE_4658 outside_eps_loses
  audit_gate OWE_4659 ratio_infinite_rejects
  audit_gate OWE_4660 ratio_positive_admits
  audit_gate OWE_4661 ratio_positive_rejects
  audit_gate OWE_4662 tearing_after_descent

open Reasoning.GradeOne.RationalGates

audit_pair clean lt_q_proposition lt_q
audit_pair clean le_q_proposition le_q
audit_pair clean scalars_of_encoding_proposition scalars_of_encoding
audit_pair clean scalars_encode_proposition scalars_encode
audit_pair clean nameLT_of_encoding_proposition nameLT_of_encoding

audit_pair historical q_add_proposition q_add
audit_pair historical q_sub_proposition q_sub
audit_pair historical q_mul_proposition q_mul
audit_pair historical q_half_proposition q_half
audit_pair historical scalars_eq_toList_proposition scalars_eq_toList
audit_pair historical nameLT_iff_proposition nameLT_iff
audit_pair historical admits_agrees_proposition admits_agrees
audit_pair historical ratioAdmits_agrees_proposition ratioAdmits_agrees
audit_pair historical passesGuards_agrees_proposition passesGuards_agrees
audit_pair historical liftAdmitted_agrees_proposition liftAdmitted_agrees
audit_pair historical better_agrees_proposition better_agrees
audit_pair historical select2_agrees_proposition select2_agrees

end RationalGatesAudit
