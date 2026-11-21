import Lean

namespace Reasoning.AgentFour.RecordFacts
open Lean Elab Term

-- The two pinned-Git replays in this packet establish the origin of these bytes.
private def raw := include_str "../../../dag/derivations/integration/agent4_final_grade_one/records.json"

private def field (id : String) (keys : List String) : Except String Json := do
  let doc ← Json.parse raw
  keys.foldlM (fun j k => j.getObjVal? k) (← doc.getObjVal? id)

private def getField (α : Type) [FromJson α] (id key : String) : TermElabM α := do
  let result := (field id (key.splitOn ".")).bind (fromJson? (α := α))
  match result with
  | .ok v => return v
  | .error message => throwError "{id}, {key}: {message}"

elab "archiveString% " id:str key:str : term => do
  return toExpr (← getField String id.getString key.getString)
elab "archiveNat% " id:str key:str : term => do
  return toExpr (← getField Nat id.getString key.getString)
elab "archiveNats% " id:str key:str : term => do
  return toExpr (← getField (List Nat) id.getString key.getString)
elab "archiveBool% " id:str key:str : term => do
  return toExpr (← getField Bool id.getString key.getString)

-- OWE-6037
theorem receipt_roles :
    archiveString% "OWE-6037" "recovered" = "REC_GENESIS_SUITE_1790618314" ∧
    archiveString% "OWE-6037" "cited" = "REC_GENESIS_SUITE_1790611114" ∧
    archiveString% "OWE-6037" "recovered" ≠ archiveString% "OWE-6037" "cited" := by decide

-- OWE-6060
theorem mock_rates :
    archiveNats% "OWE-6060" "counts" = [24,24,24,24] ∧ archiveBool% "OWE-6060" "live" = false := by decide

-- OWE-6080
theorem prescribed_stale_score :
    archiveNats% "OWE-6080" "emitted_reports" = [0,0] ∧
    archiveNats% "OWE-6080" "delivered_reports" = archiveNats% "OWE-6080" "emitted_reports" ∧
    archiveString% "OWE-6080" "prescribed_phi1" = "1/6" := by decide

-- OWE-6091
theorem accepted_energy_increase :
    let v := archiveNats% "OWE-6091" "accepted_energy"
    v = [0,1,1,2] ∧ v[0]! < v[1]! ∧ v[1]! = v[2]! ∧ v[2]! < v[3]! := by decide

-- OWE-6377
theorem suffix_coverage :
    let k2 := archiveNat% "OWE-6377" "explicit_family.c056_b14_second_from_end"
    let k3 := archiveNat% "OWE-6377" "explicit_family.c056_b15_third_from_end"
    let kMax := archiveNat% "OWE-6377" "spec_max_k"
    archiveNat% "OWE-6377" "hidden_cases" = 64 ∧ k2 = 2 ∧ k3 = 3 ∧ kMax = 10 ∧
    2^k2 = 4 ∧ 2^k3 = 8 ∧ 2^kMax = 1024 := by decide

end Reasoning.AgentFour.RecordFacts
