import Aleph.«0.3.0.5.0.PricedFeatureSearch»
import Lean

open Lean Aleph.PricedFeatures

namespace PricedFeatureBenchmark

structure Sensor where
  id : String
  price : Nat
  bits : Array Bool
  deriving FromJson, Inhabited

structure Input where
  schema : String
  id : String
  cases : Array String
  base : Array Nat
  needSize : Nat
  need : Array Nat
  features : Array Sensor
  budget : Nat
  deriving FromJson

/-- Discharge shape and domain checks before forming indexed instruments. -/
def access (w : Input) : Except String (Access w.cases.size w.features.size) := do
  unless w.schema == "aleph-priced-features-v1" do throw "unknown schema"
  unless !w.id.isEmpty && w.cases.all (!·.isEmpty) && w.cases.toList.Nodup do throw "invalid case identifiers"
  unless w.base.size == w.cases.size && w.need.size == w.cases.size do throw "case or label count differs"
  unless w.features.all (fun f => !f.id.isEmpty && f.price > 0 && f.bits.size == w.cases.size) do
    throw "invalid instrument length, identifier or price"
  unless (w.features.toList.map Sensor.id).Nodup do throw "duplicate instrument identifier"
  let ns ← w.need.mapM fun value =>
    if h : value < w.needSize then pure (⟨value,h⟩ : Fin w.needSize) else throw "need outside its codomain"
  if length : ns.size = w.cases.size then
    let need (x : Fin w.cases.size) := ns[x.val]'(length.symm ▸ x.isLt)
    let prior (x : Fin w.cases.size) := w.base[x.val]!
    return {
      base := prior
      price := fun i => w.features[i].price
      bit := fun i x => w.features[i].bits[x.val]!
      budget := w.budget
      announced := if w.cases.size > 12 || w.features.size > 8 then [] else announce prior need
    }
  throw "decoded case count differs"

private def row (w : Input) (t : Access w.cases.size w.features.size)
    (c : Certificate t) (outcome : String) (ties : List (Certificate t)) : List (String × Json) :=
  let names (chosen : Certificate t) := chosen.selected.map fun i => w.features[i].id
  let records := (List.finRange w.cases.size).map fun x =>
    let (base,bits) := execute t c.selected x
    Json.mkObj [("base",toJson base),("bits",toJson bits)]
  [("outcome",.str outcome),("selected",toJson (names c)),("cost",toJson (cost t c.selected)),
   ("report",toJson records),("ties",toJson (ties.map names)),("imageAdequate",toJson true),
   ("totalDecoder",if w.needSize == 0 then .bool false else .null)]

private def result (w : Input) (t : Access w.cases.size w.features.size) : Verdict t → List (String × Json)
  | .alreadyAdequate c => row w t c "alreadyAdequate" [c]
  | .repaired c ties => row w t c "repaired" ties
  | .poolRefused e _ => [("outcome",.str "poolRefused"),("witness",toJson [e.1.val,e.2.val])]
  | .budgetRefused _ => [("outcome",.str "budgetRefused")]
  | .unsupported reason => [("outcome",.str "unsupported"),("reason",.str reason)]
  | .invalid reason => [("outcome",.str "invalid"),("reason",.str reason)]

private def timed (w : Input) (policy : Policy) (repeats : Nat) : IO Json := do
  let checked := access w
  let .ok t := checked |
    let reason := match checked with | .error e => e | .ok _ => "invalid input"
    return Json.mkObj [("task",.str w.id),("outcome",.str "invalid"),("reason",.str reason)]
  let proposal ← IO.mkRef ((.adequate, {}) : Proposal w.cases.size × SearchWork)
  let verdict ← IO.mkRef (Verdict.unsupported (t := t) "not run")
  let mut searchTimes := #[]
  let mut replayTimes := #[]
  for _ in [:repeats] do
    let begin ← IO.monoNanosNow
    proposal.set (search t policy)
    let stop ← IO.monoNanosNow
    let (candidate,_) ← proposal.get
    let certifyBegin ← IO.monoNanosNow
    verdict.set (replay t candidate)
    let certifyStop ← IO.monoNanosNow
    searchTimes := searchTimes.push (stop - begin)
    replayTimes := replayTimes.push (certifyStop - certifyBegin)
  let (_,work) ← proposal.get
  let declared := t.announced.map fun e => [e.1.val,e.2.val]
  return Json.mkObj <| [("task",.str w.id),("pairs",if w.cases.size > 12 || w.features.size > 8 then .null else toJson declared),
    ("tiesCompleteOnSuccess",toJson (policy != .greedy)),
    ("subsetEvaluations",toJson work.subsetEvaluations),("distinctSubsets",toJson work.distinctSubsets.size),
    ("instrumentReads",toJson work.instrumentReads),("peakPending",toJson work.peakPending),
    ("searchNs",toJson searchTimes),("replayNs",toJson replayTimes)] ++ result w t (← verdict.get)

private def selectPolicy : String → Option Policy
  | "greedy" => some .greedy | "exhaustive" => some .exhaustive | "witnessed" => some .witnessed | _ => none

def run (args : List String) : IO UInt32 := do
  let [name, fixture, rep] := args | throw (IO.userError "expected policy, input JSON array and repeat count")
  let some policy := selectPolicy name | throw (IO.userError "unknown policy")
  let some repeats := rep.toNat? | throw (IO.userError "invalid repeat count")
  unless repeats > 0 && repeats ≤ 100 do throw (IO.userError "repeat count must be between 1 and 100")
  let rows ← IO.ofExcept (Json.parse (← IO.FS.readFile fixture) >>= Json.getArr?)
  for item in rows do
    match fromJson? (α := Input) item with
    | .ok w => IO.println (← timed w policy repeats).compress
    | .error reason => IO.println (Json.mkObj [("task",(item.getObjVal? "id").toOption.getD .null),
       ("outcome",.str "invalid"),("reason",.str reason)]).compress
  return 0

end PricedFeatureBenchmark

def main := PricedFeatureBenchmark.run
