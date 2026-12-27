import Aleph.«0.8.2.3.0.TaskBoundReplay»
import Lean

/-! Export the actual two-event execution from the original `tied-feasible` task. -/
namespace TaskBoundExport

open Lean Aleph.TaskBoundReplay Aleph.TaskBoundReplay.TiedExample

def name (i : Fin 5) : String :=
  #["constant", "first-pair", "both", "inverse-both", "second-pair"][i.val]!

def original : Json := Json.mkObj [
  ("schema", .str "aleph-priced-features-v1"), ("id", .str "tied-feasible"),
  ("cases", toJson ((List.finRange 4).map fun x => "c" ++ toString x.val)),
  ("base", toJson ((List.finRange 4).map task.base)),
  ("needSize", toJson 2), ("need", toJson ((List.finRange 4).map fun x => (need x).val)),
  ("features", toJson ((List.finRange 5).map fun i => Json.mkObj [
    ("id", .str (name i)), ("price", toJson (task.price i)),
    ("bits", toJson ((List.finRange 4).map (task.bit i)))])), ("budget", toJson task.budget)]

def pairs (ps : List (Aleph.PricedFeatures.Pair n)) := toJson (ps.map fun (a,b) => [a.val,b.val])

def certificate : Json := Json.mkObj [
  ("task", .str "tied-feasible"),
  ("taskBinding", .str "4553bc94f921824e39e54df97033b790095088479d1dee1a3d92155791ab190e"),
  ("outcome", .str "repaired"), ("initial", pairs receipt.initial),
  ("selected", toJson (receipt.selected.map name)), ("cost", toJson receipt.paid),
  ("report", toJson (receipt.report.map fun (prior, bits) =>
    Json.mkObj [("base", toJson prior), ("bits", toJson bits)])), ("normal", toJson receipt.labels),
  ("trace", toJson (receipt.events.map fun e => Json.mkObj [("ordinal", toJson e.ordinal.val),
    ("instrument", .str (name e.ordinal)), ("spent", toJson e.spent), ("active", pairs e.active)]))]

end TaskBoundExport

def main : IO Unit := IO.println (Lean.Json.mkObj [
  ("task", TaskBoundExport.original), ("receipt", TaskBoundExport.certificate)]).compress
