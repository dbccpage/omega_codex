import WitnessedDifference.LggrILocalDashboard
open WitnessedDifference
open LggrIMetricDefinitions LggrIMetricDefinitions.Source
open LggrICountGap.Source

def sample (n code : Nat) : List EvalTriple := (List.range n).map fun k =>
  let v := code / 8^k
  ⟨v / 4 % 2 == 1,v / 2 % 2 == 1,v % 2 == 1⟩
def require (b : Bool) (label : String) : IO Unit := if b then pure () else throw (IO.userError label)
def encodeSource (ts : List EvalTriple) : List Nat := ts.map fun t =>
  (if t.e1 then 4 else 0)+(if t.e2 then 2 else 0)+(if t.eg then 1 else 0)
def encodeOmega (ts : List EvaluatorGluingDefect.EvalTriple) : List Nat := ts.map fun t =>
  (if t.e1 then 4 else 0)+(if t.e2 then 2 else 0)+(if t.eg then 1 else 0)
def checkDashboard (ts : List EvalTriple) (tok : Array String) (offset : Nat) (side : String) : IO Unit := do
  let os := ts.map toOmega
  let l := localPassCount ts;let g := globalPassCount ts
  let ng := classCount isNGDTriple ts;let ds := deltaSum ts
  require (tok[offset]! == toString l && l == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.loc os) (side++" local")
  require (tok[offset+1]! == toString g && g == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gpass os) (side++" global")
  require (tok[offset+2]! == toString ng && ng == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd os) (side++" NGD")
  require (tok[offset+3]! == toString ds && ds == EvaluatorGluingDefect.sumDelta os) (side++" delta")
def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh Rust table")
  require (encodeSource LggrILocalDashboard.Source.singletonAllGreen == [7] &&
    encodeSource LggrILocalDashboard.Source.singletonLocalGreenGlobalRed == [6]) "exact source fixture"
  require (encodeOmega EvaluatorGluingDefect.sampleA == [7,6] &&
    encodeOmega EvaluatorGluingDefect.sampleB == [7,7]) "exact Omega fixture"
  let text ← IO.FS.readFile file
  let rows := ((text.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 5329) "pair coverage"
  let mut row := 0
  for n in List.range 3 do
    for c in List.range (8^n) do
      for m in List.range 3 do
        for d in List.range (8^m) do
          let tok := (rows[row]!.splitOn " ").toArray
          require (tok.size == 13 && tok[0]! == toString n && tok[1]! == toString c && tok[2]! == toString m && tok[3]! == toString d) "pair identity/order"
          let a := sample n c;let b := sample m d
          checkDashboard a tok 4 "left";checkDashboard b tok 8 "right"
          let conditions := [decide (localPassCount a = localPassCount b),decide (a.length = b.length),
            decide (globalPassCount a ≠ globalPassCount b),decide (classCount isNGDTriple a ≠ classCount isNGDTriple b),decide (deltaSum a ≠ deltaSum b)]
          let bits := String.join (conditions.map fun x => if x then "1" else "0")
          require (tok[12]! == bits) "five conditions"
          row := row+1
  require (row == rows.size) "unused pair row"
  IO.println "E3 VERIFIED: 5329 sample pairs; all five conditions and both exact fixtures checked"
