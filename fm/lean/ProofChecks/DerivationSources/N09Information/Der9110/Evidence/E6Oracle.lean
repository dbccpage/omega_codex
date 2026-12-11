import Aleph.«1.1.0.0.112.LggrIZeroGate»
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate LggrIZeroGate.Source

def sample (n code : Nat) : List EvalTriple :=
  (List.range n).map fun k =>
    let v := code / 8^k
    ⟨v / 4 % 2 == 1,v / 2 % 2 == 1,v % 2 == 1⟩
def bit (b : Bool) : Nat := if b then 1 else 0
def require (b : Bool) (label : String) : IO Unit := if b then pure () else throw (IO.userError label)
def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh Rust table")
  let text ← IO.FS.readFile file
  let rows := ((text.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 37449) "sample coverage"
  let mut row := 0
  for n in List.range 6 do
    for code in List.range (8^n) do
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 9 && tok[0]! == toString n && tok[1]! == toString code) "sample identity/order"
      let ts := sample n code;let os := ts.map toOmega
      let count := egdCount ts
      let universal := ts.all isZDRTriple
      require (tok[2]! == toString count && count == EvaluatorGluingDefect.egd os) "nonzero count"
      require (tok[3]! == toString (bit universal) && universal == os.all EvaluatorGluingDefect.zdr && (count == 0) == universal) "universal ZDR"
      let ng := classCount isNGDTriple ts;let pg := classCount isPGDTriple ts;let zd := classCount isZDRTriple ts
      require (tok[4]! == toString ng && tok[5]! == toString pg && tok[6]! == toString zd && ng == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd os && pg == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.pgd os && zd == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.zdr os) "class counts"
      require (tok[7]! == toString (deltaSum ts) && deltaSum ts == EvaluatorGluingDefect.sumDelta os) "signed sum"
      let flags := ts.map isEGDTriple
      let flagText := if ts.isEmpty then "EMPTY" else String.intercalate "," (flags.map fun b => toString (bit b))
      require (tok[8]! == flagText && flags == os.map EvaluatorGluingDefect.nz) "occurrence flags"
      row := row+1
  require (row == rows.size) "unused row"
  IO.println "E6 VERIFIED: 37449 lists including empty; source/Omega EGD counts, universal ZDR, class counts, signed sums and occurrence flags agree"
