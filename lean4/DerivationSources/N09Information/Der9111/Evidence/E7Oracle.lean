import WitnessedDifference.LggrIDecomposition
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
      let obsE ← match tok[2]!.toNat? with | some x => pure x | none => throw (IO.userError "invalid EGD count")
      let obsN ← match tok[4]!.toNat? with | some x => pure x | none => throw (IO.userError "invalid NGD count")
      let obsP ← match tok[5]!.toNat? with | some x => pure x | none => throw (IO.userError "invalid PGD count")
      let obsZ ← match tok[6]!.toNat? with | some x => pure x | none => throw (IO.userError "invalid ZDR count")
      require (obsE == obsN+obsP) "EGD split"
      require (obsE+obsZ == n) "EGD/ZDR partition"
      require (obsZ ≤ n && obsE == n-obsZ) "guarded complement"
      let ts := sample n code;let os := ts.map toOmega
      let count := egdCount ts
      let universal := ts.all isZDRTriple
      require (tok[2]! == toString count && count == EvaluatorGluingDefect.egd os) "nonzero count"
      require (tok[3]! == toString (bit universal) && universal == os.all EvaluatorGluingDefect.zdr && (count == 0) == universal) "universal ZDR"
      let ng := classCount isNGDTriple ts;let pg := classCount isPGDTriple ts;let zd := classCount isZDRTriple ts
      require (tok[4]! == toString ng && tok[5]! == toString pg && tok[6]! == toString zd && ng == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd os && pg == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.pgd os && zd == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.zdr os) "class counts"
      require (count == ng+pg && count+zd == ts.length && zd ≤ ts.length && count == ts.length-zd) "source decomposition"
      let oe := EvaluatorGluingDefect.egd os;let oz := EvaluatorGluingDefect.cnt EvaluatorGluingDefect.zdr os
      require (oe == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd os+EvaluatorGluingDefect.cnt EvaluatorGluingDefect.pgd os && oe+oz == os.length && oz ≤ os.length && oe == os.length-oz) "Omega decomposition"
      require (tok[7]! == toString (deltaSum ts) && deltaSum ts == EvaluatorGluingDefect.sumDelta os) "signed sum"
      let flags := ts.map isEGDTriple
      let flagText := if ts.isEmpty then "EMPTY" else String.intercalate "," (flags.map fun b => toString (bit b))
      require (tok[8]! == flagText && flags == os.map EvaluatorGluingDefect.nz) "occurrence flags"
      row := row+1
  require (row == rows.size) "unused row"
  IO.println "E7 VERIFIED: 37449 lists; both additive identities, guarded complement and exact source/Omega occurrence counts agree on the reused E6 fixture"
