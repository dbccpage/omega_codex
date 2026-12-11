import Aleph.«1.1.0.0.111.LggrISignedBalance»
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source

def sample (n code : Nat) : List EvalTriple :=
  (List.range n).map fun k =>
    let v := code / 8^k
    ⟨v / 4 % 2 == 1,v / 2 % 2 == 1,v % 2 == 1⟩
def bit (b : Bool) : Nat := if b then 1 else 0
def require (b : Bool) (label : String) : IO Unit := if b then pure () else throw (IO.userError label)
def natField (s : String) : IO Nat := match s.toNat? with
  | some n => pure n | none => throw (IO.userError "invalid natural count")
def intField (s : String) : IO Int := match s.toInt? with
  | some n => pure n | none => throw (IO.userError "invalid signed count")
def rowsOf (p : String) : IO (Array String) := do
  let text ← IO.FS.readFile p
  pure (((text.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray)
def main (args : List String) : IO Unit := do
  let (pa,pb) ← match args with | [a,b] => pure (a,b) | _ => throw (IO.userError "expected fresh E6 and E2 tables")
  let rows ← rowsOf pa;let gaps ← rowsOf pb
  require (rows.size == 37449 && gaps.size == 37449) "sample coverage"
  let mut row := 0
  for n in List.range 6 do
    for code in List.range (8^n) do
      let tok := (rows[row]!.splitOn " ").toArray
      let gt := (gaps[row]!.splitOn " ").toArray
      require (tok.size == 9 && tok[0]! == toString n && tok[1]! == toString code) "sample identity/order"
      require (gt.size == 7 && gt[0]! == tok[0]! && gt[1]! == tok[1]!) "cross-table identity/order"
      let obsN ← natField tok[4]!;let obsP ← natField tok[5]!
      let obsD ← intField tok[7]!
      let obsL ← natField gt[2]!;let obsG ← natField gt[3]!
      let obsGap ← intField gt[4]!;let obsGapD ← intField gt[5]!
      require (obsD == (obsP : Int)-(obsN : Int)) "signed class balance"
      require (obsGap == (obsG : Int)-(obsL : Int)) "signed pass gap"
      require (obsGapD == obsD && obsGap == obsD) "cross-table signed sum"
      require ((obsD == 0) == (obsN == obsP) && (obsG == obsL) == (obsN == obsP)) "zero balance iff"
      let ts := sample n code;let os := ts.map toOmega
      let ng := classCount isNGDTriple ts;let pg := classCount isPGDTriple ts;let zd := classCount isZDRTriple ts
      let ds := deltaSum ts;let l := localPassCount ts;let g := globalPassCount ts
      require (tok[2]! == toString (egdCount ts) && egdCount ts == EvaluatorGluingDefect.egd os) "nonzero count"
      require (tok[3]! == toString (bit (ts.all isZDRTriple)) && ts.all isZDRTriple == os.all EvaluatorGluingDefect.zdr) "all ZDR"
      require (tok[4]! == toString ng && tok[5]! == toString pg && tok[6]! == toString zd && ng == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd os && pg == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.pgd os && zd == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.zdr os) "class counts"
      require (gt[2]! == toString l && l == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.loc os) "local count"
      require (gt[3]! == toString g && g == EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gpass os) "global count"
      require (tok[7]! == toString ds && ds == EvaluatorGluingDefect.sumDelta os) "signed sum"
      require (ds == (pg : Int)-(ng : Int) && (g : Int)-(l : Int) == ds && (ds == 0) == (ng == pg) && (g == l) == (ng == pg)) "source signed identities"
      let ods := EvaluatorGluingDefect.sumDelta os;let ong := EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd os;let opg := EvaluatorGluingDefect.cnt EvaluatorGluingDefect.pgd os
      require (ods == (opg : Int)-(ong : Int) && (ods == 0) == (ong == opg)) "Omega signed identities"
      let flags := ts.map isEGDTriple
      let flagText := if ts.isEmpty then "EMPTY" else String.intercalate "," (flags.map fun b => toString (bit b))
      require (tok[8]! == flagText && flags == os.map EvaluatorGluingDefect.nz) "occurrence flags"
      let deltas := ts.map fun t => PaperAE004.deltaEval t.e1 t.e2 t.eg
      let deltaText := if ts.isEmpty then "EMPTY" else String.intercalate "," (deltas.map toString)
      require (gt[6]! == deltaText && deltas == os.map EvaluatorGluingDefect.delta) "pointwise defects"
      row := row+1
  require (row == rows.size && row == gaps.size) "unused row"
  IO.println "E8 VERIFIED: 37449 lists; signed PGD-minus-NGD balance, pass gap, zero-balance iff and exact source/Omega occurrences agree on reused E6/E2 fixtures"
