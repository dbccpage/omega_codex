import Aleph.«1.1.0.0.105.LggrILocalQuotient»
open WitnessedDifference LggrILocalQuotient LggrILocalQuotient.Source
open LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source

def point (i : Nat) : EvalTriple := ⟨i/4%2 == 1,i/2%2 == 1,i%2 == 1⟩
def sq (i : Nat) : SourceQuotient := OmegaCore.PrimitiveDifference.classOf localDashboardPrimitiveDifference (point i)
def oq (i : Nat) : OmegaQuotient := Quotient.mk omegaLocalSetoid (toOmega (point i))
def sc (q : SourceQuotient) : Nat := if sourceLocalReadout q then 6 else 0
def tc (q : OmegaQuotient) : Nat := if omegaLocalReadout q then 0 else 2
def b (v : Bool) : Nat := if v then 1 else 0
def require (v : Bool) (label : String) : IO Unit := if v then pure () else throw (IO.userError label)
def targetSame (i j : Nat) : Bool := EvaluatorGluingDefect.loc (toOmega (point i)) == EvaluatorGluingDefect.loc (toOmega (point j))
def val (base code i : Nat) : Nat := code / base^i % base

def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh Rust table")
  let raw ← IO.FS.readFile file
  let rows := ((raw.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 6889) "row coverage"
  let mut row := 0
  for i in List.range 8 do
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 10 && tok[0]! == "C" && tok[1]! == toString i && tok[2]! == toString (7-i)) "carrier identity"
    require (tok[3]! == toString (sc (sq i))) "source class"
    require (tok[4]! == toString (tc (toOmegaQuotient (sq i))) && tc (toOmegaQuotient (sq i)) == tc (oq i)) "target class"
    require (tok[5]! == toString (sc (fromOmegaQuotient (toOmegaQuotient (sq i)))) && sc (fromOmegaQuotient (oq i)) == sc (sq i)) "source roundtrip"
    require (tok[6]! == toString (tc (toOmegaQuotient (fromOmegaQuotient (oq i))))) "target roundtrip"
    require (tok[7]! == toString (b (sourceLocalReadout (sq i))) && sourceLocalReadout (sq i) == omegaLocalReadout (toOmegaQuotient (sq i))) "local readout"
    require (tok[8]! == toString (b (isGlobalGreenTriple (point i))) && isGlobalGreenTriple (point i) == EvaluatorGluingDefect.gpass (toOmega (point i))) "global readout"
    require (tok[9]! == toString (tripleEvaluatorDefect (point i)) && tripleEvaluatorDefect (point i) == EvaluatorGluingDefect.delta (toOmega (point i))) "signed readout"
    row := row+1
  for i in List.range 8 do
    for j in List.range 8 do
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 7 && tok[0]! == "P" && tok[1]! == toString i && tok[2]! == toString j) "pair identity"
      let sr := sameLocalGreenDiff (point i) (point j)
      let tr := targetSame i j
      let se := sc (sq i) == sc (sq j)
      let te := tc (toOmegaQuotient (sq i)) == tc (toOmegaQuotient (sq j))
      require (tok[3]! == toString (b sr) && tok[4]! == toString (b tr) && tok[5]! == toString (b se) && tok[6]! == toString (b te) && sr == tr && sr == se && sr == te) "pair relation"
      row := row+1
  let carrier := List.range 8
  for (tag,base) in [("B",2),("D",3)] do
    let mut descending := 0
    for code in List.range (base^8) do
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 6 && tok[0]! == tag && tok[1]! == toString code) "readout identity"
      let v := val base code
      let sourceCongruent := carrier.all fun i => carrier.all fun j => !(sameLocalGreenDiff (point i) (point j)) || v i == v j
      let targetCongruent := carrier.all fun i => carrier.all fun j => !(targetSame i j) || v i == v j
      let sourceFactor := carrier.all fun i => v (sc (sq i)) == v i
      let targetFactor := carrier.all fun i => v (7-tc (toOmegaQuotient (sq i))) == v i
      let results := [sourceCongruent,sourceFactor,targetCongruent,targetFactor]
      for k in List.range 4 do
        require (tok[k+2]! == toString (b results[k]!) && results[k]! == sourceCongruent) "factor decision"
      if sourceCongruent then descending := descending+1
      row := row+1
    require (descending == base^2) "descending readout census"
  require (row == rows.size) "unused row"
  IO.println "E4 VERIFIED: 8 carriers; 64 pairs; 256 Boolean and 6561 ternary readouts; actual quotient maps checked"
