import Aleph.«1.1.0.0.108.LggrINormalForms»
open WitnessedDifference LggrINormalForms LggrIMetricDefinitions LggrIMetricDefinitions.Source
open PaperAE004

def point (i : Nat) : EvalTriple := ⟨i/4%2 == 1,i/2%2 == 1,i%2 == 1⟩
def bit (b : Bool) : Nat := if b then 1 else 0
def require (b : Bool) (label : String) : IO Unit := if b then pure () else throw (IO.userError label)
def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh Rust table")
  let raw ← IO.FS.readFile file
  let rows := ((raw.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 8) "row coverage"
  for i in List.range 8 do
    let t := point i;let o := toOmega t
    let tok := (rows[i]!.splitOn " ").toArray
    require (tok.size == 12 && tok[0]! == toString i && tok[1]! == toString (bit t.e1) && tok[2]! == toString (bit t.e2) && tok[3]! == toString (bit t.eg)) "row identity"
    require (tok[4]! == toString (localProduct t.e1 t.e2) && localProduct t.e1 t.e2 == EvaluatorGluingDefect.b2i (EvaluatorGluingDefect.loc o)) "local product"
    require (tok[5]! == toString (deltaEval t.e1 t.e2 t.eg) && deltaEval t.e1 t.e2 t.eg == EvaluatorGluingDefect.delta o) "signed defect"
    let source := [isNGDTriple t,isPGDTriple t,isZDRTriple t]
    let target := [EvaluatorGluingDefect.ngd o,EvaluatorGluingDefect.pgd o,EvaluatorGluingDefect.zdr o]
    let signed := [EvaluatorGluingDefect.delta o == -1,EvaluatorGluingDefect.delta o == 1,EvaluatorGluingDefect.delta o == 0]
    let semantic := [decide (localProduct t.e1 t.e2 = 1 ∧ b2i t.eg = 0),decide (localProduct t.e1 t.e2 = 0 ∧ b2i t.eg = 1),decide (b2i t.eg = localProduct t.e1 t.e2)]
    let omegaSemantic := [EvaluatorGluingDefect.loc o && !o.eg,!EvaluatorGluingDefect.loc o && o.eg,o.eg == EvaluatorGluingDefect.loc o]
    let labels := ["NGD","PGD","ZDR"]
    for k in List.range 3 do
      require (tok[k+6]! == toString (bit source[k]!) && source[k]! == target[k]! && source[k]! == signed[k]!) (labels[k]!++" class")
      require (tok[k+9]! == toString (bit semantic[k]!) && semantic[k]! == omegaSemantic[k]! && source[k]! == semantic[k]!) (labels[k]!++" semantics")
  IO.println "E5 VERIFIED: all 8 Boolean triples; source/Omega predicates, signed classes and three semantic equivalences checked"
