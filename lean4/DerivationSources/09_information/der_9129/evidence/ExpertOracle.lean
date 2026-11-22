import WitnessedDifference.ExpertAggregation
open WitnessedDifference FiniteHermitianization ConstructiveRationalHost ExpertAggregation
instance : Inhabited Q := ⟨0⟩
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError ("f5-experts: "++label))
def raw (n d : Int) : IO Q :=
  if hd : 0 < d then pure (Q.mk ⟨n,d,hd⟩)
  else throw (IO.userError "f5-experts: positive raw denominator")
def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "f5-experts: fraction fields")
  let n ← match ns.toInt? with
    | some n => pure n
    | none => throw (IO.userError "f5-experts: numerator")
  let d ← match ds.toNat? with
    | some d => pure d
    | none => throw (IO.userError "f5-experts: denominator")
  require (d > 0 && n.natAbs.gcd d == 1 && s == s!"{n}/{d}") "canonical fraction"
  raw n (Int.ofNat d)
def fields (row : String) (headers : List String) (extra : Nat) : IO (Array String) := do
  let t := (row.splitOn " ").toArray
  require (t.size == headers.length+extra) "field count"
  for i in List.range headers.length do
    require (t[i]! == headers[i]!) "row identity/order"
  pure t
def values (t : Array String) (start : Nat) (qs : List Q) : IO Unit := do
  for i in List.range qs.length do
    let expected ← fraction t[start+i]!
    require (qs[i]! == expected) "arithmetic values"



def main (args : List String) : IO Unit := do
  let p ← match args with | [p] => pure p | _ => throw (IO.userError "f5-experts: expected table")
  let lines := ((← IO.FS.readFile p).splitOn "\n").toArray
  require (lines.size==7771 && lines[7770]! == "") "coverage/final newline"
  let mut row := 0
  let mut supported := 0
  for n in [1:5] do
    for mask in [:2^n] do
      for ix in [:3^n] do
        let bits := (List.range n).map (fun j => mask/(2^j)%2 == 1)
        let weights := (List.range n).map (fun j => ix/(3^j)%3)
        let reports : List (Bool×Q) := bits.zip (weights.map (fun w => Q.ofInt (Int.ofNat w)))
        for ti in [:5] do
          let theta : Q := (Q.ofInt (Int.ofNat ti))/4
          let t := (lines[row]!.splitOn " ").toArray
          require (t.size==12) "field count"
          require (t[0]! == "E" && t[1]! == toString n && t[2]! == toString mask &&
            t[3]! == toString ix && t[4]! == toString ti &&
            t[5]! == String.intercalate "" (bits.map (fun b => if b then "1" else "0")) &&
            t[6]! == String.intercalate "" (weights.map toString)) "identity/order/input"
          let m ← fraction t[7]!
          let d ← fraction t[8]!
          require (m==acceptedMass reports && d==totalWeight reports) "mass/denominator"
          require (t[10]! == (if hard reports then "1" else "0") &&
            t[11]! == (if vote theta reports then "1" else "0")) "decisions"
          if 0<d then
            supported := supported+1
            let s ← fraction t[9]!
            require (s==score reports && 0≤s && s≤1) "score/bounds"
            require (!hard reports || vote theta reports) "acceptance inclusion"
          else
            require (t[9]! == "NONE" && vote theta reports==false) "zero total refusal"
          row := row+1
  require (row==7770 && supported==7620) "complete census"
  IO.println "F5 EXPERTS VERIFIED: 7770 exact cases; 7620 positive-total cases"
