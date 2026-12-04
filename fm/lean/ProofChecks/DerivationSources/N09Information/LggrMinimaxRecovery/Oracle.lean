import MinimaxRecovery
open LggrMinimaxRecovery WitnessedDifference FiniteHermitianization LocalCalculus
instance : Inhabited Q := ⟨0⟩

def require (ok : Bool) (label : String) : IO Unit :=
  if ok then pure () else throw (IO.userError ("minimax: " ++ label))
def natural (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError "minimax: natural")
def fraction (s : String) : IO Q := do
  let (ns,ds) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | _ => throw (IO.userError "minimax: fraction")
  let n ← match ns.toInt? with
    | some n => pure n
    | none => throw (IO.userError "minimax: numerator")
  let d ← natural ds
  require (n.natAbs.gcd d == 1 && s == s!"{n}/{d}") "canonical fraction"
  if hd : 0 < (Int.ofNat d) then pure (Q.mk ⟨n,Int.ofNat d,hd⟩)
  else throw (IO.userError "minimax: denominator")
def qmax (a b : Q) : Q := if a ≤ b then b else a
def qmin (a b : Q) : Q := if a ≤ b then a else b
def worstQ (xs : List Q) : Q := xs.foldl qmax 0

def main (args : List String) : IO Unit := do
  let path ← match args with
    | [p] => pure p
    | _ => throw (IO.userError "minimax: expected table path")
  let text ← IO.FS.readFile path
  let rows := ((text.replace "\r\n" "\n").splitOn "\n").toArray
  require (rows.size > 1 && rows[rows.size-1]! == "") "final newline"
  for id in List.range (rows.size-1) do
    let t := (rows[id]!.splitOn " ").toArray
    require (t.size ≥ 7 && t[0]! == toString id) "row identity"
    let n ← natural t[1]!
    require (t.size == 7+3*n) "row length"
    let mut ps : Array Nat := #[]
    let mut fs : Array Q := #[]
    for i in List.range n do
      let p ← natural t[2+2*i]!
      require (p < 2) "report domain"
      ps := ps.push p
      fs := fs.push (← fraction t[3+2*i]!)
    let g0 ← fraction t[2+2*n]!
    let g1 ← fraction t[3+2*n]!
    let expectedW ← fraction t[4+2*n]!
    let expectedR ← fraction t[5+2*n]!
    let expectedG ← fraction t[6+2*n]!
    let ix := List.range n
    let width := worstQ (ix.flatMap fun x => ix.filterMap fun y =>
      if ps[x]! == ps[y]! then some (mag (fs[y]!-fs[x]!)) else none)
    require (width == expectedW) "maximal gap"
    require (half width == expectedR) "minimax radius"
    let mut errors : List Q := []
    for x in ix do
      let vs := (ix.filter (fun y => ps[y]! == ps[x]!)).map (fun y => fs[y]!)
      let lo := vs.foldl qmin fs[x]!
      let hi := vs.foldl qmax fs[x]!
      let midpoint := half (lo+hi)
      require (midpoint == (← fraction t[7+2*n+x]!)) "fiber midpoint"
      errors := mag (fs[x]!-midpoint)::errors
    require (worstQ errors == expectedR) "midpoint attainment"
    let ge := worstQ (ix.map fun x => mag (fs[x]!-(if ps[x]! == 0 then g0 else g1)))
    require (ge == expectedG && decide (expectedR ≤ ge)) "decoder error/floor"
  IO.println s!"RATIONAL_MINIMAX_VERIFIED {rows.size-1}"
