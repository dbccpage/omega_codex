/-! Appended to DyadicSchedules.lean; executes its actual finite dyadic definitions. -/
namespace DyadicOracle
open WitnessedDifference FiniteHermitianization ConstructiveRationalHost
open WitnessedDifference.DyadicPresentation WitnessedDifference.LocalCalculus
open F2IntervalDomain F2FundamentalCalculus F2DyadicSchedules
set_option warn.classDefReducibility false
instance : Inhabited Q := ⟨0⟩
instance : Inhabited (UnitPoint Q) := ⟨leftEnd⟩
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
  Lean.Grind.Semiring.nsmul Lean.Grind.Ring.zsmul Lean.Grind.Semiring.npow Lean.Grind.Field.zpow

def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError ("f2-dyadic: " ++ label))

def raw (n d : Int) : IO Q :=
  if hd : 0 < d then pure (Q.mk ⟨n, d, hd⟩)
  else throw (IO.userError "f2-dyadic: positive denominator")

def fraction (s : String) : IO Q := do
  let (ns, ds) ← match s.splitOn "/" with
    | [n, d] => pure (n, d)
    | _ => throw (IO.userError "f2-dyadic: fraction fields")
  let n ← match ns.toInt? with | some n => pure n | none => throw (IO.userError "f2-dyadic: numerator")
  let d ← match ds.toNat? with | some d => pure d | none => throw (IO.userError "f2-dyadic: denominator")
  require (d > 0 && n.natAbs.gcd d == 1 && s == s!"{n}/{d}") "canonical fraction"
  raw n (Int.ofNat d)

def values (row : String) (headers : List String) (qs : List Q) : IO Unit := do
  let t := (row.splitOn " ").toArray
  require (t.size == headers.length + qs.length) "field count"
  for i in List.range headers.length do
    require (t[i]! == headers[i]!) "row identity/order"
  for i in List.range qs.length do
    let expected ← fraction t[headers.length + i]!
    require (qs[i]! == expected) "arithmetic values"

def point (x : Q) : IO (UnitPoint Q) :=
  if h : InUnit x then pure ⟨x, h⟩ else throw (IO.userError "f2-dyadic: interval point")

def pathFrom (a : UnitPoint Q) : (xs : List (UnitPoint Q)) → IO (Σ b : UnitPoint Q, Partition a b)
  | [] => pure ⟨a, .nil a⟩
  | x :: xs => do
    if h : a.val < x.val then
      let ⟨b, p⟩ ← pathFrom x xs
      pure ⟨b, .cons h p⟩
    else throw (IO.userError "f2-dyadic: strictly increasing partition")

structure Path where
  a : UnitPoint Q
  b : UnitPoint Q
  value : Partition a b

def path (xs : List Q) : IO Path := do
  let ps ← xs.mapM point
  match ps with
  | [] => throw (IO.userError "f2-dyadic: nonempty point list")
  | a :: tail =>
    let ⟨b, p⟩ ← pathFrom a tail
    pure ⟨a, b, p⟩

def intervalPair (iv : Nat) : IO (UnitPoint Q × UnitPoint Q) := do
  let (a, b) ← match iv with
    | 0 => pure ((0 : Q), (1 : Q))
    | 1 => pure (← raw 1 5, ← raw 4 5)
    | 2 => pure (← raw 1 7, ← raw 5 7)
    | 3 => pure ((0 : Q), ← raw 3 4)
    | 4 => pure (← raw 1 4, (1 : Q))
    | 5 => pure ((0 : Q), (0 : Q))
    | 6 => pure (← raw 1 2, ← raw 1 2)
    | _ => throw (IO.userError "f2-dyadic: unknown interval")
  pure (← point a, ← point b)

def curve (k : Nat) : UnitPoint Q → Q :=
  match k with
  | 0 => fun x => 3 * x.val - 2
  | 1 => squareCurve
  | 2 => peakCurve
  | _ => bowlCurve WitnessedDifference.ActivationScore.mid

def slope (k : Nat) : UnitPoint Q → Q :=
  match k with
  | 0 => fun _ => 3
  | 1 => squareSlope
  | 2 => peakSlope
  | _ => bowlSlope WitnessedDifference.ActivationScore.mid

def nonunifCuts (uid : Nat) : IO (List Q) :=
  match uid with
  | 0 => do pure [0, ← raw 1 7, ← raw 2 5, ← raw 9 10, 1]
  | 1 => do pure [← raw 1 5, ← raw 3 10, ← raw 7 10, ← raw 4 5]
  | 2 => do pure [0, ← raw 1 9, ← raw 8 9, 1]
  | _ => throw (IO.userError "f2-dyadic: unknown nonuniform partition")

def archPairs : List (Int × Int) :=
  [(-17, 3), (-3, 1), (-1, 2), (0, 1), (1, 7), (6, 7),
   (1, 1), (5, 1), (23, 5), (100, 7), (255, 4), (1024, 3)]

def strictlyIncreasing : List Q → Bool
  | [] | [_] => true
  | x :: y :: rest => decide (x < y) && strictlyIncreasing (y :: rest)

def checkTable (text : String) : IO Unit := do
  let rows := ((text.replace "\r\n" "\n").splitOn "\n").toArray
  require (rows.size == 742 && rows[741]! == "") "coverage/final newline"
  let mut row := 0
  for iv in List.range 7 do
    let (a, b) ← intervalPair iv
    if hle : a.val ≤ b.val then
      let len := b.val - a.val
      for n in List.range 7 do
        let P := dyadicPartition a b hle n
        let ordQ : Q := Q.ofInt (Int.ofNat (order n))
        let m := P.mesh
        let szQ : Q := Q.ofInt (Int.ofNat P.size)
        require (m == len / ordQ) "dyadic mesh formula"
        if a.val == b.val then
          require (P.size == 0 && partitionCuts P == [a.val]) "empty partition on equal endpoints"
        else
          let expectedCuts := (List.range (order n + 1)).map (dyadicGrid a.val b.val n)
          require (P.size == order n && partitionCuts P == expectedCuts &&
            strictlyIncreasing (partitionCuts P)) "positive-length dyadic cuts"
        for k in List.range 4 do
          let F := curve k
          let g := slope k
          let endpoint := increment F a b
          let linSum := P.sum (linear g)
          let remSum := P.sum (remainder F g)
          let bound := if k == 0 then (0 : Q) else (len * len) / ordQ
          values rows[row]! ["D", toString iv, toString n, toString k]
            [szQ, m, endpoint, linSum, remSum, bound]
          require (endpoint == linSum + remSum && mag remSum ≤ bound) "dyadic telescope/bound"
          if k == 0 then require (remSum == 0) "affine exactness"
          else if k == 2 then require (remSum == -bound) "peak exact remainder"
          else require (remSum == bound) "quadratic exact remainder"
          row := row + 1
    else
      throw (IO.userError "f2-dyadic: forward interval expected")

  for iv in List.range 7 do
    let (a, b) ← intervalPair iv
    for n in List.range 7 do
      let ordQ : Q := Q.ofInt (Int.ofNat (order n))
      let g0 := dyadicGrid a.val b.val n 0
      let g1 := dyadicGrid a.val b.val n (if n == 0 then 0 else 1)
      let gend := dyadicGrid a.val b.val n (order n)
      let step := (b.val - a.val) / ordQ
      values rows[row]! ["G", toString iv, toString n] [g0, g1, gend, step]
      require (g0 == a.val && gend == b.val) "grid endpoint coverage"
      require (dyadicGrid a.val b.val (n + 1) 0 == g0 &&
        dyadicGrid a.val b.val (n + 1) 1 == midVal g0 (dyadicGrid a.val b.val n 1)) "grid midpoint refinement"
      row := row + 1

  let pts ← ([0, ← raw 1 5, ← raw 1 2, ← raw 4 5, 1] : List Q).mapM point
  let ptArr := pts.toArray
  for ix in List.range 5 do
    for iy in List.range 5 do
      let x := ptArr[ix]!
      let y := ptArr[iy]!
      let dist := mag (y.val - x.val)
      for n in [0, 2, 4, 6] do
        let ordQ : Q := Q.ofInt (Int.ofNat (order n))
        for k in List.range 4 do
          let F := curve k
          let g := slope k
          let incXY := increment F x y
          let oriXY := orientedDyadicSum g x y n
          let oriYX := orientedDyadicSum g y x n
          let errAbs := mag (incXY - oriXY)
          let bound := if k == 0 then (0 : Q) else (dist * dist) / ordQ
          values rows[row]! ["O", toString ix, toString iy, toString n, toString k]
            [incXY, oriXY, oriYX, errAbs, bound]
          require (oriYX == -oriXY && errAbs ≤ bound) "oriented antisymmetry/error"
          row := row + 1

  for uid in List.range 3 do
    let U ← path (← nonunifCuts uid)
    if hle : U.a.val ≤ U.b.val then
      let len := U.b.val - U.a.val
      let um := U.value.mesh
      for n in List.range 7 do
        let D := dyadicPartition U.a U.b hle n
        let dm := D.mesh
        for k in List.range 4 do
          let g := slope k
          let dSum := D.sum (linear g)
          let uSum := U.value.sum (linear g)
          let diffAbs := mag (dSum - uSum)
          let compBound := if k == 0 then (0 : Q) else (2 * dm + 2 * um) * len
          values rows[row]! ["U", toString uid, toString n, toString k]
            [dSum, uSum, diffAbs, compBound]
          require (diffAbs ≤ compBound) "nonuniform vs dyadic comparison bound"
          row := row + 1
    else
      throw (IO.userError "f2-dyadic: ordered nonuniform endpoints")

  let pairs := archPairs.toArray
  for qid in List.range 12 do
    let (num, den) := pairs[qid]!
    let q ← raw num den
    let qScaled ← raw (3 * num) (3 * den)
    let up := ratUpperNat q
    let upSel := (ratArchimedeanSelector.select q).val
    let upScaled := ratUpperNat qScaled
    let upQ : Q := Q.ofInt (Int.ofNat up)
    let gap := upQ - q
    values rows[row]! ["A", toString qid] [q, upQ, gap]
    require (up == upSel && up == upScaled && decide (0 < gap)) "Archimedean selector invariance/positivity"
    row := row + 1

  require (row == 741) "final coverage"

def main (args : List String) : IO Unit := do
  let p ← match args with | [p] => pure p | _ => throw (IO.userError "f2-dyadic: expected table")
  checkTable (← IO.FS.readFile p)
  IO.println "F2 DYADIC VERIFIED: 741 rows; levels 0..6, cuts, signed reversals, nonuniform comparisons and Q selector"
end DyadicOracle
def main := DyadicOracle.main
