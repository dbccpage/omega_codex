set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

/-
Choice-free finite checks for card deletion, report-fibre actions,
query closure, reserve pairs, order tables, and growth words.
Empty import closure.
The fibre criterion stays at the action-sufficiency result.
The relational no-go stays at the carried reading.
Institutional reading stays at the carried institution result.
Contextual checks stay at the carried comparison result.
Seeded labels, sealed hashes, frozen rows, host clocks, and topic prose are not restated.
-/

namespace SyntheticTrials

def bits (mask length : Nat) : List Nat :=
  (List.range length).map fun i => (mask >>> i) &&& 1

def removeFirstOne : List Nat → List Nat
  | [] => []
  | 1 :: rest => rest
  | b :: rest => b :: removeFirstOne rest

def hasZero : List Nat → Bool
  | [] => false
  | 0 :: _ => true
  | _ :: rest => hasZero rest

def deleteSpend : List Nat → Nat
  | [] => 0
  | 0 :: _ => 1
  | _ :: rest => deleteSpend rest + 1

def runBits (program input : List Nat) : List Nat × Nat :=
  if hasZero program then (removeFirstOne input, deleteSpend program)
  else (input, program.length)

def cardPrograms : List (List Nat) := [[1, 1, 0], [1, 0], [0]]

def cardBand : Bool :=
  (List.range 9).all fun length =>
    (List.range (2 ^ length)).all fun mask =>
      let input := bits mask length
      let expected := removeFirstOne input
      cardPrograms.all fun program =>
        runBits program input == (expected, program.length)

def checkedCards : Nat :=
  (List.range 9).foldl (fun acc length => acc + (2 ^ length)) 0

theorem card_band : cardBand = true ∧ checkedCards = 511 := by
  decide

theorem adopted_trace :
    runBits [1, 1, 0] [1, 1, 0] = ([1, 0], 3) ∧
      runBits [1, 0] [1, 0] = ([0], 2) ∧
      runBits [0] [0] = ([0], 1) ∧
      runBits [0] [0] = ([0], 1) := by
  decide

theorem delete_placement :
    runBits [1, 1] [1, 0, 1] = ([1, 0, 1], 2) ∧
      runBits [0, 1] [1, 1] = ([1], 1) ∧
      runBits [] [] = ([], 0) := by
  decide

def permits (allowed state action : Nat) : Bool :=
  ((allowed >>> (2 * state + action)) &&& 1) == 1

def reportBit (labels state : Nat) : Nat :=
  (labels >>> state) &&& 1

def fiberCommon (states labels allowed : Nat) : Bool :=
  [0, 1].all fun report =>
    let rows := (List.range states).filter fun s => reportBit labels s == report
    rows.isEmpty ||
      (List.range 2).any fun action => rows.all fun s => permits allowed s action

def policyExists (states labels allowed : Nat) : Bool :=
  (List.range 4).any fun policy =>
    (List.range states).all fun state =>
      permits allowed state ((policy >>> reportBit labels state) &&& 1)

def fiberBand : Bool :=
  (List.range 4).all fun states =>
    (List.range (2 ^ states)).all fun labels =>
      (List.range (4 ^ states)).all fun allowed =>
        fiberCommon states labels allowed == policyExists states labels allowed

def fiberCases : Nat :=
  (List.range 4).foldl (fun acc states => acc + ((2 ^ states) * (4 ^ states))) 0

theorem fiber_band : fiberBand = true ∧ fiberCases = 585 := by
  decide

theorem fiber_examples :
    fiberCommon 2 0 9 = false ∧ policyExists 2 0 9 = false ∧
      fiberCommon 2 0 5 = true ∧ policyExists 2 0 5 = true ∧
      fiberCommon 2 2 9 = true ∧ policyExists 2 2 9 = true := by
  decide

def qmasks : List Nat := [4, 2, 1, 6, 5, 3, 7]

def bitParity (n : Nat) : Nat :=
  ((n >>> 0) &&& 1) ^^^ ((n >>> 1) &&& 1) ^^^ ((n >>> 2) &&& 1)

def queryValue (mask world : Nat) : Nat :=
  bitParity (world &&& mask)

def agrees (observed truth world : Nat) : Bool :=
  (world &&& observed) == (truth &&& observed)

def constantOn (observed truth query : Nat) : Bool :=
  let vals := (List.range 8).filter (agrees observed truth) |>.map (queryValue query)
  match vals with
  | [] => false
  | v :: rest => rest.all fun w => w == v

def missingBits (observed : Nat) : Nat :=
  7 ^^^ (observed &&& 7)

def determined (observed query : Nat) : Bool :=
  (query &&& missingBits observed) == 0

def knownCount (observed : Nat) : Nat :=
  (qmasks.filter (determined observed)).length

def closureBand : Bool :=
  (List.range 8).all fun observed =>
    (List.range 8).all fun truth =>
      qmasks.all fun query =>
        constantOn observed truth query == determined observed query

theorem closure_band : closureBand = true ∧ qmasks.length = 7 := by
  decide

theorem known_counts :
    knownCount 0 = 0 ∧ knownCount 4 = 1 ∧ knownCount 6 = 3 ∧
      knownCount 7 = 7 ∧ knownCount 3 = 3 := by
  decide

def cleanObserved (round : Nat) : Nat :=
  let y := if decide (round >= 1) then 2 else 0
  let z := if decide (round >= 2) then 1 else 0
  4 ||| y ||| z

def cleanCaps : List Nat :=
  (List.range 10).map fun round => knownCount (cleanObserved round)

theorem clean_caps :
    cleanCaps = [1, 3, 7, 7, 7, 7, 7, 7, 7, 7] := by
  decide

def corrObserved (round : Nat) : Nat :=
  let x := if round == 5 || round == 6 then 0 else 4
  let y := if decide (round >= 1) then 2 else 0
  let z := if decide (round >= 2) then 1 else 0
  x ||| y ||| z

theorem correspondence_rounds :
    knownCount (corrObserved 5) = 3 ∧
      knownCount (corrObserved 6) = 3 ∧
      knownCount (corrObserved 7) = 7 ∧
      knownCount (corrObserved 4) = 7 ∧
      knownCount (corrObserved 0) = 1 := by
  decide

def methodAt (block offset : Nat) : Nat :=
  (block + offset) % 3

def distinct3 (block : Nat) : Bool :=
  let a := methodAt block 0
  let b := methodAt block 1
  let c := methodAt block 2
  a != b && a != c && b != c

theorem design_rows :
    8 * 5 * 3 * 3 = 360 ∧ 5 * 3 = 15 ∧ 10 = (List.range 10).length := by
  decide

theorem method_rotation :
    (List.range 8).all distinct3 = true ∧
      methodAt 0 0 = 0 ∧ methodAt 0 1 = 1 ∧ methodAt 0 2 = 2 ∧
      methodAt 1 0 = 1 ∧ methodAt 1 1 = 2 ∧ methodAt 1 2 = 0 := by
  decide

def bOf (a : Nat) : Int :=
  (100 : Int) - (a : Int)

def reserveFold (pred : Nat → Bool) : Nat × Nat × Nat :=
  (List.range 121).foldl (fun acc a =>
    let b := bOf a
    if pred a then
      if decide (b >= 0) then (acc.1 + 1, acc.2.1 + 1, acc.2.2)
      else (acc.1 + 1, acc.2.1, acc.2.2 + 1)
    else acc) (0, 0, 0)

theorem reserve_counts :
    reserveFold (fun _ => true) = (121, 101, 20) ∧
      reserveFold (fun a => bOf a == 20) = (1, 1, 0) ∧
      reserveFold (fun a => bOf a == (-20)) = (1, 0, 1) ∧
      reserveFold (fun a => bOf a == 20 && bOf a == (-20)) = (0, 0, 0) := by
  decide

theorem total_sum :
    ((List.range 121).all fun a => (a : Int) + bOf a == 100) = true ∧
      bOf 80 = (20 : Int) ∧ bOf 120 = (-20 : Int) := by
  decide

def opensScan (limit : Nat) : Bool :=
  decide (limit >= 121)

theorem budget_gate :
    opensScan 120 = false ∧ opensScan 121 = true ∧ opensScan 122 = true := by
  decide

def perms3 : List (List Nat) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

def idxOf (p : List Nat) (method : Nat) : Nat :=
  (List.range p.length).foldl (fun acc i =>
    if p.getD i 99 == method && acc == 99 then i else acc) 99

def positionsOf (method : Nat) : List Nat :=
  perms3.foldl (fun acc p => acc ++ [idxOf p method]) []

def insertNat (n : Nat) : List Nat → List Nat
  | [] => [n]
  | h :: t => if decide (n <= h) then n :: h :: t else h :: insertNat n t

def sortNats : List Nat → List Nat
  | [] => []
  | h :: t => insertNat h (sortNats t)

def posCount (method index : Nat) : Nat :=
  (perms3.filter fun p => p.getD index 99 == method).length

theorem econ_positions :
    perms3.length = 6 ∧
      (List.range 3).all (fun method =>
        (List.range 3).all fun index => posCount method index == 2) = true ∧
      sortNats (positionsOf 0) = [0, 0, 1, 1, 2, 2] ∧
      sortNats (positionsOf 1) = [0, 0, 1, 1, 2, 2] ∧
      sortNats (positionsOf 2) = [0, 0, 1, 1, 2, 2] := by
  decide

theorem econ_cells :
    4 * 6 * 3 = 72 ∧
      bOf 0 = (100 : Int) ∧ bOf 100 = (0 : Int) ∧
      bOf 101 = (-1 : Int) ∧ bOf 120 = (-20 : Int) ∧
      (-20 : Int) ≤ bOf 120 ∧ bOf 0 ≤ (100 : Int) := by
  decide

def growthStep (words : List (List Nat)) : List (List Nat) :=
  words.flatMap fun w =>
    let cap := w.foldl (fun acc x => max acc x) 0
    let bound := if w.isEmpty then 0 else cap + 1
    (List.range (bound + 1)).map fun label => w ++ [label]

def growthWords (size : Nat) : List (List Nat) :=
  let rec loop : Nat → List (List Nat) → List (List Nat)
    | 0, words => words
    | n + 1, words => loop n (growthStep words)
  if size == 0 then [[]] else loop (size - 1) [[0]]

def refines (left right : List Nat) : Bool :=
  (List.range left.length).all fun s =>
    (List.range s).all fun t =>
      left.getD s 99 != left.getD t 99 || right.getD s 99 == right.getD t 99

def findPair (a : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (x, y) :: xs => if x == a then some y else findPair a xs

def translateGo (seen : List (Nat × Nat)) : List (Nat × Nat) → Bool
  | [] => true
  | (a, b) :: rest =>
    match findPair a seen with
    | none => translateGo ((a, b) :: seen) rest
    | some y => y == b && translateGo seen rest

def translateOk (left right : List Nat) : Bool :=
  translateGo [] (left.zip right)

def factorOk (size : Nat) : Bool :=
  let words := growthWords size
  words.all fun left => words.all fun right => refines left right == translateOk left right

theorem partition_lengths :
    (growthWords 2).length = 2 ∧ (growthWords 3).length = 5 ∧
      (growthWords 4).length = 15 ∧ 2 + 5 + 15 = 22 := by
  decide

theorem factor_band :
    factorOk 2 = true ∧ factorOk 3 = true ∧ factorOk 4 = true ∧
      2 * 2 + 5 * 5 + 15 * 15 = 254 := by
  decide

def findIndex (h : Nat) : List Nat → Option Nat :=
  let rec go (i : Nat) : List Nat → Option Nat
    | [] => none
    | x :: xs => if x == h then some i else go (i + 1) xs
  go 0

def canonGo (seen : List Nat) : List Nat → List Nat
  | [] => []
  | h :: t =>
    match findIndex h seen with
    | some i => i :: canonGo seen t
    | none => seen.length :: canonGo (seen ++ [h]) t

def relabel (labels perm : List Nat) : List Nat :=
  canonGo [] (perm.map fun state => labels.getD state 0)

def perms2 : List (List Nat) := [[0, 1], [1, 0]]

def perms4 : List (List Nat) :=
  perms3.flatMap fun p =>
    (List.range 4).map fun i => p.take i ++ [3] ++ p.drop i

def relabelOk (size : Nat) (perms : List (List Nat)) : Bool :=
  let words := growthWords size
  words.all fun left =>
    words.all fun right =>
      let base := refines left right
      perms.all fun perm =>
        refines (relabel left perm) (relabel right perm) == base

theorem relabel_band :
    relabelOk 2 perms2 = true ∧ relabelOk 3 perms3 = true ∧
      relabelOk 4 perms4 = true ∧ perms2.length = 2 ∧ perms3.length = 6 ∧
      perms4.length = 24 := by
  decide

theorem join_example :
    refines [0, 0, 1] [0, 1, 1] = false ∧
      translateOk [0, 0, 1] [0, 1, 1] = false ∧
      ([0, 0, 1].getD 0 9 == [0, 0, 1].getD 1 9) = true ∧
      ([0, 1, 1].getD 1 9 == [0, 1, 1].getD 2 9) = true ∧
      ([0, 0, 1].getD 0 9 == [0, 0, 1].getD 2 9) = false := by
  decide

def budgets : List Nat := [0, 2, 4, 8, 16]

def rankHits (method : Nat) : Nat :=
  (List.range 3).foldl (fun acc rep =>
    acc + ((List.range 3).filter fun pos => (rep + pos) % 3 == method).length) 0

theorem rank_grid :
    budgets = [0, 2, 4, 8, 16] ∧ budgets.length = 5 ∧ 5 * 3 * 3 = 45 ∧
      rankHits 0 = 3 ∧ rankHits 1 = 3 ∧ rankHits 2 = 3 ∧
      3 + 3 + 3 = 9 ∧ 1024 = 1024 := by
  decide

end SyntheticTrials