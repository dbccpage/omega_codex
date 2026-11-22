import Std

namespace GradeTwo.RecoveredContracts

/- Terminalization after independent producer and oracle replay, in source order. -/
inductive Outcome where
  | repair (ids : List Nat)
  | proposal (receipts : List Nat)
  | noActive | incomplete | exhausted
  deriving DecidableEq

def terminal (valid agree active : Bool) (repairs children : List Nat)
    (sameComplete cecComplete : Bool) : Outcome :=
  if !valid || !agree then .incomplete
  else if !active then .noActive
  else if !repairs.isEmpty then .repair repairs
  else if !children.isEmpty && sameComplete then .proposal children
  else if sameComplete && cecComplete then .exhausted
  else .incomplete

theorem proposal_iff (v g a s c : Bool) (rs cs : List Nat) (accepted : List Nat) :
    terminal v g a rs cs s c = .proposal accepted ↔
      v = true ∧ g = true ∧ a = true ∧ rs = [] ∧ cs ≠ [] ∧ s = true ∧ cs = accepted := by
  cases v <;> cases g <;> cases a <;> cases s <;> cases c <;> cases rs <;> cases cs <;>
    simp [terminal]

theorem controller_priority :
    terminal true true true [3] [4] false false = .repair [3] ∧
    terminal true true false [] [] true true = .noActive ∧
    terminal true true true [] [] true true = .exhausted ∧
    terminal true false true [] [4] true true = .incomplete ∧
    terminal true true true [] [4] false true = .incomplete := by decide

/- The typed call is produced after the unique tool and exact argument names, sorts
and arities have been checked. The digest term is canonical JSON SHA-256. -/
structure Fraction where
  numerator : Int
  denominatorPred : Nat
  deriving DecidableEq

def sumFraction (x y : Fraction) : Fraction :=
  let a := x.denominatorPred + 1
  let b := y.denominatorPred + 1
  let n := x.numerator * b + y.numerator * a
  let d := a * b
  let g := n.natAbs.gcd d
  ⟨n / (g : Int), d / g - 1⟩

inductive Call where
  | gcd (a b : Nat) | sort (items : List Nat) | sum (terms : List Fraction)
  | count (text needle : List Char)

inductive Result where
  | natural (n : Nat) | sorted (ns : List Nat) | rational (q : Fraction)
  deriving DecidableEq

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNats (xs : List Nat) := xs.foldr insertNat []

def countOccurrences (needle : List Char) : Nat → List Char → Nat
  | 0, _ | _, [] => 0
  | k+1, c::cs => if needle.isPrefixOf (c::cs) then
      1 + countOccurrences needle k ((c::cs).drop needle.length)
    else countOccurrences needle k cs

def runCall : Call → Option Result
  | .gcd 0 0 => none
  | .gcd a b => some (.natural (Nat.gcd a b))
  | .sort items => some (.sorted (sortNats items))
  | .sum terms => some (.rational (terms.foldl sumFraction ⟨0,0⟩))
  | .count text needle =>
    if needle.isEmpty then none else some (.natural (countOccurrences needle text.length text))

def callAccepts (digest : Result → ByteArray) (parsed : Option Call) (claimed : Option ByteArray) : Prop :=
  ∃ got, parsed.bind runCall = some got ∧ claimed = some (digest got)

theorem call_replay_iff (digest : Result → ByteArray) (parsed : Option Call) (claim : Option ByteArray) :
    callAccepts digest parsed claim ↔ ∃ call got, parsed = some call ∧
      runCall call = some got ∧ claim = some (digest got) := by
  cases parsed <;> simp [callAccepts]

theorem guesses_refused (d : Result → ByteArray) (wrong : ByteArray)
    (h : wrong ≠ d (.natural 6)) : ¬ callAccepts d (some (.gcd 12 18)) (some wrong) := by
  simpa [callAccepts, runCall, Nat.gcd] using h

theorem pinned_tool_controls :
    runCall (.sum [⟨1,1⟩,⟨1,2⟩]) = some (.rational ⟨5,5⟩) ∧
    runCall (.sort [3,1]) = some (.sorted [1,3]) ∧
    runCall (.count ['a','a','a'] ['a','a']) = some (.natural 1) ∧
    runCall (.gcd 0 0) = none ∧ runCall (.count [] []) = none := by decide

def draw (state : Nat) := (1664525 * state + 1013904223) % 4294967296

def entries (bound : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, s => (draw s % (bound + 1)) :: entries bound n (draw s)

def generate (seed len bound : Nat) :=
  let first := draw (seed % 4294967296)
  entries bound (first % (len+1)) first

def neighbors : List Nat → List (List Nat)
  | [] => []
  | x :: xs => [xs] ++ (if x = 0 then [] else [(x-1) :: xs]) ++ (neighbors xs).map (x :: ·)

def failed (contains : Bool) (k : Nat) (xs : List Nat) :=
  if contains then xs.contains k else decide (k ≤ xs.sum)

def shrinkReplay (seed : Option Nat) (len bound : Nat) (contains : Bool) (k : Nat)
    (trace : List (List Nat)) : Bool := Id.run do
  let some s := seed | return false
  let x :: _ := trace | return false
  let some z := trace.getLast? | return false
  return len ≤ 32 && bound ≤ 1000 && x == generate s len bound && failed contains k x &&
    (trace.zip trace.tail).all (fun (a,b) => (neighbors a).contains b && failed contains k b) &&
    !(neighbors z).any (failed contains k)

theorem seedless_refused (len bound k : Nat) (contains : Bool) (t : List (List Nat)) :
    shrinkReplay none len bound contains k t = false := rfl

theorem seeded_minimum :
    shrinkReplay (some 36) 4 9 false 20 [[4,9,8],[4,8,8]] = true ∧
    shrinkReplay (some 36) 4 9 false 20 [[4,9,8]] = false ∧
    shrinkReplay (some 36) 4 9 false 20 [[4,9,8],[4,7,8]] = false := by decide

/- A decoded committed conflict edge is ordered by the receipt position. A directed
cycle would give a strict inequality from its start back to itself. -/
inductive Reach (edge : Nat → Nat → Prop) : Nat → Nat → Prop
  | step {a b} : edge a b → Reach edge a b
  | cons {a b c} : edge a b → Reach edge b c → Reach edge a c

theorem receipt_order_excludes_cycles (edge : Nat → Nat → Prop) (pos : Nat → Nat)
    (respects : ∀ a b, edge a b → pos a < pos b) (a : Nat) : ¬ Reach edge a a := by
  have inc {x y : Nat} (h : Reach edge x y) : pos x < pos y := by
    induction h with
    | step he => exact respects _ _ he
    | cons he _ ih => exact Nat.lt_trans (respects _ _ he) ih
  exact fun h => Nat.lt_irrefl _ (inc h)

def replayReceipts {State Digest : Type} [BEq Digest] (hash : State → Digest)
    (writes : Nat → State → State) (initial : State) : List (Nat × Digest × Digest) → Bool
  | [] => true
  | (t,before,after) :: more =>
    let next := writes t initial
    before == hash initial && after == hash next && replayReceipts hash writes next more

theorem wrong_parent_refuses {S D : Type} [BEq D] (hash : S → D) (writes : Nat → S → S)
    (s : S) (t : Nat) (p q : D) (tail : List (Nat × D × D)) (mismatch : (p == hash s) = false) :
    replayReceipts hash writes s ((t,p,q)::tail) = false := by simp [replayReceipts, mismatch]

inductive Action where
  | read (key : Nat) | write (key token : Nat) | commit | abort
  deriving DecidableEq

abbrev Op := Nat × Action

def touches : Action → Option Nat
  | .read k | .write k _ => some k
  | _ => none

def strictSchedule (ended : List Nat) (writers : Nat → Option Nat) : List Op → Bool
  | [] => true
  | (t,action)::rest => Id.run do
    if ended.contains t then return false
    if let some k := touches action then
      if let some owner := writers k then
        if owner != t && !ended.contains owner then return false
    match action with
    | .commit | .abort => return strictSchedule (t::ended) writers rest
    | .write k _ => return strictSchedule ended (fun j => if j = k then some t else writers j) rest
    | .read _ => return strictSchedule ended writers rest

def isWrite : Action → Bool
  | .write .. => true
  | _ => false

def respectsSchedule (order : List Nat) : List Op → Bool
  | [] => true
  | (t,a)::rest =>
    (rest.all fun (u,b) =>
      !(order.contains t && order.contains u && t != u && (touches a).isSome &&
        touches a == touches b && (isWrite a || isWrite b)) || order.idxOf t < order.idxOf u) &&
    respectsSchedule order rest

abbrev Store := Nat → Option Nat
def applyWrites (schedule : List Op) (t : Nat) (s : Store) : Store :=
  schedule.foldl (fun state op => match op with
    | (u,.write k v) => fun j => if u = t ∧ j = k then some v else state j
    | _ => state) s

def serialAccepts {D : Type} [BEq D] (hash : Store → D) (s : Store) (ops : List Op)
    (receipts : List (Nat × D × D)) : Bool :=
  let order := receipts.map Prod.fst
  let committed := ops.filterMap fun (t,a) => if a = .commit then some t else none
  strictSchedule [] (fun _ => none) ops && sortNats order == sortNats committed &&
    respectsSchedule order ops && replayReceipts hash (applyWrites ops) s receipts

theorem open_writer_blocks (t u k value : Nat) (different : u ≠ t) :
    strictSchedule [] (fun _ => none) [(t,.write k value),(u,.read k)] = false := by
  simp [strictSchedule, touches, Ne.symm different]

theorem receipt_replay_example :
    serialAccepts (fun s => s 0) (fun _ => none) [(0,.write 0 9),(0,.commit)] [(0,none,some 9)] = true ∧
    serialAccepts (fun s => s 0) (fun _ => none) [(0,.write 0 9),(0,.commit)] [(0,none,some 8)] = false := by
  decide +kernel

def pinnedKey : Nat × Nat := (75109708789963778472059308396135863269,65537)

structure Key where
  modulus : Nat
  exponent : Nat
  grants : List String
  certificate : Option Nat

def verifies (key : Key) (sig msgHash : Nat) : Prop :=
  1 < key.modulus ∧ 0 < key.exponent ∧ 0 < sig ∧ sig < key.modulus ∧
    sig ^ key.exponent % key.modulus = msgHash % key.modulus

def chainValid (certHash : Key → Nat) (targetHash : Nat) (aim : String)
    (mark : Option Nat) : Key → List Key → Prop
  | issuer, [] => ("release:" ++ aim) ∈ issuer.grants ∧ ∃ sig, mark = some sig ∧ verifies issuer sig targetHash
  | issuer, child :: tail => "certify" ∈ issuer.grants ∧
    (∃ sig, child.certificate = some sig ∧ verifies issuer sig (certHash child)) ∧
    chainValid certHash targetHash aim mark child tail

def signed (certHash : Key → Nat) (bodyHash declared : Nat) (targetHash : Nat → String → Nat) (aim : String)
    (mark : Option Nat) (root : Key) (rest : List Key) : Prop :=
  bodyHash = declared ∧ (root.modulus,root.exponent) = pinnedKey ∧
    root.grants = ["certify"] ∧ chainValid certHash (targetHash declared aim) aim mark root rest

theorem checksum_alone_refused (certHash : Key → Nat) (h d : Nat) (msg : Nat → String → Nat) (aim : String)
    (root : Key) (rest : List Key) : ¬ signed certHash h d msg aim none root rest := by
  intro accepted
  have invalid (issuer : Key) (xs : List Key) : ¬ chainValid certHash (msg d aim) aim none issuer xs := by
    induction xs generalizing issuer with
    | nil => simp [chainValid]
    | cons y ys ih => exact fun h => ih y h.2.2
  exact invalid root rest accepted.2.2.2

theorem supplied_root_refused (certHash : Key → Nat) (h d : Nat) (msg : Nat → String → Nat) (aim : String)
    (mark : Option Nat) (root : Key) (rest : List Key) (wrong : (root.modulus,root.exponent) ≠ pinnedKey) :
    ¬ signed certHash h d msg aim mark root rest := fun h => wrong h.2.1

/- One column, variable, row, atom, slot and answer. All table/column/value
relations are singleton. The column type relation is empty. -/
theorem query_type_counterexample :
    ∃ typed : Unit → Unit → Prop,
      (∀ c t u, typed c t → typed c u → t = u) ∧
      (∀ c d t, typed c t → typed d t) ∧ ¬ (∀ c, ∃ t, typed c t) := by
  exact ⟨fun _ _ => False, by simp, by simp, by simp⟩

end GradeTwo.RecoveredContracts
