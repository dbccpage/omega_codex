import CheapPhases.SymplecticPresentation

/-!
# M3: weights read from the Bool table (Gottesman–Knill in ledger words)

Attack-plan milestone M3. The states reached from the all-false basis state by the booked gates
(`V`, `P` on each register and the controlled sign `CZ`) are the stabilizer states. This module
checks, for one and two registers, that every such state has computational-basis weights that
are 0 or `1 / 2^k`, and that `k` is read from the Bool table: it is the number of independent
`x` parts among the state's stabilizing Pauli strings.

States are Gaussian-integer vectors at scale 4 (squared norm 16 for two registers, 4 for one);
a gate at scale 2 is applied and the result halved (`clifford` entries lie in `Z[i]/2`, so the
halving is exact; `*_exact` checks it). Two vectors are one state when they are proportional
over `Q(i)` (all 2x2 minors vanish), the same test as M1.

* `one_states_card`: one register, 6 states. `two_states_card`: two registers, 60 states.
* `*_closed`: each list is closed under every generator, up to proportionality.
* `*_distinct`: no two listed states are proportional.
* `*_weights`: each state's squared amplitudes are 0 or `N / s`, with `N` the squared norm and
  `s` the support size, and `s ∈ {1, 2}` (one register) or `s ∈ {1, 2, 4}` (two registers).
* `two_stabilizer_four`: each two-register state is fixed, up to sign, by exactly 4 of the 16
  Pauli strings (`±P v = v`), and `two_support_from_table`: its support size equals the number of
  distinct `x` parts among those 4.

The all-register statement (every amplitude of every `H, S, CX` circuit is an affine-quadratic
sum) is on main as DER-9802 `BookedPhase.Clifford.clifford_amplitude`; this module adds the
weight statement for one and two registers by enumeration. Three registers (1080 states) and
four (36720) are checked in Rust (`test_cheap_phases`, `m3_stabilizer_weights`).

Admissions: as M2; states up to `Q(i)` proportionality. Not claimed: a proof for every number
of registers, any cost bound, any statement past the cheap gates.
-/

open WitnessedDifference.ClassicalCorner (GaussInt)
open WitnessedDifference.DropOneImports
open CheapPhases.M1 CheapPhases.M2

namespace CheapPhases.M3

def gz0 : GaussInt := ⟨0, 0⟩
abbrev Vec := List GaussInt
def ve (v : Vec) (i : Nat) : GaussInt := v.getD i gz0
def matVec (A : List (List GaussInt)) (n : Nat) (v : Vec) : Vec :=
  (List.range n).map fun i => (List.range n).foldl (fun s k => s + entry A i k * ve v k) gz0
def halfV (v : Vec) : Vec := v.map halveG
def evenV (v : Vec) : Bool := v.all evenG
def propV (u v : Vec) : Bool :=
  (List.range u.length).all fun k => (List.range u.length).all fun l =>
    ve u k * ve v l == ve u l * ve v k

/-- Breadth-first closure of rays. -/
def rstep (n : Nat) (gens : List (List (List GaussInt))) (seen : List Vec) : List Vec :=
  seen.foldl (fun acc v => gens.foldl (fun acc g =>
    let w := halfV (matVec g n v)
    if acc.any (propV w) then acc else acc ++ [w]) acc) seen
def rclosure (n : Nat) (gens : List (List (List GaussInt))) : Nat → List Vec → List Vec
  | 0, s => s
  | k + 1, s => let s' := rstep n gens s; if s'.length == s.length then s else rclosure n gens k s'

/-- Dense 2x2 as rows. -/
def rows2 (A : M2 GaussInt) : List (List GaussInt) := [[A.a, A.b], [A.c, A.d]]
def gens1 : List (List (List GaussInt)) := [rows2 halfStep1, rows2 (M2.smul two pGate)]
def gens2 : List (List (List GaussInt)) := [gV1, gP1, gV2, gP2, gCZ]

def one_states : List Vec := rclosure 2 gens1 20 [[⟨2, 0⟩, gz0]]
/-- The two-register orbit, written out (the breadth-first closure from `[1, 0, 0, 0]` at
scale 4, in the order it finds them). The kernel checks a certificate instead of rerunning the
search: the list starts at the seed, each entry is reached from the seed by its word in
`twoWords`, and the list is closed under the five gates (`two_exact_closed`). Closed and
seeded means it holds the whole orbit; reached means it holds nothing else. -/
def two_states : List Vec :=
  [[⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨2, 2⟩, ⟨0, 0⟩, ⟨2, -2⟩, ⟨0, 0⟩],
   [⟨2, 2⟩, ⟨2, -2⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩],
   [⟨2, 2⟩, ⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩],
   [⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, -2⟩],
   [⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨2, -2⟩, ⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 2⟩, ⟨2, -2⟩],
   [⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩],
   [⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨2, -2⟩],
   [⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩],
   [⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩],
   [⟨2, -2⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨2, -2⟩, ⟨0, 0⟩, ⟨-2, 2⟩, ⟨0, 0⟩],
   [⟨2, 0⟩, ⟨0, -2⟩, ⟨0, 2⟩, ⟨2, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 2⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 2⟩, ⟨-2, 2⟩],
   [⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨2, 2⟩],
   [⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩],
   [⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨-2, 0⟩],
   [⟨2, 0⟩, ⟨0, 2⟩, ⟨0, -2⟩, ⟨2, 0⟩],
   [⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨-2, 2⟩],
   [⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨-2, 0⟩],
   [⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩],
   [⟨2, -2⟩, ⟨-2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨2, 0⟩, ⟨0, -2⟩, ⟨-2, 0⟩, ⟨0, 2⟩],
   [⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩],
   [⟨2, 0⟩, ⟨0, -2⟩, ⟨0, 2⟩, ⟨-2, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 2⟩, ⟨-2, -2⟩],
   [⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨-2, 0⟩],
   [⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩],
   [⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨-2, -2⟩],
   [⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, -2⟩],
   [⟨0, 0⟩, ⟨2, 2⟩, ⟨-2, 2⟩, ⟨0, 0⟩],
   [⟨2, 0⟩, ⟨-2, 0⟩, ⟨0, -2⟩, ⟨0, 2⟩],
   [⟨2, 0⟩, ⟨0, 2⟩, ⟨0, -2⟩, ⟨-2, 0⟩],
   [⟨0, 0⟩, ⟨-2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩],
   [⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 0⟩],
   [⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩],
   [⟨2, 0⟩, ⟨0, -2⟩, ⟨-2, 0⟩, ⟨0, -2⟩],
   [⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, -2⟩],
   [⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, -2⟩],
   [⟨0, 0⟩, ⟨2, -2⟩, ⟨-2, 2⟩, ⟨0, 0⟩],
   [⟨2, 0⟩, ⟨-2, 0⟩, ⟨0, 2⟩, ⟨0, -2⟩],
   [⟨2, 0⟩, ⟨0, 2⟩, ⟨-2, 0⟩, ⟨0, -2⟩],
   [⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩],
   [⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, -2⟩],
   [⟨2, 0⟩, ⟨0, 2⟩, ⟨-2, 0⟩, ⟨0, 2⟩],
   [⟨2, 0⟩, ⟨-2, 0⟩, ⟨0, -2⟩, ⟨0, -2⟩],
   [⟨2, 0⟩, ⟨-2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩],
   [⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 2⟩],
   [⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩],
   [⟨0, 2⟩, ⟨0, -2⟩, ⟨0, -2⟩, ⟨0, -2⟩],
   [⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, -2⟩],
   [⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩],
   [⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩],
   [⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 2⟩]]

/-- For each entry of `two_states`, the gate indices (into `gens2`) that reach it from the seed. -/
def twoWords : List (List Nat) :=
  [[],
   [0],
   [2],
   [0, 0],
   [0, 1],
   [0, 2],
   [2, 2],
   [2, 3],
   [0, 0, 0],
   [0, 0, 2],
   [0, 1, 2],
   [0, 2, 2],
   [0, 2, 3],
   [0, 2, 4],
   [2, 2, 2],
   [0, 0, 0, 1],
   [0, 0, 0, 2],
   [0, 0, 2, 2],
   [0, 0, 2, 3],
   [0, 0, 2, 4],
   [0, 1, 2, 2],
   [0, 1, 2, 3],
   [0, 1, 2, 4],
   [0, 2, 2, 2],
   [0, 2, 2, 4],
   [0, 2, 3, 4],
   [0, 2, 4, 0],
   [2, 2, 2, 3],
   [0, 0, 0, 1, 2],
   [0, 0, 0, 2, 3],
   [0, 0, 0, 2, 4],
   [0, 0, 2, 3, 4],
   [0, 0, 2, 4, 0],
   [0, 1, 2, 2, 2],
   [0, 1, 2, 2, 4],
   [0, 1, 2, 3, 4],
   [0, 1, 2, 4, 2],
   [0, 2, 2, 2, 3],
   [0, 2, 2, 2, 4],
   [0, 2, 3, 4, 0],
   [0, 2, 4, 0, 0],
   [0, 0, 0, 1, 2, 3],
   [0, 0, 0, 1, 2, 4],
   [0, 0, 0, 2, 3, 4],
   [0, 0, 0, 2, 4, 0],
   [0, 0, 0, 2, 4, 2],
   [0, 0, 2, 3, 4, 0],
   [0, 0, 2, 4, 0, 1],
   [0, 1, 2, 2, 2, 3],
   [0, 1, 2, 2, 2, 4],
   [0, 1, 2, 4, 2, 2],
   [0, 2, 2, 2, 3, 4],
   [0, 2, 3, 4, 0, 0],
   [0, 2, 4, 0, 0, 0],
   [0, 0, 0, 1, 2, 3, 4],
   [0, 0, 0, 1, 2, 4, 0],
   [0, 0, 0, 2, 3, 4, 0],
   [0, 0, 2, 3, 4, 0, 1],
   [0, 1, 2, 2, 2, 3, 4],
   [0, 1, 2, 4, 2, 2, 2]]

def runWord (n : Nat) (gens : List (List (List GaussInt))) (v : Vec) (w : List Nat) : Vec :=
  w.foldl (fun v gi => halfV (matVec (gens.getD gi []) n v)) v

theorem two_reached :
    twoWords.length = two_states.length ∧
    (twoWords.zip two_states).all
      (fun p => runWord 4 gens2 [⟨4, 0⟩, gz0, gz0, gz0] p.1 == p.2) = true := by
  decide +kernel

theorem one_states_card : one_states.length = 6 := by decide +kernel
theorem two_states_card : two_states.length = 60 := by decide +kernel

theorem one_exact_closed :
    one_states.all (fun v => gens1.all (fun g => evenV (matVec g 2 v) &&
      one_states.any (propV (halfV (matVec g 2 v))))) = true := by decide +kernel
theorem two_exact_closed :
    two_states.all (fun v => gens2.all (fun g => evenV (matVec g 4 v) &&
      two_states.any (propV (halfV (matVec g 4 v))))) = true := by decide +kernel

theorem one_distinct : pairsDistinct propV one_states = true := by decide +kernel
theorem two_distinct : pairsDistinct propV two_states = true := by decide +kernel

def supp (v : Vec) : Nat := (v.filter (fun z => !(z.re == 0 && z.im == 0))).length
/-- Every nonzero squared amplitude times the support size is the squared norm. -/
def uniform (N : Int) (v : Vec) : Bool :=
  v.all fun z => z.norm == 0 || z.norm * (supp v : Int) == N

theorem one_weights :
    one_states.all (fun v => uniform 4 v && [1, 2].contains (supp v)) = true := by decide +kernel
theorem two_weights :
    two_states.all (fun v => uniform 16 v && [1, 2, 4].contains (supp v)) = true := by decide +kernel

def negV (v : Vec) : Vec := v.map fun z => ⟨-z.re, -z.im⟩
/-- Pauli strings `u < 16` with `P_u v = ± v`. -/
def stab (v : Vec) : List Nat :=
  (List.range 16).filter fun u => let w := matVec (pauli4 u) 4 v; w == v || w == negV v

theorem two_stabilizer_four : two_states.all (fun v => (stab v).length == 4) = true := by
  decide +kernel

def xParts (l : List Nat) : List Nat := (l.map (· % 4)).foldl (fun acc a => if acc.contains a then acc else acc ++ [a]) []

theorem two_support_from_table :
    two_states.all (fun v => supp v == (xParts (stab v)).length) = true := by decide +kernel

end CheapPhases.M3
