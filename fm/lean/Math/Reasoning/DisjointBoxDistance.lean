namespace Reasoning.DisjointBoxDistance

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

abbrev Assignment := Fin 256
abbrev Context := Fin 8
abbrev Cell := Fin 4
abbrev Joint := List (Assignment × Nat)

def contexts : List Context := List.finRange 8

/-- In each group of four contexts the local settings are (0,2),(0,3),(1,2),(1,3).
Cells 0 and 1 are the two allowed outcomes. Cells 2 and 3 violate the parity. -/
def cell (s : Assignment) (c : Context) : Cell :=
  let base := 4*(c.val/4)
  let a := s.val.testBit (base+(c.val%4)/2)
  let b := s.val.testBit (base+2+c.val%2)
  let bad := (a ^^ b) != (c.val%4 == 3)
  if bad then (if a then 3 else 2) else (if a then 1 else 0)

def total : Joint → Nat
  | [] => 0
  | (_,w)::xs => w + total xs

def mass (c : Context) (k : Cell) : Joint → Nat
  | [] => 0
  | (s,w)::xs => (if cell s c = k then w else 0) + mass c k xs

theorem marginal_unit (c : Context) (xs : Joint) :
    mass c 0 xs + mass c 1 xs + mass c 2 xs + mass c 3 xs = total xs := by
  induction xs with
  | nil => rfl
  | cons sw xs ih =>
    obtain ⟨s,w⟩ := sw
    have h : ∀ k : Cell, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h (cell s c) with e | e | e | e <;> simp [mass, total, e] <;> omega

def losses (s : Assignment) (cs : List Context) : Nat :=
  (cs.filter (fun c => decide (2 ≤ (cell s c).val))).length

theorem every_assignment_loses_twice : ∀ s, 2 ≤ losses s contexts := by decide

def badMass (cs : List Context) (xs : Joint) :=
  (cs.map (fun c => mass c 2 xs + mass c 3 xs)).sum

theorem add_losses (cs : List Context) (xs : Joint) (s : Assignment) (w : Nat) :
    badMass cs ((s,w)::xs) = losses s cs*w + badMass cs xs := by
  induction cs with
  | nil => simp [badMass, losses]
  | cons c cs ih =>
    have h : ∀ k : Cell, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h (cell s c) with e | e | e | e <;>
      simp [badMass, losses, mass, e, List.filter_cons, show 2 ≤ (3 : Cell).val by decide, show 2 ≤ (2 : Cell).val by decide, Nat.add_mul] at ih ⊢ <;> omega

theorem all_losses (xs : Joint) : 2*total xs ≤ badMass contexts xs := by
  induction xs with
  | nil => decide
  | cons sw xs ih =>
    obtain ⟨s,w⟩ := sw
    rw [add_losses]
    have h := Nat.mul_le_mul_right w (every_assignment_loses_twice s)
    simp only [total, Nat.mul_add]; omega

/-- Every subdistribution dominated by the PR table has zero forbidden mass
in each context. These necessary constraints already force packing mass zero. -/
theorem packing_zero (xs : Joint) (dominated : ∀ c, mass c 2 xs = 0 ∧ mass c 3 xs = 0) :
    total xs = 0 := by
  have zero (cs : List Context) : badMass cs xs = 0 := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simpa [badMass, (dominated c).1, (dominated c).2] using ih
  have h := all_losses xs
  rw [zero] at h; omega

/-- A subdistribution is compared with the eight PR marginals in units
1/(2T). The two allowed cells each carry T units, both forbidden cells zero. -/
def Fits (T : Nat) (xs : Joint) := ∀ c : Context,
    2*mass c 0 xs ≤ T ∧ 2*mass c 1 xs ≤ T ∧ mass c 2 xs = 0 ∧ mass c 3 xs = 0

theorem maximum_packing (T : Nat) :
    Fits T [] ∧ total [] = 0 ∧ ∀ xs, Fits T xs → total xs = 0 :=
  ⟨fun _ => ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩, rfl,
   fun xs h => packing_zero xs (fun c => (h c).2.2)⟩

def deviation (a b : Nat) := (a-b)+(b-a)

/-- All entries have denominator 2T where T is the total joint weight. -/
def rowL1 (xs : Joint) (c : Context) :=
  deviation (total xs) (2*mass c 0 xs) + deviation (total xs) (2*mass c 1 xs) +
  2*mass c 2 xs + 2*mass c 3 xs

def distance (xs : Joint) := (contexts.map (rowL1 xs)).sum

theorem row_bound (xs : Joint) (c : Context) :
    4*(mass c 2 xs + mass c 3 xs) ≤ rowL1 xs c := by
  have h := marginal_unit c xs
  unfold rowL1 deviation
  omega

theorem distance_bound (xs : Joint) : 4*(2*total xs) ≤ distance xs := by
  have sumBound (cs : List Context) : 4*badMass cs xs ≤ (cs.map (rowL1 xs)).sum := by
    induction cs with
    | nil => simp [badMass]
    | cons c cs ih =>
      have h := row_bound xs c
      simp only [badMass, List.map_cons, List.sum_cons] at ih ⊢
      omega
  have h := sumBound contexts
  have b := all_losses xs
  unfold distance
  omega

/-- Uniform on the deterministic assignments which lose just once in each box. -/
def extremizer : Joint :=
  ((List.finRange 256).filter (fun s => losses s contexts == 2)).map (fun s => (s,1))

theorem attained_and_refutes_half_distance :
    total extremizer = 64 ∧ distance extremizer = 4*(2*total extremizer) ∧
    total ([] : Joint) = 0 ∧ (1 : Nat)*2 ≠ 4 := by decide +kernel

end Reasoning.DisjointBoxDistance
