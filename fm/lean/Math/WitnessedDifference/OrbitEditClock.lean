import WitnessedDifference.OrbitCalibration

namespace WitnessedDifference.OrbitEditClock

/-- Columns count individual, named occurrences in each orbit. A transition
inserts or removes exactly one occurrence, in any chosen orbit. -/
abbrev Profile := List Nat
inductive Edit : Profile → Profile → Prop
  | add (n : Nat) (xs : Profile) : Edit (n::xs) ((n+1)::xs)
  | remove (n : Nat) (xs : Profile) : Edit ((n+1)::xs) (n::xs)
  | tail (n : Nat) {xs ys} : Edit xs ys → Edit (n::xs) (n::ys)

inductive Path : Profile → Nat → Profile → Prop
  | nil (x : Profile) : Path x 0 x
  | cons {x y z k} : Edit x y → Path y k z → Path x (k+1) z

theorem single_edit_bound {x y} (h : Edit x y) : y.sum≤x.sum+1 := by
  induction h <;> simp_all [List.sum_cons] <;> omega

theorem elapsed_bound {x y k} (h : Path x k y) : y.sum≤x.sum+k := by
  induction h with
  | nil => omega
  | cons step _ ih => have := single_edit_bound step; omega

private theorem prepend (n : Nat) {x y k} (r : Path x k y) : Path (n::x) k (n::y) := by
  induction r with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (.tail n step) ih

private theorem appendPath {x y z k l} (r : Path x k y) (s : Path y l z) : Path x (k+l) z := by
  induction r with
  | nil => simpa using s
  | @cons x y z k move _ ih => rw [show k+1+l=k+l+1 by omega]; exact .cons move (ih s)

private theorem increment (n a : Nat) (rest : Profile) : Path (a::rest) n ((a+n)::rest) := by
  induction n generalizing a with
  | zero => exact .nil _
  | succ n ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (Path.cons (.add a rest) (ih (a+1)))

theorem shortest (xs : Profile) :
    Path (List.replicate xs.length 0) xs.sum xs ∧
      ∀ k, Path (List.replicate xs.length 0) k xs → xs.sum≤k := by
  constructor
  · induction xs with
    | nil => exact .nil _
    | cons n xs ih =>
      rw [List.length_cons,List.replicate_succ,List.sum_cons]
      exact appendPath (by simpa using increment n 0 (List.replicate xs.length 0)) (prepend n ih)
  · intro k r; simpa using elapsed_bound r

/-- The two foundation cycles determine unit price in both orbits when the
reference is the fastest edit clock. Both prices are derived by actual paths. -/
theorem two_cycle_calibration (a b : Int)
    (first : a+b=([1,1] : Profile).sum) (second : 2*a+b=([2,1] : Profile).sum) :
    a=1 ∧ b=1 ∧
    Path [0,0] 2 [1,1] ∧ Path [0,0] 3 [2,1] := by
  change a+b=2 at first; change 2*a+b=3 at second
  exact ⟨by omega,by omega,(shortest [1,1]).1,(shortest [2,1]).1⟩

end WitnessedDifference.OrbitEditClock
