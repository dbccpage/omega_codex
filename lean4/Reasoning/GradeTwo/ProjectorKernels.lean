import Std

namespace Reasoning.GradeTwo.ProjectorKernels

-- In |abc⟩ order the supports (01), (12), (02) swap the following eight basis indices.
def swapped : Array (Array Nat) := #[
  #[0,1,4,5,2,3,6,7], #[0,2,1,3,4,6,5,7], #[0,4,2,6,1,5,3,7]]

def twiceTriplet (t r c : Nat) : Int :=
  (if r = c then 1 else 0) + (if swapped[t]![r]! = c then 1 else 0)

def supports : Array (Array Nat) := #[#[0,1], #[0,2], #[1,2], #[0,1,2]]

-- Row-major mL for S the vertical stack of the unscaled projectors.
def leftNumerators : Array (Array Int) := #[
  #[3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, -1, 0, -1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, -3, 3, 0, 3, 0, 0, 0, 0, 3, 3, 0, -3, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 5, 0, -1, -1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, -1, -1, 0, 5, 0, 0, 0, 0, 0, 0, 3, 0, 3, -3, 0, 0, 0, 0, -3, 0, 3, 3, 0, 0, 0, 0, -1, 0, -1, 5, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3],
  #[3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, -1, 0, -1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 5, 0, -1, 0, 0, 0, 0, 0, 0, 3, 0, 3, -3, 0, 0, 0, 0, 3, 0, -3, 3, 0, 0, -3, 3, 0, 3, 0, 0, 0, 0, 3, -3, 0, 3, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, -1, 0, 5, -1, 0, 0, 0, 0, -1, 0, -1, 5, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3],
  #[3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, -3, 0, 0, 0, 0, 3, -3, 0, 3, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 5, 0, -1, 0, 0, 0, 0, 0, 0, 5, 0, -1, -1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, -1, -1, 0, 5, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, -1, 0, 5, -1, 0, 0, 0, 0, -3, 0, 3, 3, 0, 0, 0, 0, 3, 0, -3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3],
  #[3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, -1, 0, -1, 0, 0, 0, 0, 2, 2, 0, -1, 0, 0, 0, 0, 2, -1, 0, 2, 0, 0, 0, 0, -1, 2, 0, 2, 0, 0, 0, 0, 2, 2, 0, -1, 0, 0, 0, 0, -1, 5, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, 2, -1, 0, 0, 0, 0, 5, 0, -1, -1, 0, 0, 0, 0, 2, 0, -1, 2, 0, 0, -1, 2, 0, 2, 0, 0, 0, 0, -1, -1, 0, 5, 0, 0, 0, 0, 2, -1, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, -1, 0, 0, 0, 0, -1, 0, 2, 2, 0, 0, 0, 0, -1, 0, 5, -1, 0, 0, 0, 0, -1, 0, -1, 5, 0, 0, 0, 0, -1, 0, 2, 2, 0, 0, 0, 0, 2, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3]]

def multiplier (k : Fin 4) : Int := if k.val < 3 then 6 else 9

def productEntry (k : Fin 4) (i j : Fin 8) : Int :=
  let selected := supports[k.val]!
  let width := 8 * selected.size
  ((List.range width).map fun r => leftNumerators[k.val]![i.val*width+r]! *
    twiceTriplet selected[r/8]! (r%8) j.val).sum

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

-- OWE-6349
theorem triplet_projectors : ∀ t : Fin 3,
    ((List.range 8).map (fun i => twiceTriplet t.val i i)).sum = 12 ∧
    ∀ i j : Fin 8, ((List.range 8).map (fun r =>
      twiceTriplet t.val i.val r * twiceTriplet t.val r j.val)).sum = 2 * twiceTriplet t.val i.val j.val := by decide +kernel

theorem integer_left_inverses : ∀ k : Fin 4, ∀ i j : Fin 8,
    productEntry k i j = (if i = j then 2 * multiplier k else 0) := by decide +kernel

theorem pair_entry_bound : ∀ k : Fin 3, (leftNumerators[k.val]!).toList.all (fun a => a.natAbs ≤ 5) = true := by decide +kernel

-- OWE-6350
def forbidden (i : Fin 8) : Bool :=
  let a := i.val / 4
  let b := (i.val / 2) % 2
  let c := i.val % 2
  (a == 1 && b == 1) || (b == 1 && c == 1) || (a == 1 && c == 1) || (a == 0 && b == 0)

theorem surviving_products : ∀ i : Fin 8, forbidden i = false ↔ i.val = 4 ∨ i.val = 2 := by decide +kernel

theorem all_pairs_injective_certificate : ∀ k : Fin 3, ∀ i j : Fin 8,
    productEntry ⟨k.val, by omega⟩ i j = (if i = j then 12 else 0) := by decide +kernel

end Reasoning.GradeTwo.ProjectorKernels
