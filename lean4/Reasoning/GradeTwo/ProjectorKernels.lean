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

-- OWE-4831
-- For a diagonal Z word, split the trace over the two values of its first bit.
def diagonalTrace : List Bool → Int
  | [] => 1
  | false :: zs => 2 * diagonalTrace zs
  | true :: zs => diagonalTrace zs - diagonalTrace zs

theorem nontrivial_diagonal_trace (zs : List Bool) (h : true ∈ zs) : diagonalTrace zs = 0 := by
  induction zs with
  | nil => cases h
  | cons z zs ih =>
    cases z
    · have mem : true ∈ zs := by simpa using h
      simp [diagonalTrace, ih mem]
    · simp [diagonalTrace]

theorem identity_diagonal_trace (n : Nat) : diagonalTrace (List.replicate n false) = (2:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [List.replicate_succ, diagonalTrace, ih, Int.pow_succ, Int.mul_comm]

-- A nonzero X mask flips a computational basis bit, so its diagonal is zero.
-- Otherwise the tensor diagonal is the Z-character multiplied by the tracked phase.
def wordTrace (x z : List Bool) (phase : Int) : Int :=
  if true ∈ x then 0 else phase * diagonalTrace z

theorem independent_word_trace (x z : List Bool) (phase : Int)
    (label : true ∈ x ∨ true ∈ z) : wordTrace x z phase = 0 := by
  unfold wordTrace
  by_cases hx : true ∈ x
  · rw [if_pos hx]
  · rw [if_neg hx, nontrivial_diagonal_trace z (label.resolve_left hx), Int.mul_zero]

-- 0 is the identity mask; i+1 indexes each of the remaining 2^k-1 subsets.
-- Signs of the tested sector and phases of generator products enter as coefficients.
def scaledSectorTrace (n k : Nat) (x z : Nat → List Bool) (coeff : Nat → Int) : Int :=
  diagonalTrace (List.replicate n false) +
    ((List.range (2^k-1)).map fun i => wordTrace (x (i+1)) (z (i+1)) (coeff (i+1))).sum

theorem generator_sector_dimension (n k : Nat) (le : k ≤ n)
    (x z : Nat → List Bool) (coeff : Nat → Int)
    (indep : ∀ i, i < 2^k-1 → true ∈ x (i+1) ∨ true ∈ z (i+1)) :
    scaledSectorTrace n k x z coeff = (2:Int)^k * 2^(n-k) := by
  have sum_zero (is : List Nat) (within : ∀ i ∈ is, i < 2^k-1) :
      (is.map fun i => wordTrace (x (i+1)) (z (i+1)) (coeff (i+1))).sum = 0 := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.map_cons, List.sum_cons, independent_word_trace _ _ _ (indep i (within i List.mem_cons_self)),
        ih (fun j h => within j (List.mem_cons_of_mem i h)), Int.zero_add]
  rw [scaledSectorTrace, sum_zero _ (fun _ h => List.mem_range.mp h), identity_diagonal_trace,
    Int.add_zero, ← Int.pow_add]
  congr 1
  omega

theorem minimizing_sector_multiplicity (n k : Nat) (minimizers : List Nat) :
    (minimizers.map fun _ => 2^(n-k)).sum = minimizers.length * 2^(n-k) := by
  induction minimizers with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _

-- Complementary unnormalised projections I+G and I-G. Dividing by 2
-- reconstructs each vector in the complex Hilbert carrier.
open Lean.Grind

theorem involution_splits {V : Type} [AddCommGroup V] (g : V → V)
    (add : ∀ x y, g (x+y) = g x + g y) (neg : ∀ x, g (-x) = -g x)
    (inv : ∀ x, g (g x) = x) (v : V) :
    g (v+g v) = v+g v ∧ g (v + -(g v)) = -(v + -(g v)) ∧
    (v+g v) + (v + -(g v)) = v+v := by
  refine ⟨?_,?_,?_⟩
  · rw [add, inv, AddCommMonoid.add_comm]
  · rw [add, neg, inv, AddCommGroup.neg_add, AddCommGroup.neg_neg, AddCommMonoid.add_comm]
  · rw [AddCommMonoid.add_assoc, ← AddCommMonoid.add_assoc (g v) v, AddCommMonoid.add_comm (g v) v,
      AddCommMonoid.add_assoc v (g v), AddCommGroup.add_neg_cancel, AddCommMonoid.add_zero]

def sign {V : Type} [Neg V] (b : Bool) (x : V) : V := if b then -x else x

theorem commuting_split_preserves_eigenvalue {V : Type} [AddCommGroup V] (g h : V → V)
    (ha : ∀ x y, h (x+y) = h x + h y) (hn : ∀ x, h (-x) = -h x)
    (gn : ∀ x, g (-x) = -g x) (comm : ∀ x, h (g x) = g (h x))
    (b c : Bool) (v : V) (hv : h v = sign b v) :
    h (v + sign c (g v)) = sign b (v + sign c (g v)) := by
  cases b <;> cases c <;>
    simp only [sign, Bool.false_eq_true, if_false, if_true] at hv ⊢ <;>
    rw [ha] <;> simp only [hn, comm, hv, gn, AddCommGroup.neg_add, AddCommGroup.neg_neg]

theorem disjoint_signs {V : Type} [Neg V] [Zero V] (torsionFree : ∀ v : V, v = -v → v = 0)
    (g : V → V) (v : V) (plus : g v = v) (minus : g v = -v) : v = 0 :=
  torsionFree v (plus.symm.trans minus)

def applyWord {V : Type} (word : List ((V → V) × Bool)) (v : V) :=
  word.foldr (fun op w => op.1 w) v

def wordSign {V : Type} (word : List ((V → V) × Bool)) :=
  word.foldr (fun op b => xor op.2 b) false

theorem word_on_eigenvector {V : Type} [AddCommGroup V] (v : V) (word : List ((V → V) × Bool))
    (eigen : ∀ op ∈ word, op.1 v = sign op.2 v)
    (linearNeg : ∀ op ∈ word, ∀ w, op.1 (-w) = -(op.1 w)) :
    applyWord word v = sign (wordSign word) v := by
  induction word with
  | nil => rfl
  | cons op ops ih =>
    have tail := ih (fun o m => eigen o (List.mem_cons_of_mem _ m))
      (fun o m => linearNeg o (List.mem_cons_of_mem _ m))
    have h := eigen op List.mem_cons_self
    have neg := linearNeg op List.mem_cons_self
    change op.1 (applyWord ops v) = sign (xor op.2 (wordSign ops)) v
    rw [tail]
    cases b : wordSign ops <;> cases c : op.2 <;>
      simp [sign, c, neg, h, AddCommGroup.neg_neg]

-- Clearing the fixed denominator of a rational weight, a violated target
-- contributes its whole weight and a satisfied target contributes zero.
theorem penalty_on_sector (target eigen : Bool) (weight : Int) :
    weight * (1 - sign target (1:Int) * sign eigen 1) =
      2 * (if target = eigen then 0 else weight) := by
  cases target <;> cases eigen <;> simp [sign, Int.mul_comm]

end Reasoning.GradeTwo.ProjectorKernels
