import Std

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace Reasoning.GradeOne.Remaining.FiniteCertificates

-- OWE-4823: under phase differentiation the overlap z=a+ib changes by iz.
open Lean.Grind in
theorem phase_derivative {K : Type} [CommRing K] (a b : K) : a * (-b) + b * a = 0 := by
  rw [Ring.mul_neg, CommSemiring.mul_comm b a, Ring.neg_add_cancel]

theorem tangent_dimensions (rank kernel cokernel : Nat)
    (domain : rank+kernel=12) (codomain : rank+cokernel=18) (phase : 0<kernel) :
    rank ≤ 11 ∧ 7 ≤ cokernel := by constructor <;> omega

-- OWE-4829: on a cycle of length c the shift by k returns to the start iff c divides k.
def cyclePeriod : List Nat → Nat
  | [] => 1
  | n :: ns => n.lcm (cyclePeriod ns)

theorem simultaneous_return (cycles : List Nat) (k : Nat) :
    cyclePeriod cycles ∣ k ↔ ∀ c ∈ cycles, c ∣ k := by
  induction cycles with
  | nil => simp [cyclePeriod]
  | cons c cs ih => simp [cyclePeriod, Nat.lcm_dvd_iff, ih]

theorem cycle_return (c k : Nat) : k % c = 0 ↔ c ∣ k := Nat.dvd_iff_mod_eq_zero.symm

-- OWE-4832: a Boolean implementation of table validation on bounded total maps.
theorem certifies_galois (n : Nat) (f g : Fin n → Fin n) :
    ((List.finRange n).all fun x => (List.finRange n).all fun y =>
      decide ((x ≤ y → f x ≤ f y ∧ g x ≤ g y) ∧ (f x ≤ y ↔ x ≤ g y))) = true ↔
    ∀ x y, (x ≤ y → f x ≤ f y ∧ g x ≤ g y) ∧ (f x ≤ y ↔ x ≤ g y) := by simp only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq]

-- OWE-4835: enumerate least-significant-first digits directly, independently of unranking.
def sections : List Nat → List (List Nat)
  | [] => [[]]
  | n::ns => (sections ns).flatMap fun xs => (List.range n).map (· :: xs)

def rank : List Nat → List Nat → Nat
  | n::ns, d::ds => d + n*rank ns ds
  | _, _ => 0

def unrank : List Nat → Nat → List Nat
  | [], _ => []
  | n::ns, k => k%n :: unrank ns (k/n)

def productCheck (ns : List Nat) : Bool :=
  let words := sections ns
  words.length == ns.prod &&
    (List.range ns.prod).all fun k => words[k]? == some (unrank ns k) && rank ns (unrank ns k) == k

theorem bounded_products : ((List.range 5).all fun k =>
    (sections (List.replicate k 4)).all productCheck) = true := by decide

-- OWE-6128
theorem profitable_deviation {M : Type} (u : M → Int) (x y : M) (h : u x < u y) :
    ¬ (∀ z, u z ≤ u x) := fun stable => (Int.not_le.mpr h) (stable y)

theorem prisoners_dilemma : (5:Int) > 3 := by decide

-- OWE-6152: face incidence in the two-triangle square. Edge 4 is the diagonal.
def incident (faces : List (List Nat)) (e : Nat) := faces.countP (·.contains e)
theorem split_square : let f := [[0,1,4],[2,3,4]]
    ((List.range 5).filter fun e => incident f e == 1) = [0,1,2,3] ∧ incident f 4 = 2 := by decide

-- OWE-6357: shared indices are eliminated; a surviving index belongs to just one operand.
def retained (i j : Bool) := (i || j) && !(i && j)
theorem contraction_membership : ∀ i j : Bool, retained i j = (i ^^ j) := by decide

inductive OrderTree where
  | tensor
  | merge (left right : OrderTree)

def OrderTree.tensors : OrderTree → Nat
  | .tensor => 1
  | .merge a b => a.tensors + b.tensors

def OrderTree.steps : OrderTree → Nat
  | .tensor => 0
  | .merge a b => a.steps + b.steps + 1

theorem binary_steps (tree : OrderTree) : tree.steps + 1 = tree.tensors := by
  induction tree with
  | tensor => rfl
  | merge a b ha hb => simp only [OrderTree.steps, OrderTree.tensors]; omega

-- OWE-6358: compute costs from edge labels, including the disjoint first contraction.
def dim (i : Nat) := if i == 0 || i == 3 then 2 else 64
def mergeCost (a b : List Nat) := (((a ++ b).eraseDups).map dim).prod
def output (a b : List Nat) := ((a++b).eraseDups).filter fun i => a.contains i ^^ b.contains i
def chainCost (a b c : List Nat) := mergeCost a b + mergeCost (output a b) c

theorem three_chain : let a := [0,1]; let b := [1,2]; let c := [2,3]
    chainCost a b c = 8448 ∧ chainCost b c a = 8448 ∧ chainCost a c b = 32768 := by decide

-- OWE-6360
theorem four_charge_pairs (a b c d : Int) (h : a+b+c+d=0) (k : a^3+b^3+c^3+d^3=0) :
    (a = -b ∧ c = -d) ∨ (a = -c ∧ b = -d) ∨ (a = -d ∧ b = -c) := by
  have hd : d = -(a+b+c) := by omega
  subst d
  have coeff : (-3 : Int) = -(1+1+1) := by decide
  have e : -3*(a+b)*(b+c)*(c+a) = 0 := by
    simp only [coeff, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add,
      Int.neg_mul, Int.mul_neg, Int.mul_assoc] at k ⊢
    simp only [Int.mul_comm, Int.mul_left_comm] at k ⊢
    omega
  rcases Int.mul_eq_zero.mp e with e|e
  · rcases Int.mul_eq_zero.mp e with e|e
    · rcases Int.mul_eq_zero.mp e with e|e
      · omega
      · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega,by omega⟩)

theorem three_charge_zero (a b c : Int) (s : a+b+c=0) (k : a^3+b^3+c^3=0) :
    a=0 ∨ b=0 ∨ c=0 := by
  rcases four_charge_pairs a b c 0 (by omega) (by simpa using k) with h|h|h
  · exact Or.inr (Or.inr (by omega))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

-- OWE-6361
def charges : List Int := [1,5,-7,-8,9]
theorem five_charges : charges.sum = 0 ∧ (charges.map (·^3)).sum = 0 ∧
    (charges.map Int.natAbs).foldl Nat.gcd 0 = 1 ∧
    (charges.all fun x => !(charges.contains (-x))) = true := by decide

-- OWE-6362
def validCharges (q : List Int) (bound : Nat) : Bool :=
  !q.isEmpty && q.all (fun x => x != 0 && x.natAbs ≤ bound) &&
  (q.map Int.natAbs).foldl Nat.gcd 0 == 1 && q.sum == 0 && (q.map (·^3)).sum == 0 &&
  q.mergeSort != (q.map (-·)).mergeSort

def lesser : List Int → List Int → List Int
  | [], _ | _, [] => []
  | a::xs,b::ys => if a<b then a::xs else if b<a then b::ys else a :: lesser xs ys

private theorem lesser_comm (xs ys : List Int) : lesser xs ys = lesser ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      by_cases l : a<b
      · have h : ¬b<a := by omega
        simp [lesser,l,h]
      · by_cases r : b<a
        · simp [lesser,l,r]
        · have ab : a=b := by omega
          subst b
          simp [lesser,ih]

def canonical (q : List Int) := lesser q.mergeSort (q.map (-·)).mergeSort
theorem global_sign (q : List Int) : canonical (q.map (-·)) = canonical q := by
  simp [canonical, List.map_map, Function.comp_def]
  exact lesser_comm _ _

private theorem sorted_eq_of_perm (xs ys : List Int) (p : xs.Perm ys) : xs.mergeSort = ys.mergeSort := by
  let le := fun a b : Int => decide (a ≤ b)
  have sorted (l : List Int) : (l.mergeSort le).Pairwise (· ≤ ·) := by
    have hs := List.pairwise_mergeSort (le := le)
      (fun a b c h k => by simp [le] at *; omega)
      (fun a b => by simp [le]; omega) l
    simpa [le] using hs
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h k => Int.le_antisymm h k)
    (sorted xs) (sorted ys) (((List.mergeSort_perm xs le).trans p).trans (List.mergeSort_perm ys le).symm)

theorem permuted_charges {xs ys : List Int} (p : xs.Perm ys) : canonical xs = canonical ys := by
  rw [canonical, canonical, sorted_eq_of_perm _ _ p, sorted_eq_of_perm _ _ (p.map (-·))]

theorem valid_witness : validCharges charges 9 = true ∧ validCharges charges 8 = false := by
  constructor <;> cbv

-- OWE-6364
theorem square_mod_eleven : ∃ x : Fin 11, x*x = 3 := ⟨5, by decide⟩

end Reasoning.GradeOne.Remaining.FiniteCertificates
