import Std

namespace Reasoning.GradeTwo.StochasticRows

def squares (xs : List Nat) := (xs.map fun t => t*t).sum

-- OWE-4706
theorem square_bound (xs : List Nat) : squares xs ≤ xs.sum * xs.sum := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    simp [squares, Nat.add_mul, Nat.mul_add] at *
    omega

theorem member_le_sum (xs : List Nat) (x : Nat) (mem : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · have := ih tail
      simp only [List.sum_cons]
      omega

theorem isometric_row (xs : List Nat) (unit : squares xs = xs.sum * xs.sum) :
    ∀ x ∈ xs, x = 0 ∨ x = xs.sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have bound := square_bound as
    have eqn : a*a + squares as = a*a + a*as.sum + as.sum*a + as.sum*as.sum := by
      simpa [squares, Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.mul_comm as.sum a] using unit
    have vanish : a * as.sum = 0 := by omega
    obtain ha | ht := Nat.mul_eq_zero.mp vanish
    · subst a
      simp [squares] at unit
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact Or.inl rfl
      · simpa using ih unit x mem
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · simp [ht]
      · have small : x ≤ as.sum := member_le_sum as x mem
        exact Or.inl (by omega)

def occurrences (d : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = d then 1 else 0) + occurrences d xs

theorem binary_squares (xs : List Nat) (d : Nat) (hd : 0 < d)
    (binary : ∀ x ∈ xs, x = 0 ∨ x = d) : squares xs = occurrences d xs * (d*d) := by
  induction xs with
  | nil => simp [squares, occurrences]
  | cons a as ih =>
    have tail := ih (fun x hx => binary x (List.mem_cons_of_mem _ hx))
    rcases binary a List.mem_cons_self with rfl | rfl
    · rw [occurrences, if_neg (Nat.ne_of_lt hd), Nat.zero_add]
      change 0*0 + squares as = _
      rw [Nat.zero_mul, Nat.zero_add, tail]
    · rw [occurrences, if_pos rfl, Nat.add_mul, Nat.one_mul]
      change a*a + squares as = _
      rw [tail]

theorem permutation_support {n d : Nat} (hd : 0 < d) (t : Fin n → Fin n → Nat)
    (rowSum : ∀ i, (List.ofFn (t i)).sum = d)
    (rowNorm : ∀ i, squares (List.ofFn (t i)) = d*d)
    (columnNorm : ∀ j, squares (List.ofFn fun i => t i j) = d*d) :
    (∀ i j, t i j = 0 ∨ t i j = d) ∧
    (∀ i, occurrences d (List.ofFn (t i)) = 1) ∧
    (∀ j, occurrences d (List.ofFn fun i => t i j) = 1) := by
  have entries (i j : Fin n) : t i j = 0 ∨ t i j = d := by
    have h := isometric_row (List.ofFn (t i)) (by rw [rowSum, rowNorm]) (t i j)
      (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rwa [rowSum] at h
  have one (xs : List Nat) (b : ∀ x ∈ xs, x = 0 ∨ x = d) (e : squares xs = d*d) :
      occurrences d xs = 1 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hd hd)
    rw [← binary_squares xs d hd b, e, Nat.one_mul]
  refine ⟨entries, ?_, ?_⟩
  · intro i
    apply one _ _ (rowNorm i)
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact entries i j
  · intro j
    apply one _ _ (columnNorm j)
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact entries i j

-- Parameter t/m is the surviving fraction; a generator sends a fraction
-- u/r of the total jump rate upwards. The second jump receives the rest.
def embeds (d a b : Nat) : Prop := ∃ m t r u : Nat,
  0 < t ∧ t ≤ m ∧ 0 < r ∧ u ≤ r ∧
  (a+b)*m = d*(m-t) ∧ (a+b)*u = a*r

theorem embedding_iff (d a b : Nat) (hd : 0 < d) : embeds d a b ↔ a+b < d := by
  constructor
  · rintro ⟨m,t,r,u,ht,hm,_,_,total,_⟩
    have strict := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.lt_of_lt_of_le ht hm) ht) hd
    by_cases h : a+b < d
    · exact h
    · have limit := Nat.mul_le_mul_right m (Nat.le_of_not_gt h)
      omega
  · intro h
    by_cases zero : a+b = 0
    · have az : a = 0 := (Nat.add_eq_zero_iff.mp zero).1
      exact ⟨d,d,1,0,hd,Nat.le_refl _,by decide,by decide,by simp [zero],by simp [az]⟩
    · refine ⟨d,d-(a+b),a+b,a,Nat.sub_pos_of_lt h,Nat.sub_le _ _,Nat.pos_of_ne_zero zero,Nat.le_add_right _ _,?_,Nat.mul_comm _ _⟩
      have rem : d - (d-(a+b)) = a+b := by omega
      rw [rem, Nat.mul_comm]

-- OWE-4800
open Lean.Grind

-- On Hermitian coordinates the trace pairing is diagonal in D_j, S_jk and T_jk.
-- Its Gram entries are respectively 1, 2 and -2*ξ² in the admitted real place.
def recoveredCoordinate {K I : Type} [Field K] (g readout : I → K) (i : I) : K :=
  readout i / g i

theorem gram_recovery {K I : Type} [Field K] (g v : I → K) (nz : ∀ i, g i ≠ 0) (i : I) :
    recoveredCoordinate g v i * g i = v i := by
  rw [recoveredCoordinate, Field.div_eq_mul_inv, Semiring.mul_assoc,
    Field.inv_mul_cancel (nz i), Semiring.mul_one]

def combine {K I M : Type} (zero : M) (add : M → M → M) (scale : K → M → M)
    (basis : I → M) : List (K × I) → M
  | [] => zero
  | (c,i) :: xs => add (scale c (basis i)) (combine zero add scale basis xs)

theorem linear_basis_reconstruction {K I M : Type} [Field K]
    (zero : M) (add : M → M → M) (scale : K → M → M) (basis : I → M)
    (g : I → K) (nz : ∀ i, g i ≠ 0) (val : M → K)
    (v0 : val zero = 0) (va : ∀ x y, val (add x y) = val x + val y)
    (vs : ∀ c x, val (scale c x) = c * val x)
    (pair : (I → K) → M → K)
    (p0 : ∀ r, pair r zero = 0) (pa : ∀ r x y, pair r (add x y) = pair r x + pair r y)
    (ps : ∀ r c x, pair r (scale c x) = c * pair r x)
    (pb : ∀ r i, pair r (basis i) = r i * g i)
    (span : ∀ x, ∃ xs, combine zero add scale basis xs = x) :
    let rho := recoveredCoordinate g (fun i => val (basis i))
    (∀ x, pair rho x = val x) ∧
    (∀ r, (∀ i, pair r (basis i) = val (basis i)) → ∀ i, r i = rho i) := by
  dsimp only
  constructor
  · intro x
    obtain ⟨xs,rfl⟩ := span x
    induction xs with
    | nil => exact (p0 _).trans v0.symm
    | cons head xs ih =>
      obtain ⟨c,i⟩ := head
      simp only [combine, pa, ps, pb, gram_recovery g _ nz, ih, va, vs]
  · intro r eqn i
    have e := eqn i
    rw [pb] at e
    rw [recoveredCoordinate, ← e, Field.div_eq_mul_inv, Semiring.mul_assoc,
      Field.mul_inv_cancel (nz i), Semiring.mul_one]

theorem normalized_positive_recovery {K M Probe : Type} [Field K]
    (val pair : M → K) (identity : M) (probe : Probe → M) (nonnegative : K → Prop)
    (agree : ∀ x, pair x = val x) (norm : val identity = 1)
    (pos : ∀ v, nonnegative (val (probe v))) :
    pair identity = 1 ∧ ∀ v, nonnegative (pair (probe v)) := by
  exact ⟨(agree identity).trans norm, fun v => (agree (probe v)) ▸ pos v⟩

end Reasoning.GradeTwo.StochasticRows
