/-!
# Signed against absolute closed-path sums (milestone 5.6)

Core-only Lean 4.33 (imports only `Init`), standalone.

A transfer matrix `T` with integer entries (scale a rational `T` by a common denominator)
gives two sums over closed paths of length `m`: the signed one `Tr T^m`, where each path
`x₀ → x₁ → … → x₀` weighs `T x₀ x₁ ⋯ T x_{m−1} x₀`, and the absolute one `Tr |T|^m`, where
`|T|` takes the absolute value entry by entry.

Terms: `n` sites, matrices indexed by `Nat` and read on `0 … n − 1`. Nothing else.

Results.
* `entry_bound`: `|(T^m) i j| ≤ (|T|^m) i j` for every `m`, `i`, `j`.
* `trace_bound`: `|Tr T^m| ≤ Tr |T|^m`.
* `nonneg_equal`: with no negative entry the two sums agree, entry by entry.
* `Triangle` (by `decide`): the Euler transfer `T = I − (2/3) H` of two free fermions on the
  triangle (`H` with eigenvalues `−1, −1, 2` in the occupation basis), kept as
  `T₃ = 3 T = 3 I − 2 A`. `T₃ (1, 1, 1) = −(1, 1, 1)`, so `T` has eigenvalue `−1/3`; the
  other two are `5/3`. The 27 closed paths of length 3 split as 3 of weight `1`, 18 of weight
  `4/9` and 6 of weight `−8/27`; the signed sum is `83/9`, the absolute sum `115/9`. At
  length 2 every closed path is a square and the two sums agree (`17/3`).
-/

namespace TransferSums

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumTo k f + f k

def nsumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => nsumTo k f + f k

/-- Integer matrices, read on `0 … n − 1`. -/
abbrev Mat := Nat → Nat → Int
/-- Matrices of counts. -/
abbrev NMat := Nat → Nat → Nat

def mmul (n : Nat) (A B : Mat) : Mat := fun i j => sumTo n (fun k => A i k * B k j)
def nmul (n : Nat) (A B : NMat) : NMat := fun i j => nsumTo n (fun k => A i k * B k j)
def ident : Mat := fun i j => if i = j then 1 else 0
def nident : NMat := fun i j => if i = j then 1 else 0

def mpow (n : Nat) (A : Mat) : Nat → Mat
  | 0 => ident
  | m + 1 => mmul n (mpow n A m) A

def npow (n : Nat) (A : NMat) : Nat → NMat
  | 0 => nident
  | m + 1 => nmul n (npow n A m) A

/-- Entry-by-entry absolute value. -/
def absM (A : Mat) : NMat := fun i j => (A i j).natAbs

def tr (n : Nat) (A : Mat) : Int := sumTo n (fun i => A i i)
def ntr (n : Nat) (A : NMat) : Nat := nsumTo n (fun i => A i i)

theorem natAbs_sum_le (n : Nat) (f : Nat → Int) :
    (sumTo n f).natAbs ≤ nsumTo n (fun k => (f k).natAbs) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right ih _)

theorem nsum_mono (n : Nat) (f g : Nat → Nat) (h : ∀ k, k < n → f k ≤ g k) :
    nsumTo n f ≤ nsumTo n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

/-- `|(T^m) i j| ≤ (|T|^m) i j`. -/
theorem entry_bound (n : Nat) (T : Mat) (m : Nat) :
    ∀ i j, (mpow n T m i j).natAbs ≤ npow n (absM T) m i j := by
  induction m with
  | zero =>
    intro i j
    simp only [mpow, npow, ident, nident]
    split <;> exact Nat.le_refl _
  | succ m ih =>
    intro i j
    simp only [mpow, npow, mmul, nmul]
    refine Nat.le_trans (natAbs_sum_le _ _) (nsum_mono _ _ _ (fun k _ => ?_))
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (ih i k)

/-- `|Tr T^m| ≤ Tr |T|^m`. -/
theorem trace_bound (n : Nat) (T : Mat) (m : Nat) :
    (tr n (mpow n T m)).natAbs ≤ ntr n (npow n (absM T) m) :=
  Nat.le_trans (natAbs_sum_le _ _) (nsum_mono _ _ _ (fun i _ => entry_bound n T m i i))

theorem sumTo_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem cast_nsum (n : Nat) (f : Nat → Nat) :
    ((nsumTo n f : Nat) : Int) = sumTo n (fun k => ((f k : Nat) : Int)) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [nsumTo, sumTo]; rw [Int.natCast_add, ih]

/-- With no negative entry the signed and absolute sums agree, entry by entry. -/
theorem nonneg_equal (n : Nat) (T : Mat) (hT : ∀ i j, 0 ≤ T i j) (m : Nat) :
    ∀ i j, mpow n T m i j = ((npow n (absM T) m i j : Nat) : Int) := by
  induction m with
  | zero =>
    intro i j
    simp only [mpow, npow, ident, nident]
    split <;> rfl
  | succ m ih =>
    intro i j
    simp only [mpow, npow, mmul, nmul]
    rw [cast_nsum]
    apply sumTo_congr
    intro k _
    rw [Int.natCast_mul, ← ih i k, absM, Int.natAbs_of_nonneg (hT k j)]

theorem nonneg_trace (n : Nat) (T : Mat) (hT : ∀ i j, 0 ≤ T i j) (m : Nat) :
    tr n (mpow n T m) = ((ntr n (npow n (absM T) m) : Nat) : Int) := by
  simp only [tr, ntr]
  rw [cast_nsum]
  exact sumTo_congr _ _ _ (fun i _ => nonneg_equal n T hT m i i)

end TransferSums

namespace TransferSums.Triangle

open TransferSums

/-- `T₃ = 3 T = 3 I − 2 A` on the triangle, `A` the adjacency of the three occupation states. -/
def T3 : Mat := fun i j => if i = j then 3 else -2

/-- `T₃ (1, 1, 1) = −(1, 1, 1)`: `T` has eigenvalue `−1/3`. -/
theorem eigen_minus : ∀ i, i < 3 → sumTo 3 (fun k => T3 i k * 1) = -1 := by decide

/-- `T₃ (1, −1, 0) = 5 (1, −1, 0)` and `T₃ (1, 0, −1) = 5 (1, 0, −1)`: eigenvalue `5/3` twice. -/
theorem eigen_five :
    (∀ i, i < 3 → sumTo 3 (fun k => T3 i k * [1, -1, 0].getD k 0) = 5 * [1, -1, 0].getD i 0) ∧
    (∀ i, i < 3 → sumTo 3 (fun k => T3 i k * [1, 0, -1].getD k 0) = 5 * [1, 0, -1].getD i 0) := by
  decide

/-- Signed `27 Tr T³ = 249`, absolute `27 Tr |T|³ = 345`: `83/9` against `115/9`. -/
theorem length_three : tr 3 (mpow 3 T3 3) = 249 ∧ ntr 3 (npow 3 (absM T3) 3) = 345 := by decide

/-- `249 = (−1)³ + 5³ + 5³`, the sum over the eigenvalues of `T₃`. -/
theorem length_three_spectral : tr 3 (mpow 3 T3 3) = (-1) ^ 3 + 5 ^ 3 + 5 ^ 3 := by decide

/-- At length 2 the two sums agree: `9 Tr T² = 9 Tr |T|² = 51`. -/
theorem length_two : tr 3 (mpow 3 T3 2) = 51 ∧ ntr 3 (npow 3 (absM T3) 2) = 51 := by decide

/-- The 27 closed paths of length 3, with weight `T₃ x y · T₃ y z · T₃ z x`. -/
def paths : List (Nat × Nat × Nat) :=
  (List.range 3).flatMap fun x => (List.range 3).flatMap fun y => (List.range 3).map fun z => (x, y, z)

def weight (q : Nat × Nat × Nat) : Int := T3 q.1 q.2.1 * T3 q.2.1 q.2.2 * T3 q.2.2 q.1

def count (w : Int) : Nat := (paths.filter fun q => weight q == w).length

/-- 3 paths of weight `27/27 = 1`, 18 of `12/27 = 4/9`, 6 of `−8/27`, and no others. -/
theorem census : paths.length = 27 ∧ count 27 = 3 ∧ count 12 = 18 ∧ count (-8) = 6 := by decide

/-- The census sums to the signed trace; the six negative paths are what separates it from
the absolute trace: `345 − 249 = 2 · 6 · 8`. -/
theorem census_sum :
    (paths.map weight).foldl (· + ·) 0 = tr 3 (mpow 3 T3 3) ∧
      (paths.map fun q => ((weight q).natAbs : Int)).foldl (· + ·) 0
        = ((ntr 3 (npow 3 (absM T3) 3) : Nat) : Int) ∧
      ((ntr 3 (npow 3 (absM T3) 3) : Nat) : Int) - tr 3 (mpow 3 T3 3) = 2 * 6 * 8 := by decide

/-- Strict: the absolute sum is larger. -/
theorem strict : (tr 3 (mpow 3 T3 3)).natAbs < ntr 3 (npow 3 (absM T3) 3) := by decide

end TransferSums.Triangle
