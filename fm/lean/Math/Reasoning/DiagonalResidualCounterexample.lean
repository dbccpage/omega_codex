import WitnessedDifference.ConstructiveOrderedField

namespace Reasoning.DiagonalResidualCounterexample
open Lean.Grind Std WitnessedDifference.ConstructiveOrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false

def dotN (x y : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => dotN x y n + x n*y n

/-- For real sequences these bounded monotone partial sums characterize ℓ². -/
def summableSquares (x : Nat → R) := ∃ B : R, ∀ n, dotN x x n ≤ B
def diag (w x : Nat → R) (n : Nat) := w n*x n
def basis (k n : Nat) : R := if n=k then 1 else 0

theorem square_nonneg (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact mul_nonneg h h
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_le h) (le_of_not_le h)

theorem diagonal_symmetric (w x y : Nat → R) (n : Nat) :
    dotN (diag w x) y n = dotN x (diag w y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dotN,ih,diag,Semiring.mul_assoc,CommRing.mul_comm,CommSemiring.mul_left_comm]

theorem diagonal_nonnegative (w x : Nat → R) (hw : ∀ n, 0 ≤ w n) (n : Nat) :
    0 ≤ dotN x (diag w x) n := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    have h := mul_nonneg (hw n) (square_nonneg (x n))
    rw [CommSemiring.mul_left_comm] at h
    simpa only [dotN,diag,AddCommMonoid.zero_add] using OrderedAdd.add_le_add ih h

theorem partial_contraction (w x : Nat → R) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (n : Nat) :
    dotN (diag w x) (diag w x) n ≤ dotN x x n := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    obtain ⟨lo,hi⟩ := hw n
    have once := mul_le_right hi lo
    rw [Semiring.one_mul] at once
    have twice := mul_le_right (Std.le_trans once hi) (square_nonneg (x n))
    rw [Semiring.one_mul] at twice
    have eqn : (w n*x n)*(w n*x n) = (w n*w n)*(x n*x n) := by ac_rfl
    simpa only [dotN,diag,eqn] using OrderedAdd.add_le_add ih twice

theorem bounded_on_square_summable (w x : Nat → R) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1)
    (hx : summableSquares x) : summableSquares (diag w x) := by
  obtain ⟨B,hB⟩ := hx
  exact ⟨B,fun n => Std.le_trans (partial_contraction w x hw n) (hB n)⟩

theorem zero_kernel (w x : Nat → R) (hw : ∀ n, 0 < w n)
    (h : ∀ n, diag w x n = 0) (n : Nat) : x n = 0 := by
  have hi := congrArg (fun v => (w n)⁻¹*v) (h n)
  simpa only [diag,← Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt (hw n)),
    Semiring.one_mul,Semiring.mul_zero] using hi

theorem basis_energy (w : Nat → R) (k n : Nat) :
    dotN (diag w (basis k)) (diag w (basis k)) n = if k<n then w k*w k else 0 := by
  induction n with
  | zero => simp [dotN]
  | succ n ih =>
    rw [dotN,ih]; unfold diag basis
    by_cases h : n=k
    · subst n; simp [Semiring.mul_one,AddCommMonoid.zero_add]
    · by_cases hlt : k<n
      · simp [h,hlt,Nat.lt_succ_of_lt hlt,Semiring.mul_zero,Semiring.zero_mul,AddCommMonoid.add_zero]
      · have hnext : ¬ k<n+1 := by omega
        simp [h,hlt,hnext,Semiring.mul_zero,Semiring.zero_mul,AddCommMonoid.add_zero]

theorem unit_basis_energy (k n : Nat) :
    dotN (basis k : Nat → R) (basis k) n = if k<n then 1 else 0 := by
  have h := basis_energy (fun _ => (1:R)) k n
  have one : diag (fun _ => (1:R)) (basis k) = basis k := by
    funext i
    exact Semiring.one_mul _
  simpa only [one,Semiring.one_mul] using h

/-- A positive candidate lower norm bound already fails on a single unit basis
vector. The null-weight premise holds for w(k)=1/(k+1) on real ℓ². -/
theorem no_lower_bound (w : Nat → R) (hw : ∀ k, 0 < w k)
    (null : ∀ c : R, 0 < c → ∃ k, w k < c) (c : R) (hc : 0 < c) :
    ∃ k, summableSquares (basis k : Nat → R) ∧
      dotN (basis k : Nat → R) (basis k) (k+1) = 1 ∧
      dotN (diag w (basis k)) (diag w (basis k)) (k+1) < c*c := by
  obtain ⟨k,hk⟩ := null c hc
  have pos := OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr hk) (hw k)
  rw [sub_mul] at pos
  have first := OrderedAdd.sub_pos_iff.mp pos
  have last := mul_le_left (Preorder.le_of_lt hk) (Preorder.le_of_lt hc)
  refine ⟨k,⟨1, fun n => ?_⟩,?_,?_⟩
  · rw [unit_basis_energy]; split
    · exact Std.le_refl _
    · exact Preorder.le_of_lt OrderedRing.zero_lt_one
  · rw [unit_basis_energy,if_pos (Nat.lt_succ_self _)]
  · rw [basis_energy,if_pos (Nat.lt_succ_self _)]
    exact Preorder.lt_of_lt_of_le first last


def height : Nat → R
  | 0 => 1
  | n+1 => height n+1

theorem height_ge_one (k : Nat) : (1:R) ≤ height k := by
  induction k with
  | zero => exact Std.le_refl _
  | succ k ih =>
    have h := OrderedAdd.add_le_add ih (Preorder.le_of_lt (OrderedRing.zero_lt_one (R:=R)))
    simpa only [height,AddCommMonoid.add_zero] using h

theorem positive_scale_lt (a b s : R) (h : a < b) (hs : 0 < s) : a*s < b*s := by
  have h' := OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr h) hs
  rw [sub_mul] at h'
  exact OrderedAdd.sub_pos_iff.mp h'

/-- In an Archimedean ordered field, these are the actual reciprocal weights.
The supplied unboundedness of positive integers is the Archimedean property. -/
theorem reciprocal_weights (arch : ∀ r : R, ∃ k, r < height k) :
    (∀ k, 0 < (height k : R)⁻¹ ∧ (height k : R)⁻¹ ≤ 1) ∧
    ∀ c : R, 0 < c → ∃ k, (height k : R)⁻¹ < c := by
  have hp (k : Nat) : (0:R) < height k :=
    Preorder.lt_of_lt_of_le OrderedRing.zero_lt_one (height_ge_one k)
  constructor
  · intro k
    have h := mul_le_right (height_ge_one k) (Preorder.le_of_lt (inv_pos (hp k)))
    rw [Semiring.one_mul, Field.mul_inv_cancel (Preorder.ne_of_gt (hp k))] at h
    exact ⟨inv_pos (hp k),h⟩
  · intro c hc
    obtain ⟨k,hk⟩ := arch c⁻¹
    have h := positive_scale_lt _ _ _ hk hc
    rw [Field.inv_mul_cancel (Preorder.ne_of_gt hc)] at h
    have h' := positive_scale_lt _ _ _ h (inv_pos (hp k))
    have eqn : height k*c*(height k)⁻¹ = c*(height k*(height k)⁻¹) := by ac_rfl
    rw [Semiring.one_mul,eqn,Field.mul_inv_cancel (Preorder.ne_of_gt (hp k)),Semiring.mul_one] at h'
    exact ⟨k,h'⟩

end Reasoning.DiagonalResidualCounterexample
