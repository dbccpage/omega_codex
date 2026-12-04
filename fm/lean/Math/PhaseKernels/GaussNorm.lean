import PhaseKernels.QuadraticMassKeeping
/-!
# Gauss-sum norm at every odd prime

Core-only Lean 4.33; imports only `PhaseKernels.QuadraticMassKeeping` (DER-11500).

Terms (what must hold for the result to count), as in `QuadraticMassKeeping`:
* `S` is a commutative ring with one (the `Scalars` fields) and `NoZeroDivisors S`;
* `z` has exact order `p`;
* `p` is an odd prime, given as Euclid's property over `Int` and `¬ p ∣ 2`;
* the cost is `c(d) = α d² + β d + γ` with `¬ p ∣ α`.

Result.
* `gauss_norm`: with `G = Σ_{x<p} z^(c x)` and `G⁻ = Σ_{x<p} z^(−c x)`, `G · G⁻ = p` ones.
  Proof: expand the product into `Σ_y Σ_x z^(c x − c y)`, shift the inner sum by `y`,
  exchange the sums and apply `row_orth` (every nonzero shift) and `row_diag` (shift 0).
* Read with `conj z = z⁻¹`, so that `G⁻ = conj G`, this is `|G(α, β)|² = p`, the prime-field
  part of OWE-3123. That reading (the conjugate pairing) is a further term, not proved here.
  The prime-power fields and the sign law `g_p² = (−1)^((p−1)/2) p` stay owed.
-/

namespace MassKeeping

variable {R : Type} (S : Scalars R) {p : Nat} {z : R}


theorem sum_zero (n : Nat) : sumTo S (fun _ => S.zero) n = S.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih, S.add_zero]

theorem sum_add (f g : Nat → R) (n : Nat) :
    sumTo S (fun x => S.add (f x) (g x)) n = S.add (sumTo S f n) (sumTo S g n) := by
  induction n with
  | zero => simp only [sumTo]; exact (S.add_zero S.zero).symm
  | succ n ih =>
    simp only [sumTo]
    rw [ih, S.add_assoc, S.add_assoc]
    congr 1
    rw [← S.add_assoc, S.add_comm (sumTo S g n) (f n), S.add_assoc]

/-- Two finite sums commute. -/
theorem sum_comm (F : Nat → Nat → R) (m n : Nat) :
    sumTo S (fun y => sumTo S (fun x => F x y) n) m
      = sumTo S (fun x => sumTo S (fun y => F x y) m) n := by
  induction m with
  | zero => simp only [sumTo]; exact (sum_zero S n).symm
  | succ m ih => simp only [sumTo]; rw [ih, ← sum_add]

/-- A sum whose only nonzero term is the first. -/
theorem sum_first (F : Nat → R) (A : R) (n : Nat) (hn : 0 < n) (h0 : F 0 = A)
    (hF : ∀ x, 0 < x → x < n → F x = S.zero) : sumTo S F n = A := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp only [sumTo]; rw [zero_add, h0]
    · simp only [sumTo]
      rw [ih h (fun x hx hxn => hF x hx (Nat.lt_succ_of_lt hxn)), hF n h (Nat.lt_succ_self n),
        S.add_zero]

theorem cost_sub (α β γ u v : Int) :
    cost α β γ u - cost α β γ v = (u - v) * (α * (u + v) + β) := by
  unfold cost
  simp only [Int.mul_sub, Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Gauss-sum norm. For `c(d) = α d² + β d + γ` with `¬ p ∣ α`,
`G = Σ_{x<p} z^(c x)` and `G⁻ = Σ_{x<p} z^(−c x)` satisfy `G · G⁻ = p` ones.
Read with `conj z = z⁻¹` (so `G⁻ = conj G`), this is `|G|² = p`; that reading is a term. -/
theorem gauss_norm (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (α β γ : Int) (hα : ¬ (p : Int) ∣ α) :
    S.mul (sumTo S (fun x : Nat => zp S p z (cost α β γ (x : Int))) p)
          (sumTo S (fun y : Nat => zp S p z (-(cost α β γ (y : Int)))) p)
      = sumTo S (fun _ => S.one) p := by
  have hp := hord.pos
  have hper := hord.period
  -- expand the product into a double sum of z^(c x - c y)
  have e1 : S.mul (sumTo S (fun x : Nat => zp S p z (cost α β γ (x : Int))) p)
          (sumTo S (fun y : Nat => zp S p z (-(cost α β γ (y : Int)))) p)
      = sumTo S (fun y : Nat => sumTo S (fun x : Nat =>
          zp S p z (cost α β γ (x : Int) - cost α β γ (y : Int))) p) p := by
    rw [mul_sum]
    congr 1; funext y
    rw [S.mul_comm, mul_sum]
    congr 1; funext x
    rw [S.mul_comm, ← zp_add S hp hper, Int.sub_eq_add_neg]
  -- shift the inner sum by y
  have e2 : (fun y : Nat => sumTo S (fun x : Nat =>
          zp S p z (cost α β γ (x : Int) - cost α β γ (y : Int))) p)
      = fun y : Nat => sumTo S (fun x : Nat =>
          zp S p z (cost α β γ ((x : Int) + (y : Int)) - cost α β γ (y : Int))) p := by
    funext y
    let f : Int → R := fun u => zp S p z (cost α β γ u - cost α β γ (y : Int))
    have hf : ∀ u v : Int, (p : Int) ∣ (u - v) → f u = f v := by
      intro u v ⟨c, hc⟩
      apply zp_congr
      have : cost α β γ u - cost α β γ (y : Int) - (cost α β γ v - cost α β γ (y : Int))
          = cost α β γ u - cost α β γ v := by omega
      rw [this, cost_sub, hc]
      exact ⟨c * (α * (u + v) + β), by rw [Int.mul_assoc]⟩
    exact (shift_invariant S hp f hf (y : Int)).symm
  -- each shifted row sum: p ones at x = 0, zero otherwise (row orthogonality)
  have e3 : ∀ x : Nat, 0 < x → x < p →
      sumTo S (fun y : Nat => zp S p z (cost α β γ ((x : Int) + (y : Int)) - cost α β γ (y : Int))) p
        = S.zero := by
    intro x hx hxp
    have hnd : ¬ (p : Int) ∣ (-(x : Int) - 0) := by
      intro hd
      have hd' : (p : Int) ∣ (x : Int) := by
        rw [Int.sub_zero] at hd; exact (Int.dvd_neg).mp hd
      have := Int.le_of_dvd (by omega) hd'
      omega
    have h := row_orth S hz hord euclid h2 α β γ hα (-(x : Int)) 0 hnd
    simp only [Int.sub_neg, Int.sub_zero] at h
    rw [← h]
    congr 1; funext y; rw [Int.add_comm]
  have e4 : sumTo S (fun y : Nat =>
        zp S p z (cost α β γ (((0 : Nat) : Int) + (y : Int)) - cost α β γ (y : Int))) p
      = sumTo S (fun _ => S.one) p := by
    congr 1; funext y
    rw [Int.natCast_zero, Int.zero_add, Int.sub_self]; exact zp_zero S
  rw [e1, e2, sum_comm]
  exact sum_first S _ _ p hp e4 e3

end MassKeeping

-- Fixture: the terms are met at p = 3 by S = Z/7, z = 2; G · G⁻ = 3.
namespace GaussNormFixture
open MassKeeping
def S7 : Scalars (Fin 7) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := fun a => -a
  add_assoc := by decide
  add_comm := by decide
  add_zero := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  mul_one := by decide
  mul_add := by decide
example : S7.mul (sumTo S7 (fun x : Nat => zp S7 3 (2 : Fin 7) (cost 1 1 0 (x : Int))) 3)
    (sumTo S7 (fun y : Nat => zp S7 3 (2 : Fin 7) (-(cost 1 1 0 (y : Int)))) 3) = 3 := by decide
-- The terms of `gauss_norm` are met together: the `QuadraticMassKeeping` fixture supplies them.
example := MassKeeping.gauss_norm MassKeepingFixture.S7 MassKeepingFixture.nzd
  MassKeepingFixture.ord3 MassKeepingFixture.euclid3 MassKeepingFixture.not2 1 1 0 (by decide)
end GaussNormFixture

#print axioms MassKeeping.sum_zero
#print axioms MassKeeping.sum_add
#print axioms MassKeeping.sum_comm
#print axioms MassKeeping.sum_first
#print axioms MassKeeping.cost_sub
#print axioms MassKeeping.gauss_norm
