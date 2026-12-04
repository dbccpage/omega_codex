import PhaseKernels.GaussNorm
/-!
# Site-dependent step costs: which keep mass (milestone 5.4, a potential)

Core-only Lean 4.33; imports only `PhaseKernels.GaussNorm` (DER-11501), which imports
`PhaseKernels.QuadraticMassKeeping` (DER-11500).

Terms (what must hold for the result to count), as in `QuadraticMassKeeping`:
* `S` is a commutative ring with one (the `Scalars` fields) and `NoZeroDivisors S`;
* `z` has exact order `p`;
* `p` is an odd prime, given as Euclid's property over `Int` and `¬ p ∣ 2`;
* `p` ones are not zero (`hp1`: the scalars do not have characteristic `p`).

Setting. Row `y` carries its own cost `c_y(d) = α(y) d² + β(y) d + γ(y)`, and site `x`
carries a potential phase `z^(−V(x))` inside the sum:
`K(y, x) = z^(c_y(x − y) − V(x))`. With `α`, `β`, `γ` constant and `V = 0` this is the
shift-invariant kernel of DER-11500.

Results.
* `quad_sum_zero_iff`: a quadratic phase sum `Σ_{x<p} z^(A x² + L x + C)` is zero iff
  `p ∣ A` and `¬ p ∣ L`. One direction is `gauss_norm` (`G · G⁻ = p ≠ 0`), the other the
  geometric sum.
* `potential_free`: the potential `V` drops out of every row pair.
* `row_pair_zero_iff`: rows `y` and `y'` pair to zero iff `p ∣ α(y) − α(y')` and
  `¬ p ∣ π(y) − π(y')`, with the shifted drift `π(y) = β(y) − 2 α(y) y`.
* `site_mass_keeping_iff`: all distinct rows on `0..p−1` pair to zero iff `α` is constant
  mod `p` there and `π` takes distinct values mod `p` (a bijection of `Z/p`).
  So `γ` and `V` are free, the quadratic coefficient must be the same at every site, and
  the drift may vary only by a permutation.
* `recovers_shift_invariant` (constant `α ≢ 0`, `β`) and `linear_site_cost`
  (`α = 0`, `β(y) = y`: the kernel `z^(y(x − y))`, which is not shift invariant) are the
  two ends of the family.
* Read with `conj z = z⁻¹`, "pair to zero" is `K K† = p·I` off the diagonal (`row_self` is
  the diagonal); that reading is a further term (IMG-03), not proved here.
-/

namespace MassKeeping

variable {R : Type} (S : Scalars R) {p : Nat} {z : R}

/-- Exponent of the site kernel: `c_y(x − y) − V(x)` with `c_y(d) = α(y) d² + β(y) d + γ(y)`. -/
def siteExp (α β γ V : Int → Int) (y x : Int) : Int := cost (α y) (β y) (γ y) (x - y) - V x

/-- The shifted drift `π(y) = β(y) − 2 α(y) y`: the coefficient of `x` in row `y`. -/
def drift (α β : Int → Int) (y : Int) : Int := β y - 2 * α y * y

theorem site_cost_diff (a b c a' b' c' x y y' : Int) :
    cost a b c (x - y) - cost a' b' c' (x - y')
      = cost (a - a') ((b - 2 * a * y) - (b' - 2 * a' * y'))
          (cost a b c (-y) - cost a' b' c' (-y')) x := by
  have e1 : 2 * a * y = a * y + a * y := by rw [Int.mul_assoc]; omega
  have e2 : 2 * a' * y' = a' * y' + a' * y' := by rw [Int.mul_assoc]; omega
  rw [e1, e2]
  unfold cost
  simp only [Int.mul_sub, Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_neg, Int.neg_neg]
  omega

theorem site_exp_diff (α β γ V : Int → Int) (y y' x : Int) :
    siteExp α β γ V y x - siteExp α β γ V y' x
      = cost (α y - α y') (drift α β y - drift α β y')
          (cost (α y) (β y) (γ y) (-y) - cost (α y') (β y') (γ y') (-y')) x := by
  unfold drift
  rw [← site_cost_diff]
  unfold siteExp
  omega

theorem sum_const (w : R) (n : Nat) :
    sumTo S (fun _ => w) n = S.mul w (sumTo S (fun _ => S.one) n) := by
  rw [mul_sum]
  congr 1; funext x; exact (S.mul_one w).symm

theorem one_ne_zero (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero) : S.one ≠ S.zero := by
  intro h
  apply hp1
  rw [← S.mul_one (sumTo S (fun _ => S.one) p), h]
  exact mul_zero S _

theorem zp_ne_zero (hp : 0 < p) (hper : pow S z p = S.one) (h1 : S.one ≠ S.zero) (M : Int) :
    zp S p z M ≠ S.zero := by
  intro h
  apply h1
  have e := zp_add S hp hper M (-M)
  have h0 : M + -M = 0 := by omega
  rw [h0, zp_zero, h, S.mul_comm, mul_zero] at e
  exact e

/-- A quadratic phase sum with `¬ p ∣ A` is not zero: `G · G⁻ = p` ones, which are not zero. -/
theorem gauss_ne_zero (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (A B C : Int) (hA : ¬ (p : Int) ∣ A) :
    sumTo S (fun x : Nat => zp S p z (cost A B C (x : Int))) p ≠ S.zero := by
  intro h
  apply hp1
  rw [← gauss_norm S hz hord euclid h2 A B C hA, h, S.mul_comm]
  exact mul_zero S _

/-- A quadratic phase sum is zero iff the quadratic coefficient vanishes mod `p` and the
linear one does not. -/
theorem quad_sum_zero_iff (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero) (A L C : Int) :
    sumTo S (fun x : Nat => zp S p z (cost A L C (x : Int))) p = S.zero
      ↔ ((p : Int) ∣ A ∧ ¬ (p : Int) ∣ L) := by
  have hp := hord.pos
  have hper := hord.period
  constructor
  · intro h
    by_cases hA : (p : Int) ∣ A
    · refine ⟨hA, fun hL => ?_⟩
      have hc : (fun x : Nat => zp S p z (cost A L C (x : Int))) = fun _ => zp S p z C := by
        funext x
        apply zp_congr
        obtain ⟨a, ha⟩ := hA
        obtain ⟨l, hl⟩ := hL
        refine ⟨a * (x : Int) * (x : Int) + l * (x : Int), ?_⟩
        unfold cost
        rw [ha, hl]
        simp only [Int.mul_add, Int.mul_assoc]
        omega
      rw [hc, sum_const] at h
      rcases hz _ _ h with h' | h'
      · exact zp_ne_zero S hp hper (one_ne_zero S hp1) C h'
      · exact hp1 h'
    · exact absurd h (gauss_ne_zero S hz hord euclid h2 hp1 A L C hA)
  · intro ⟨hA, hL⟩
    have hc : (fun x : Nat => zp S p z (cost A L C (x : Int)))
        = fun x : Nat => S.mul (zp S p z C) (pow S (zp S p z L) x) := by
      funext x
      rw [← zp_mul_nat S hp hper, ← zp_add S hp hper]
      apply zp_congr
      obtain ⟨a, ha⟩ := hA
      refine ⟨a * (x : Int) * (x : Int), ?_⟩
      unfold cost
      rw [ha]
      simp only [Int.mul_assoc]
      omega
    rw [hc, ← mul_sum]
    have hwp : pow S (zp S p z L) p = S.one := by
      rw [← zp_mul_nat S hp hper]
      rw [zp_congr S (b := 0) ⟨L, by rw [Int.sub_zero, Int.mul_comm]⟩, zp_zero]
    rw [geom_zero S hz _ (zp_ne_one S hord L hL) hwp, mul_zero]

/-- The potential drops out: every row pair is the same with `V` as with `V = 0`. -/
theorem potential_free (α β γ V : Int → Int) (y y' : Int) :
    sumTo S (fun x : Nat => zp S p z (siteExp α β γ V y (x : Int) - siteExp α β γ V y' (x : Int))) p
      = sumTo S (fun x : Nat => zp S p z
          (siteExp α β γ (fun _ => 0) y (x : Int) - siteExp α β γ (fun _ => 0) y' (x : Int))) p := by
  congr 1; funext x; congr 1; unfold siteExp; omega

/-- On the diagonal a row pairs with itself to `p` ones, for every cost and potential. -/
theorem row_self (α β γ V : Int → Int) (y : Int) :
    sumTo S (fun x : Nat => zp S p z (siteExp α β γ V y (x : Int) - siteExp α β γ V y (x : Int))) p
      = sumTo S (fun _ => S.one) p := by
  congr 1; funext x; rw [Int.sub_self]; exact zp_zero S

/-- Rows `y`, `y'` pair to zero iff the quadratic coefficients agree mod `p` and the
shifted drifts do not. -/
theorem row_pair_zero_iff (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (α β γ V : Int → Int) (y y' : Int) :
    sumTo S (fun x : Nat => zp S p z (siteExp α β γ V y (x : Int) - siteExp α β γ V y' (x : Int))) p
        = S.zero
      ↔ ((p : Int) ∣ (α y - α y') ∧ ¬ (p : Int) ∣ (drift α β y - drift α β y')) := by
  have e : (fun x : Nat => zp S p z (siteExp α β γ V y (x : Int) - siteExp α β γ V y' (x : Int)))
      = fun x : Nat => zp S p z (cost (α y - α y') (drift α β y - drift α β y')
          (cost (α y) (β y) (γ y) (-y) - cost (α y') (β y') (γ y') (-y')) (x : Int)) := by
    funext x; rw [site_exp_diff]
  rw [e]
  exact quad_sum_zero_iff S hz hord euclid h2 hp1 _ _ _

/-- All distinct rows on `0..p−1` pair to zero iff the quadratic coefficient is constant
mod `p` there and the shifted drift takes distinct values mod `p`. -/
theorem site_mass_keeping_iff (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (α β γ V : Int → Int) :
    (∀ y y' : Nat, y < p → y' < p → y ≠ y' →
      sumTo S (fun x : Nat => zp S p z
        (siteExp α β γ V (y : Int) (x : Int) - siteExp α β γ V (y' : Int) (x : Int))) p = S.zero)
      ↔ (∀ y y' : Nat, y < p → y' < p → y ≠ y' →
          (p : Int) ∣ (α y - α y') ∧ ¬ (p : Int) ∣ (drift α β y - drift α β y')) := by
  constructor
  · intro h y y' hy hy' hne
    exact (row_pair_zero_iff S hz hord euclid h2 hp1 α β γ V y y').mp (h y y' hy hy' hne)
  · intro h y y' hy hy' hne
    exact (row_pair_zero_iff S hz hord euclid h2 hp1 α β γ V y y').mpr (h y y' hy hy' hne)

/-- Mass keeping forces one quadratic coefficient mod `p` at every site. -/
theorem uniform_coefficient (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (α β γ V : Int → Int)
    (hk : ∀ y y' : Nat, y < p → y' < p → y ≠ y' →
      sumTo S (fun x : Nat => zp S p z
        (siteExp α β γ V (y : Int) (x : Int) - siteExp α β γ V (y' : Int) (x : Int))) p = S.zero)
    (y y' : Nat) (hy : y < p) (hy' : y' < p) : (p : Int) ∣ (α y - α y') := by
  by_cases hne : y = y'
  · subst hne; exact ⟨0, by omega⟩
  · exact ((site_mass_keeping_iff S hz hord euclid h2 hp1 α β γ V).mp hk y y' hy hy' hne).1

/-- Constant `α ≢ 0` and constant `β`: the shift-invariant case of DER-11500 again. -/
theorem recovers_shift_invariant
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (a b : Int) (ha : ¬ (p : Int) ∣ a) (y y' : Int)
    (hy : ¬ (p : Int) ∣ (y - y')) :
    (p : Int) ∣ ((fun _ => a) y - (fun _ => a) y') ∧
      ¬ (p : Int) ∣ (drift (fun _ => a) (fun _ => b) y - drift (fun _ => a) (fun _ => b) y') := by
  refine ⟨⟨0, by simp⟩, ?_⟩
  intro hd
  have e : drift (fun _ => a) (fun _ => b) y - drift (fun _ => a) (fun _ => b) y'
      = 2 * (a * (y' - y)) := by
    unfold drift
    simp only [Int.mul_sub, Int.mul_assoc]
    omega
  rw [e] at hd
  rcases euclid _ _ hd with h | h
  · exact h2 h
  · rcases euclid _ _ h with h | h
    · exact ha h
    · apply hy
      obtain ⟨c, hc⟩ := h
      exact ⟨-c, by rw [Int.mul_neg]; omega⟩

/-- `α = 0`, `β(y) = y`: the kernel `z^(y (x − y))` is not shift invariant and has no
quadratic cost, yet its distinct rows pair to zero. -/
theorem linear_site_cost (y y' : Int) (hy : ¬ (p : Int) ∣ (y - y')) :
    (p : Int) ∣ ((fun _ => (0 : Int)) y - (fun _ => (0 : Int)) y') ∧
      ¬ (p : Int) ∣ (drift (fun _ => 0) (fun u => u) y - drift (fun _ => 0) (fun u => u) y') := by
  refine ⟨⟨0, by simp⟩, ?_⟩
  have e : drift (fun _ => 0) (fun u => u) y - drift (fun _ => 0) (fun u => u) y' = y - y' := by
    unfold drift; simp
  rw [e]; exact hy

end MassKeeping

-- Fixture: the terms are met at p = 3 by S = Z/7, z = 2 (supplied by the
-- `QuadraticMassKeeping` fixture), with `3` ones not zero in Z/7.
namespace SiteCostFixture
open MassKeeping

-- `3` ones are not zero in Z/7.
example : sumTo MassKeepingFixture.S7 (fun _ => MassKeepingFixture.S7.one) 3
    ≠ MassKeepingFixture.S7.zero := by decide

/-- A quadratic coefficient that changes at one site: rows 0 and 1 no longer pair to zero. -/
def αBump : Int → Int := fun y => if y = 0 then 1 else 2

example : sumTo MassKeepingFixture.S7 (fun x : Nat => zp MassKeepingFixture.S7 3 (2 : Fin 7)
    (siteExp αBump (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 (x : Int)
      - siteExp αBump (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 (x : Int))) 3 ≠ 0 := by decide

/-- A potential on one site: rows 0 and 1 still pair to zero. -/
example : sumTo MassKeepingFixture.S7 (fun x : Nat => zp MassKeepingFixture.S7 3 (2 : Fin 7)
    (siteExp (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun x => if x = 2 then 1 else 0) 0 (x : Int)
      - siteExp (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun x => if x = 2 then 1 else 0) 1
          (x : Int))) 3 = 0 := by decide

-- The terms of `site_mass_keeping_iff` are met together.
example := site_mass_keeping_iff MassKeepingFixture.S7 MassKeepingFixture.nzd
  MassKeepingFixture.ord3 MassKeepingFixture.euclid3 MassKeepingFixture.not2 (by decide)
  αBump (fun _ => 0) (fun _ => 0) (fun _ => 0)
end SiteCostFixture

#print axioms MassKeeping.site_cost_diff
#print axioms MassKeeping.site_exp_diff
#print axioms MassKeeping.sum_const
#print axioms MassKeeping.one_ne_zero
#print axioms MassKeeping.zp_ne_zero
#print axioms MassKeeping.gauss_ne_zero
#print axioms MassKeeping.quad_sum_zero_iff
#print axioms MassKeeping.potential_free
#print axioms MassKeeping.row_self
#print axioms MassKeeping.row_pair_zero_iff
#print axioms MassKeeping.site_mass_keeping_iff
#print axioms MassKeeping.uniform_coefficient
#print axioms MassKeeping.recovers_shift_invariant
#print axioms MassKeeping.linear_site_cost
