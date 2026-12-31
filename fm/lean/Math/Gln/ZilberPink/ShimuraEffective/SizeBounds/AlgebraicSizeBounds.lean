import Gln.ZilberPink.ShimuraEffective.SizeBounds.Defs
import Gln.ZilberPink.ShimuraEffective.SizeBounds.SmallAlgebraicNumbers

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective.SizeClosure
open MvPolynomial

theorem iterate_pw_le_A_one {k R : ℕ} (h : 4 * k ≤ R) : pw^[k] R ≤ A 1 R := (iterate_pw_le_ack_four h).trans (ack_le_ack (by omega) le_rfl)
theorem big_A {k R : ℕ} (b : Big R) (h : k ≤ 16384 := by omega) : pw^[k] R ≤ A 1 R := iterate_pw_le_A_one (by unfold Big at b; omega)
section
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {x y : K} {P Q : MvPolynomial σ K} {s : Finset α}
theorem algebraicSize_mono (h : IsSmallAlgebraicNumber R x) (l : R ≤ R') : IsSmallAlgebraicNumber R' x := SmallElementCondition.mono h l
theorem al_pos (h : IsSmallAlgebraicNumber R x) : 1 ≤ R := SmallElementCondition.pos h
theorem algebraicSize_intCast {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : IsSmallAlgebraicNumber R (c : K) := smallAlgebraic_intCast h p
theorem algebraicSize_zero (p : 1 ≤ R) : IsSmallAlgebraicNumber R (0 : K) := smallAlgebraic_zero p
theorem algebraicSize_add (h : IsSmallAlgebraicNumber R x) (h' : IsSmallAlgebraicNumber R y) (l : 2 ≤ R) : IsSmallAlgebraicNumber (pw^[4] R) (x + y) := SmallElementCondition.add h h' l
theorem algebraicSize_mul (h : IsSmallAlgebraicNumber R x) (h' : IsSmallAlgebraicNumber R y) (l : 2 ≤ R) : IsSmallAlgebraicNumber (pw^[4] R) (x * y) := SmallElementCondition.mul h h' l
theorem algebraicSize_sum {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, IsSmallAlgebraicNumber R (f a)) : IsSmallAlgebraicNumber (pw^[4] R) (∑ a ∈ s, f a) := smallAlgebraic_sum c h
theorem algebraicSize_prod {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, IsSmallAlgebraicNumber R (f a)) : IsSmallAlgebraicNumber (pw^[4] R) (∏ a ∈ s, f a) := smallAlgebraic_prod c h
theorem ps_mono (h : IsSmallPolynomial R P) (l : R ≤ R') : IsSmallPolynomial R' P := SmallMvPolynomialCondition.mono h l
theorem ps_C (h : IsSmallAlgebraicNumber R x) : IsSmallPolynomial R (C x : MvPolynomial σ K) := smallPolynomial_C h
theorem ps_X (l : 1 ≤ R) (i : σ) : IsSmallPolynomial R (X i : MvPolynomial σ K) := smallPolynomial_X l i
theorem ps_sum {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, IsSmallPolynomial R (f a)) : IsSmallPolynomial (pw^[4] R) (∑ a ∈ s, f a) := smallPolynomial_sum c h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem ps_prod {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, IsSmallPolynomial R (f a)) : IsSmallPolynomial (pw^[8] R) (∏ a ∈ s, f a) :=
  smallPolynomial_prod n c h
theorem ps_mul (h : IsSmallPolynomial R P) (h' : IsSmallPolynomial R Q) (l : 2 ≤ R) : IsSmallPolynomial (pw^[8] R) (P * Q) := SmallMvPolynomialCondition.mul n h h' l
theorem ps_bind [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, IsSmallPolynomial R (f i)) (t : IsSmallPolynomial R T) : IsSmallPolynomial (pw^[28] R) (bind₁ f T) := smallPolynomial_bind n n' l h t
end
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem algebraicSize_inv (h : IsSmallAlgebraicNumber R z) : IsSmallAlgebraicNumber R z⁻¹ := SmallElementCondition.inv h
theorem algebraicSize_of_root {p : Polynomial K} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i, IsSmallAlgebraicNumber R (p.coeff i)) (e : p.eval z = 0) :
    IsSmallAlgebraicNumber (pw^[8] R) z := smallAlgebraic_of_root l p0 d h e

end ShimuraEffective.SizeClosure
