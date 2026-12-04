import WitnessedDifference.MixingClassification

/-!
# More sectors: Hadamard mixing keeps the same quadratic family, the cyclic sum map I + S keeps nothing (DER-12303)

Milestone 3 (L1 to L2), the N-sector follow-up to DER-12301. A state is a tuple of Gaussian
integers, a readout is separable `Σ u_j (a_j)` with nonnegative, zero-normalised integer sector
functions, and weight keeping at scale `p / q` is `q · R (T a) = p · R a` for every state.

Checked here (core only, axioms within `propext` and `Quot.sound`):

* `h4_keeps`: under the 4 × 4 Sylvester matrix `H₄` every common quadratic form keeps weight
  at scale 4, in particular the anisotropic `m² + 2 n²` (`h4_anisotropic_keeps`): more sectors
  do not force the square of the modulus.
* `h4_scale_four`: a nonzero keeping readout under `H₄` has scale 4 (`p = 4 q`), from the
  eight signed singleton states.
* `cyclic3_only_zero`, `cyclic4_only_zero`: under `a_j ↦ a_j + a_{j+1}` (indices mod N) for
  N = 3 and N = 4 the only nonnegative keeping readout is zero.
* `weighted_keeps`: the non-orthogonal `T = [[1, 2], [1, -1]]` keeps `q(a) + 2 q(b)` at
  scale 3, so unequal sector weights are possible outside sign matrices.
* `h4_perturbation_witness`: `|z|²` plus one unit at `5` in the first sector reads 26 at
  `(5, 0, 0, 0)` and 101 after `H₄`, defect `101 - 4·26 = -3`.

Not mechanised here: the general sign-matrix theorem (a nonzero readout exists iff
`Tᵀ T = N I`, then `c = N` and all sectors equal one PSD form), the odd-part elimination for
`H₄`, and `H₈`. The Rust replay checks them on finite instances (all 65,536 sign matrices of
order 4, `H₈` on 6,561 states).
-/

namespace WitnessedDifference.SignMatrixMixing

open WitnessedDifference.MixingClassification

theorem pneg_zero : pneg (0, 0) = (0, 0) := rfl
theorem padd_pneg (x : P) : padd x (pneg x) = (0, 0) := by
  cases x; simp only [padd, pneg]; exact Prod.ext (Int.add_right_neg _) (Int.add_right_neg _)
theorem padd_pneg_left (x : P) : padd (pneg x) x = (0, 0) := by
  cases x; simp only [padd, pneg]; exact Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)

/-! ## The Sylvester matrix `H₄` -/

/-- `H₄ a`, rows `(+ + + +)`, `(+ - + -)`, `(+ + - -)`, `(+ - - +)`. -/
def h4o1 (a1 a2 a3 a4 : P) : P := padd (padd a1 a2) (padd a3 a4)
def h4o2 (a1 a2 a3 a4 : P) : P := psub (padd a1 a3) (padd a2 a4)
def h4o3 (a1 a2 a3 a4 : P) : P := psub (padd a1 a2) (padd a3 a4)
def h4o4 (a1 a2 a3 a4 : P) : P := psub (padd a1 a4) (padd a2 a3)

/-- Weight keeping under `H₄` at scale `p / q` for sector functions `u₁ … u₄`. -/
def KeepsH4 (u1 u2 u3 u4 : P → Int) (p q : Int) : Prop :=
  ∀ a1 a2 a3 a4 : P,
    q * (u1 (h4o1 a1 a2 a3 a4) + u2 (h4o2 a1 a2 a3 a4) + u3 (h4o3 a1 a2 a3 a4) + u4 (h4o4 a1 a2 a3 a4))
      = p * (u1 a1 + u2 a2 + u3 a3 + u4 a4)

/-- **Converse for `H₄`.** Every common quadratic form keeps weight at scale 4. -/
theorem h4_keeps (A D C : Int) : KeepsH4 (qf A D C) (qf A D C) (qf A D C) (qf A D C) 4 1 := by
  intro ⟨m1, n1⟩ ⟨m2, n2⟩ ⟨m3, n3⟩ ⟨m4, n4⟩
  simp only [h4o1, h4o2, h4o3, h4o4, qf, padd, psub, Int.one_mul]
  int_ring

/-- More sectors do not force isotropy: `m² + 2 n²` keeps weight under `H₄`. -/
theorem h4_anisotropic_keeps : KeepsH4 (qf 1 0 2) (qf 1 0 2) (qf 1 0 2) (qf 1 0 2) 4 1 :=
  h4_keeps 1 0 2

/-- **Scale four.** A nonnegative, zero-normalised readout that keeps weight under `H₄` and is
nonzero at `x` has `p = 4 q`. -/
theorem h4_scale_four (u1 u2 u3 u4 : P → Int) (p q : Int)
    (h01 : u1 (0, 0) = 0) (h02 : u2 (0, 0) = 0) (h03 : u3 (0, 0) = 0) (h04 : u4 (0, 0) = 0)
    (n1 : ∀ z, 0 ≤ u1 z) (n2 : ∀ z, 0 ≤ u2 z) (n3 : ∀ z, 0 ≤ u3 z) (n4 : ∀ z, 0 ≤ u4 z)
    (h : KeepsH4 u1 u2 u3 u4 p q) (x : P) (hx : 0 < u1 x + u2 x + u3 x + u4 x) : p = 4 * q := by
  have e1 := h x (0, 0) (0, 0) (0, 0)
  have e2 := h (0, 0) x (0, 0) (0, 0)
  have e3 := h (0, 0) (0, 0) x (0, 0)
  have e4 := h (0, 0) (0, 0) (0, 0) x
  have f1 := h (pneg x) (0, 0) (0, 0) (0, 0)
  have f2 := h (0, 0) (pneg x) (0, 0) (0, 0)
  have f3 := h (0, 0) (0, 0) (pneg x) (0, 0)
  have f4 := h (0, 0) (0, 0) (0, 0) (pneg x)
  simp only [h4o1, h4o2, h4o3, h4o4, padd_zero, zero_padd, psub_zero, zero_psub, pneg_pneg,
    h01, h02, h03, h04, Int.add_zero, Int.zero_add] at e1 e2 e3 e4 f1 f2 f3 f4
  have : 0 ≤ u1 (pneg x) := n1 _
  have : 0 ≤ u2 (pneg x) := n2 _
  have : 0 ≤ u3 (pneg x) := n3 _
  have : 0 ≤ u4 (pneg x) := n4 _
  have hsum : (p - 4 * q) * (u1 x + u2 x + u3 x + u4 x + u1 (pneg x) + u2 (pneg x) + u3 (pneg x) + u4 (pneg x)) = 0 := by
    simp only [Int.sub_mul, Int.mul_add] at *
    simp only [four_mul_add, Int.add_mul] at *
    omega
  rcases Int.mul_eq_zero.mp hsum with h0 | h0
  · omega
  · omega

/-- The perturbation witness of the source: `R (5,0,0,0) = 26`, `R (H₄ (5,0,0,0)) = 101`. -/
def uPert5 (z : P) : Int := norm z + (if z = (5, 0) then 1 else 0)

theorem h4_perturbation_witness :
    uPert5 (5, 0) + norm (0, 0) + norm (0, 0) + norm (0, 0) = 26 ∧
    uPert5 (h4o1 (5, 0) (0, 0) (0, 0) (0, 0)) + norm (h4o2 (5, 0) (0, 0) (0, 0) (0, 0)) +
      norm (h4o3 (5, 0) (0, 0) (0, 0) (0, 0)) + norm (h4o4 (5, 0) (0, 0) (0, 0) (0, 0)) = 101 := by
  decide

/-! ## The cyclic sum map `I + S`, `a_j ↦ a_j + a_{j+1}` (not the shift `S`) -/

/-- Weight keeping under the cyclic map for `N = 3`. -/
def KeepsCyc3 (u1 u2 u3 : P → Int) (p q : Int) : Prop :=
  ∀ a1 a2 a3 : P, q * (u1 (padd a1 a2) + u2 (padd a2 a3) + u3 (padd a3 a1)) = p * (u1 a1 + u2 a2 + u3 a3)

/-- **Cyclic, N = 3.** The only nonnegative, zero-normalised keeping readout is zero. -/
theorem cyclic3_only_zero (u1 u2 u3 : P → Int) (p q : Int) (hq : 0 < q)
    (h01 : u1 (0, 0) = 0) (h02 : u2 (0, 0) = 0) (h03 : u3 (0, 0) = 0)
    (n1 : ∀ z, 0 ≤ u1 z) (n2 : ∀ z, 0 ≤ u2 z) (n3 : ∀ z, 0 ≤ u3 z)
    (h : KeepsCyc3 u1 u2 u3 p q) : ∀ x, u1 x = 0 ∧ u2 x = 0 ∧ u3 x = 0 := by
  -- singleton equations at a point y
  have sing : ∀ y : P, q * (u1 y + u3 y) = p * u1 y ∧ q * (u1 y + u2 y) = p * u2 y ∧
      q * (u2 y + u3 y) = p * u3 y := by
    intro y
    have e1 := h y (0, 0) (0, 0)
    have e2 := h (0, 0) y (0, 0)
    have e3 := h (0, 0) (0, 0) y
    simp only [padd_zero, zero_padd, h01, h02, h03, Int.add_zero, Int.zero_add] at e1 e2 e3
    exact ⟨e1, e2, e3⟩
  intro x
  rcases Int.lt_or_eq_of_le (Int.add_nonneg (Int.add_nonneg (n1 x) (n2 x)) (n3 x)) with hx | hx
  · exfalso
    have ⟨a1, a2, a3⟩ := sing x
    have hp : p = 2 * q := by
      have hs : (p - 2 * q) * (u1 x + u2 x + u3 x) = 0 := by
        simp only [Int.sub_mul, Int.mul_add] at *
        simp only [two_mul_add, Int.add_mul] at *
        omega
      rcases Int.mul_eq_zero.mp hs with h0 | h0 <;> omega
    subst hp
    -- at scale 2 the sectors agree at every point
    have eq : ∀ y : P, u2 y = u1 y ∧ u3 y = u1 y := by
      intro y
      have ⟨b1, b2, _⟩ := sing y
      rw [Int.mul_comm 2 q, Int.mul_assoc] at b1 b2
      have c1 := Int.eq_of_mul_eq_mul_left (by omega) b1
      have c2 := Int.eq_of_mul_eq_mul_left (by omega) b2
      exact ⟨by omega, by omega⟩
    -- the state (x, -x, 0)
    have e := h x (pneg x) (0, 0)
    simp only [padd_pneg, padd_zero, zero_padd, h01, h03, Int.add_zero, Int.zero_add] at e
    rw [Int.mul_comm 2 q, Int.mul_assoc] at e
    have e' := Int.eq_of_mul_eq_mul_left (by omega) e
    have ⟨g2, g3⟩ := eq x
    have ⟨k2, _⟩ := eq (pneg x)
    have := n1 (pneg x)
    omega
  · exact ⟨by have := n1 x; have := n2 x; have := n3 x; omega,
           by have := n1 x; have := n2 x; have := n3 x; omega,
           by have := n1 x; have := n2 x; have := n3 x; omega⟩

/-- Weight keeping under the cyclic map for `N = 4`. -/
def KeepsCyc4 (u1 u2 u3 u4 : P → Int) (p q : Int) : Prop :=
  ∀ a1 a2 a3 a4 : P,
    q * (u1 (padd a1 a2) + u2 (padd a2 a3) + u3 (padd a3 a4) + u4 (padd a4 a1))
      = p * (u1 a1 + u2 a2 + u3 a3 + u4 a4)

/-- **Cyclic, N = 4.** The alternating state `(x, -x, x, -x)` maps to zero, so for a positive
scale the only nonnegative, zero-normalised keeping readout is zero. -/
theorem cyclic4_only_zero (u1 u2 u3 u4 : P → Int) (p q : Int) (hp : 0 < p)
    (h01 : u1 (0, 0) = 0) (h02 : u2 (0, 0) = 0) (h03 : u3 (0, 0) = 0) (h04 : u4 (0, 0) = 0)
    (n1 : ∀ z, 0 ≤ u1 z) (n2 : ∀ z, 0 ≤ u2 z) (n3 : ∀ z, 0 ≤ u3 z) (n4 : ∀ z, 0 ≤ u4 z)
    (h : KeepsCyc4 u1 u2 u3 u4 p q) : ∀ x, u1 x = 0 ∧ u2 x = 0 ∧ u3 x = 0 ∧ u4 x = 0 := by
  have kill : ∀ y : P, u1 y + u2 (pneg y) + u3 y + u4 (pneg y) = 0 := by
    intro y
    have e := h y (pneg y) y (pneg y)
    simp only [padd_pneg, padd_pneg_left, h01, h02, h03, h04, Int.add_zero, Int.mul_zero] at e
    have := n1 y; have := n2 (pneg y); have := n3 y; have := n4 (pneg y)
    rcases Int.lt_or_eq_of_le (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (n1 y) (n2 (pneg y))) (n3 y)) (n4 (pneg y))) with hs | hs
    · exact absurd e.symm (Int.ne_of_gt (Int.mul_pos hp hs))
    · exact hs.symm
  intro x
  have k1 := kill x
  have k2 := kill (pneg x)
  rw [pneg_pneg] at k2
  have := n1 x; have := n2 (pneg x); have := n3 x; have := n4 (pneg x)
  have := n1 (pneg x); have := n2 x; have := n3 (pneg x); have := n4 x
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ## A non-orthogonal matrix with unequal weights -/

/-- **Weighted example.** `T = [[1, 2], [1, -1]]` keeps `q(a) + 2 q(b)` at scale 3 for every
quadratic form `q`. -/
theorem weighted_keeps (A D C : Int) (a b : P) :
    qf A D C (padd a (padd b b)) + 2 * qf A D C (psub a b) = 3 * (qf A D C a + 2 * qf A D C b) := by
  obtain ⟨m, n⟩ := a
  obtain ⟨r, s⟩ := b
  simp only [qf, padd, psub]
  have three : ∀ x : Int, 3 * x = x + x + x := fun x => by omega
  simp only [three]
  int_ring

end WitnessedDifference.SignMatrixMixing
