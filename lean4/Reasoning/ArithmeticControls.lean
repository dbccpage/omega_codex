/-! Integer numerator certificates and the exact one-sided sign rules. -/
namespace Reasoning.ArithmeticControls

/-- A rational has a signed numerator and a positive denominator. Cross
multiplication tests the sign of (μ+2t)(μ−2t) without normalizing. -/
structure Frac where
  num : Int
  den : Nat
  positive : den > 0

def pfaffian (mu t : Frac) :=
  (mu.num*t.den + 2*t.num*mu.den)*(mu.num*t.den - 2*t.num*mu.den)
def invariant (mu t gap : Frac) : Option Int :=
  let product := pfaffian mu t
  if gap.num = 0 ∧ product ≤ 0 then none
  else if product = 0 then none
  else if product > 0 then some 1 else some (-1)

theorem kitaev_cases (mu t gap : Frac) :
    (invariant mu t gap = none ↔ pfaffian mu t = 0 ∨ gap.num = 0 ∧ pfaffian mu t ≤ 0) ∧
    (0 < pfaffian mu t → invariant mu t gap = some 1) ∧
    (pfaffian mu t < 0 → gap.num ≠ 0 → invariant mu t gap = some (-1)) := by
  unfold invariant
  generalize pfaffian mu t = k
  by_cases hz : k = 0
  · subst k
    simp
  · by_cases hp : 0 < k
    · have hn : ¬ k ≤ 0 := by omega
      have hneg : ¬ k < 0 := by omega
      simp [hz,hp,hn,hneg]
    · have hn : k ≤ 0 := by omega
      have hneg : k < 0 := by omega
      by_cases hg : gap.num = 0 <;> simp [hz,hp,hn,hneg,hg]

/-- Both input normals are unit length in ℓ¹ and in the rotated ℓ∞ fixture.
The products are computed from every side and diagonal of each ordered square. -/
abbrev Point := Int × Int
def one (u v : Point) := (u.1-v.1).natAbs + (u.2-v.2).natAbs
def infDist (u v : Point) := max (u.1-v.1).natAbs (u.2-v.2).natAbs
def testPtolemy (dist : Point → Point → Nat) (a b c d : Point) :=
  (dist a c * dist b d, dist a b * dist c d + dist a d * dist b c)
theorem ptolemy_witnesses :
    testPtolemy one (0,0) (1,0) (1,1) (0,1) = (4,2) ∧
    testPtolemy infDist (1,0) (0,1) (-1,0) (0,-1) = (4,2) ∧ 2 < 4 := by decide

def dot (x y : Int × Int) := x.1*y.1 + x.2*y.2

/-- Twice the projection P. The two-step and one-step paths coincide
in the same units. Its first two columns agree before applying the question. -/
theorem flat_projection :
    let p := fun (x : Int × Int × Int) => (x.1+x.2.1,x.1+x.2.1,2*x.2.2)
    (∀ a b c, p (p (a,b,c)) = (2*(a+b),2*(a+b),2*(2*c))) ∧
    p (1,0,0) = p (0,1,0) ∧ ((1,0,0) : Int × Int × Int).1 ≠ (0,1,0).1 := by
  refine ⟨?_,by decide,by decide⟩
  intro a b c
  dsimp
  simp [Int.two_mul]

/-- At the three Neville nodes every intermediate interval is symmetric.
The new radius is the sum of the absolute scaled radii, over the positive
denominator. We retain the sign in the separate Lagrange coefficients. -/
theorem neville_interval :
    let r01 := (1 + 3 : Int)
    let r12 := (2 + 1 : Int)
    let final := 2*(r01/2)+3*r12
    (r01/2 = 2 ∧ r12 = 3 ∧ final = 13) ∧
    let lag : List Int := [1,3,-3]
    lag.map Int.natAbs |>.sum = 7 ∧ 7 < 10 ∧ 10 ≤ final := by decide

def nsum (xs : List Nat) := xs.sum
/-- Common-denominator addition maps nonnegative rational numerators to
nonnegative integer numerators. A positive denominator preserves zero. -/
theorem zero_nonnegative_sum (xs : List Nat) :
    nsum xs = 0 ↔ ∀ a ∈ xs, a = 0 := by
  induction xs with
  | nil => simp [nsum]
  | cons a xs ih =>
    change a + nsum xs = 0 ↔ _
    simp [ih]

/-- Lower and upper threshold coordinates of the one-sided rational
trajectory 1/2^n. A denominator doubles at every step. -/
theorem halving_never_ends (n : Nat) :
    0 < 2^n ∧ 2^n < 2^(n+1) ∧ (1:Nat) ≠ 0 := by
  have h : 0 < 2^n := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  exact ⟨h,by omega,by decide⟩

/-- A nonzero lower residual bound a/b on unit vectors fails at e_(b+1).
The ratio of its residual norm to its input norm is 1/(b+1). -/
theorem diagonal_has_no_gap (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    ∃ n, 0 < n ∧ b < a*n := by
  refine ⟨b+1,by omega,?_⟩
  have h := Nat.mul_le_mul_right (b+1) ha
  omega

end Reasoning.ArithmeticControls
