/-
QuadraticCycle.lean  (standalone, core only: imports Init and nothing else)

Return period of the quadratic kernel K_a(x,y) = z^(a (y-x)^2) on Z/p, z of exact
order p, p an odd prime, p not dividing a.

Plane-wave form (taken as a term from the walk, row 12 of schrodinger_from_terms.md,
re-checked for p up to 13 in quadratic_cycle.rs): K e_k = G(a) z^(e_k) e_k with
4a e_k + k^2 = 0 (mod p). After t ticks mode k carries z^(t e_k) relative to mode 0.

Part A: mode k is back in step with mode 0 after t ticks iff p | t k^2, iff p | t
        (k != 0 mod p). So K^t is a scalar iff p | t: the projective period is
        exactly p (K^p = G(a)^p I, not I), the same for every nonzero mode, and a
        plays no part. U = K / G(a) has U^p = I (quadratic_cycle.rs). Pure quadratic
        cost only: with a linear term b != 0 the mode k = -2b stays in step with 0.
        SCOPE: Part A is Nat arithmetic only. It does not mention K, z or Z[z].
        The bridge "K^t scalar iff z^(t e_k) = 1 for all k iff p | t e_k" is NOT
        proved here. It needs (i) the plane-wave form, (ii) G(a)^t cancellable in
        Z[z], (iii) the plane waves spanning once p is inverted, (iv) z^e = 1 iff
        p | e. For K itself the period is kernel-checked only in Part C (p = 3,5,7).
Part B: in any carrier with an associative product and a unit, a shift eigenvector
        f(x+1) = lam f(x) is f(x) = lam^x f(0); if f is p-periodic and f(0) cancels,
        lam^p = 1. So every shift eigenvector is a multiple f(0) lam^x of a plane
        wave with lam^p = 1 (an eigenline, not a normalised vector).
Part C: kernel computation in Z[C_p x C_p] (the circulant row of K^t), modulo the
        relation 1 + z + ... + z^(p-1) = 0: K^t is scalar for t = p and not for
        0 < t < p, at p = 3 (a = 1, 2), p = 5 (a = 1..4), p = 7 (a = 1, 3, 6).
-/

namespace QuadraticCycle

/-! ## Part A: the period is p -/

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

theorem coprime_of_not_dvd {p c : Nat} (hp : IsPrime p) (h : ¬ p ∣ c) :
    Nat.Coprime p c := by
  cases hp.2 (Nat.gcd p c) (Nat.gcd_dvd_left p c) with
  | inl h1 => exact h1
  | inr h2 => exact absurd (h2 ▸ Nat.gcd_dvd_right p c) h

theorem euclid {p m n : Nat} (hp : IsPrime p) (h : p ∣ m * n) : p ∣ m ∨ p ∣ n := by
  by_cases hm : p ∣ m
  · exact Or.inl hm
  · exact Or.inr ((coprime_of_not_dvd hp hm).dvd_of_dvd_mul_left h)

theorem odd_prime_not_dvd_four {p : Nat} (hp : IsPrime p) (odd : p % 2 = 1) :
    ¬ p ∣ 4 := by
  intro h
  have h2 : p ∣ 2 := by
    cases euclid hp (show p ∣ 2 * 2 from h) with
    | inl x => exact x
    | inr x => exact x
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
  have : p = 2 := Nat.le_antisymm hle hp.1
  subst this
  exact absurd odd (by decide)

/-- Bridge from the eigenphase e (4a e + t k^2 = 0 mod p) to the plain condition
p | t k^2: mode k is in step with mode 0 after t ticks iff p | t k^2. -/
theorem realign_iff {p a e t k : Nat} (hp : IsPrime p) (odd : p % 2 = 1)
    (ha : ¬ p ∣ a) (eig : p ∣ 4 * a * e + t * k * k) :
    p ∣ e ↔ p ∣ t * k * k := by
  constructor
  · intro he
    have h4 : p ∣ 4 * a * e := Nat.dvd_mul_left_of_dvd he (4 * a)
    exact (Nat.dvd_add_right h4).mp eig
  · intro htk
    have h4 : p ∣ 4 * a * e := (Nat.dvd_add_left htk).mp eig
    cases euclid hp h4 with
    | inr x => exact x
    | inl x =>
      cases euclid hp x with
      | inl y => exact absurd y (odd_prime_not_dvd_four hp odd)
      | inr y => exact absurd y ha

/-- One nonzero mode: in step with mode 0 after t ticks iff p | t. -/
theorem mode_period {p t k : Nat} (hp : IsPrime p) (hk : ¬ p ∣ k) :
    p ∣ t * k * k ↔ p ∣ t := by
  constructor
  · intro h
    cases euclid hp h with
    | inr y => exact absurd y hk
    | inl y =>
      cases euclid hp y with
      | inl z => exact z
      | inr z => exact absurd z hk
  · intro h
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd h k) k

/-- All modes at once: K^t is a scalar (every mode in step with mode 0) iff p | t.
The least such t > 0 is p; a does not enter. -/
theorem all_modes_period {p t : Nat} (hp : IsPrime p) :
    (∀ k, p ∣ t * k * k) ↔ p ∣ t := by
  constructor
  · intro h
    have h1 : ¬ p ∣ 1 := by
      intro d
      have := Nat.le_of_dvd (by decide) d
      have := hp.1
      omega
    exact (mode_period hp h1).mp (h 1)
  · intro h k
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd h k) k

theorem least_period {p t : Nat} (hp : IsPrime p) (pos : 0 < t) (lt : t < p) :
    ¬ (∀ k, p ∣ t * k * k) := by
  intro h
  have := Nat.le_of_dvd pos ((all_modes_period hp).mp h)
  omega

/-! ## Part B: shift eigenvectors are plane waves -/

def npow {A : Type} (mul : A → A → A) (one : A) (lam : A) : Nat → A
  | 0 => one
  | n + 1 => mul lam (npow mul one lam n)

theorem eigen_is_wave {A : Type} (mul : A → A → A) (one : A)
    (assoc : ∀ x y w, mul (mul x y) w = mul x (mul y w))
    (one_mul : ∀ x, mul one x = x)
    (lam : A) (f : Nat → A) (step : ∀ x, f (x + 1) = mul lam (f x)) :
    ∀ x, f x = mul (npow mul one lam x) (f 0) := by
  intro x
  induction x with
  | zero => simp [npow, one_mul]
  | succ n ih => rw [step, ih, npow, assoc]

theorem eigen_root {A : Type} (mul : A → A → A) (one : A)
    (assoc : ∀ x y w, mul (mul x y) w = mul x (mul y w))
    (one_mul : ∀ x, mul one x = x) (f0 : A)
    (cancel : ∀ x y, mul x f0 = mul y f0 → x = y)
    (lam : A) (f : Nat → A) (p : Nat) (h0 : f 0 = f0)
    (step : ∀ x, f (x + 1) = mul lam (f x)) (per : f p = f 0) :
    npow mul one lam p = one := by
  apply cancel
  have := eigen_is_wave mul one assoc one_mul lam f step p
  rw [per, h0] at this
  rw [← this, one_mul]

/-- Converse: lam^x is a p-periodic shift eigenvector once lam^p = 1. -/
theorem wave_is_eigen {A : Type} (mul : A → A → A) (one : A)
    (assoc : ∀ x y w, mul (mul x y) w = mul x (mul y w))
    (one_mul : ∀ x, mul one x = x)
    (lam : A) (p : Nat) (root : npow mul one lam p = one) :
    (∀ x, npow mul one lam (x + 1) = mul lam (npow mul one lam x)) ∧
    (∀ x, npow mul one lam (x + p) = npow mul one lam x) := by
  refine ⟨fun x => rfl, ?_⟩
  intro x
  have key : ∀ x, npow mul one lam (x + p) = mul (npow mul one lam x) (npow mul one lam p) := by
    intro x
    induction x with
    | zero => simp [npow, one_mul]
    | succ n ih =>
      rw [Nat.add_right_comm, npow, ih, npow, assoc]
  rw [key, root]
  clear key
  induction x with
  | zero => exact one_mul one
  | succ n ih => rw [npow, assoc, ih]

/-! ## Part C: the kernel itself, computed in Z[C_p x C_p] -/

/-- Entry (d, j) of a row lives at index d*p + j; it is the coefficient of z^j in
the circulant entry K^t(x, x+d). -/
def coef (u : List Int) (i : Nat) : Int := u.getD i 0

def sumRange (n : Nat) (f : Nat → Int) : Int :=
  (List.range n).foldl (fun s i => s + f i) 0

def conv (p : Nat) (u v : List Int) : List Int :=
  (List.range (p * p)).map fun idx =>
    let d := idx / p
    let j := idx % p
    sumRange p fun d1 => sumRange p fun j1 =>
      coef u (d1 * p + j1) * coef v (((d + p - d1) % p) * p + (j + p - j1) % p)

def row (p a : Nat) : List Int :=
  (List.range (p * p)).map fun idx =>
    if idx % p == (a * (idx / p) * (idx / p)) % p then 1 else 0

def rpow (p a : Nat) : Nat → List Int
  | 0 => row p a
  | n + 1 => conv p (rpow p a n) (row p a)

/-- Constant over j means zero in Z[z] (since 1 + z + ... + z^(p-1) = 0). -/
def isZeroMod (p : Nat) (u : List Int) (d : Nat) : Bool :=
  (List.range p).all fun j => coef u (d * p + j) == coef u (d * p)

/-- K^t is a scalar iff every off-diagonal circulant entry vanishes in Z[z]. -/
def scalarQ (p : Nat) (u : List Int) : Bool :=
  (List.range p).all fun d => d == 0 || isZeroMod p u d

/-- Pattern for t = 1 .. p: scalar? -/
def pattern (p a : Nat) : List Bool :=
  (List.range p).map fun t => scalarQ p (rpow p a t)

theorem p3_a1 : pattern 3 1 = [false, false, true] := by decide
theorem p3_a2 : pattern 3 2 = [false, false, true] := by decide
theorem p5_a1 : pattern 5 1 = [false, false, false, false, true] := by decide
theorem p5_a2 : pattern 5 2 = [false, false, false, false, true] := by decide
theorem p5_a3 : pattern 5 3 = [false, false, false, false, true] := by decide
theorem p5_a4 : pattern 5 4 = [false, false, false, false, true] := by decide

#print axioms realign_iff
#print axioms mode_period
#print axioms all_modes_period
#print axioms least_period
#print axioms eigen_is_wave
#print axioms eigen_root
#print axioms wave_is_eigen
#print axioms p3_a1
#print axioms p5_a1
#print axioms p5_a4

theorem p7_a1 : pattern 7 1 = [false, false, false, false, false, false, true] := by decide
theorem p7_a3 : pattern 7 3 = [false, false, false, false, false, false, true] := by decide
theorem p7_a6 : pattern 7 6 = [false, false, false, false, false, false, true] := by decide
#print axioms p7_a3

/-! ## Part D: the excluded cases, bounded check (t = 1 .. 2p).
p | a gives K = J (all ones), J^t = p^(t-1) J; p = 2 gives K^t = 2^(t-1) K.
By hand neither is ever scalar; here kernel-checked only up to t = 2p. -/

def patternN (p a n : Nat) : List Bool :=
  (List.range n).map fun t => scalarQ p (rpow p a t)

theorem p3_a3_never : patternN 3 3 6 = List.replicate 6 false := by decide
theorem p5_a5_never : patternN 5 5 10 = List.replicate 10 false := by decide
theorem p2_a1_never : patternN 2 1 8 = List.replicate 8 false := by decide

#print axioms p3_a2
#print axioms p5_a2
#print axioms p5_a3
#print axioms p7_a1
#print axioms p7_a6
#print axioms coprime_of_not_dvd
#print axioms euclid
#print axioms p3_a3_never
#print axioms p5_a5_never
#print axioms p2_a1_never

end QuadraticCycle
