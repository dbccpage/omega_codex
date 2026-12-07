/-!
# Which separable readouts keep weight under two-sector mixing on Gaussian integers (DER-12301)

Milestone 3 (L1 to L2). DER-12300 pinned a small class (two integer sectors, power charts) and
found the equal-weight square. This module drops the power-chart class. A state is a pair
`(a, b)` of Gaussian integers, each written `(m, n)` for `m + n i`; a readout is any separable
`R(a, b) = u a + v b` with `u, v` integer valued, nonnegative and zero at zero; mixing is
`(a, b) ↦ (a + b, a - b)`; weight keeping at the rational scale `p / q` (`q > 0`) is
`q · R(M s) = p · R(s)` for every state.

Results (core only, no imports, axioms within `propext` and `Quot.sound`):

* `four_axis_scale_two`: a nonzero keeping readout has scale 2 (`p = 2 q`); then `u = v`
  (`sectors_equal`), the common sector function is even (`sector_even`) and satisfies the
  parallelogram law (`keeping_gives_parallelogram`).
* `parallelogram_quadratic`: every parallelogram function zero at zero is the quadratic form
  `A m² + D m n + C n²` with `A = f(1,0)`, `C = f(0,1)`, `D = f(1,1) − A − C`, by
  second-difference recurrences (`second_difference_affine`); conversely every such form
  keeps weight (`quadratic_keeps`).
* `nonneg_iff_psd`: the form is nonnegative on every integer point iff `A ≥ 0`, `C ≥ 0`,
  `D² ≤ 4 A C` (the integer reading of `B² ≤ A C` with `D = 2B`).
* `classification`: the two families, zero readout (any scale) or scale 2 with `u = v` a
  positive semidefinite integer form.
* `anisotropic_keeps`: `m² + 2 n²` keeps weight and is no multiple of `|z|²`
  (`anisotropic_not_norm`), so mixing does not force the square of the modulus.
* `quarter_turn_iff`: a form is invariant under `z ↦ i z` iff `A = C` and `D = 0`, i.e.
  iff it is `A |z|²`. Quarter-turn invariance is a separate term.
* `no_finite_test_suffices`: for every finite list of test states there is a nonnegative
  readout that passes them all at scale 2 and fails at another state.
* `s17_passes`, `s17_no_global_extension`: seventeen tests accept local data
  `(A, C, D₊, D₋) = (1, 0, 2, 0)` that no nonnegative global solution extends.

Integer values only; the rational-valued statement of the source result is not mechanised
here (the Rust replay checks rational forms after clearing denominators).
-/

namespace WitnessedDifference.MixingClassification

/-- A Gaussian integer `m + n i` as the pair `(m, n)`. -/
abbrev P := Int × Int

def padd (x y : P) : P := (x.1 + y.1, x.2 + y.2)
def psub (x y : P) : P := (x.1 - y.1, x.2 - y.2)
def pneg (x : P) : P := (-x.1, -x.2)
/-- Quarter turn `z ↦ i z`. -/
def rot (x : P) : P := (-x.2, x.1)
/-- Squared modulus `|z|²`. -/
def norm (x : P) : Int := x.1 * x.1 + x.2 * x.2

/-- Weight keeping at the rational scale `p / q` under `(a, b) ↦ (a + b, a - b)`, at one state. -/
def KeepsAt (u v : P → Int) (p q : Int) (a b : P) : Prop :=
  q * (u (padd a b) + v (psub a b)) = p * (u a + v b)

/-- Weight keeping at every state. -/
def Keeps (u v : P → Int) (p q : Int) : Prop := ∀ a b : P, KeepsAt u v p q a b

/-- The parallelogram law of one sector function. -/
def Parallelogram (f : P → Int) : Prop :=
  ∀ a b : P, f (padd a b) + f (psub a b) = 2 * (f a + f b)

/-- The integer quadratic form `A m² + D m n + C n²` (`D = 2B`). -/
def qf (A D C : Int) (z : P) : Int := A * (z.1 * z.1) + D * (z.1 * z.2) + C * (z.2 * z.2)

/-! ## A small ring normaliser for `Int` (core only) -/

theorem two_mul_add (x : Int) : 2 * x = x + x := by omega
theorem four_mul_add (x : Int) : 4 * x = x + x + x + x := by omega

/-- Expand, put products in one order, then close by linear arithmetic. -/
macro "int_ring" : tactic => `(tactic| (simp only [two_mul_add, four_mul_add, Int.add_mul, Int.mul_add,
  Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_one, Int.one_mul, Int.mul_zero,
  Int.zero_mul] <;> ac_nf <;> omega))

/-! ## Small point identities -/

theorem padd_zero (x : P) : padd x (0, 0) = x := by cases x; simp [padd]
theorem psub_zero (x : P) : psub x (0, 0) = x := by cases x; simp [psub]
theorem zero_padd (x : P) : padd (0, 0) x = x := by cases x; simp [padd]
theorem zero_psub (x : P) : psub (0, 0) x = pneg x := by cases x; simp [psub, pneg]
theorem pneg_pneg (x : P) : pneg (pneg x) = x := by cases x; simp [pneg]

/-! ## Four axial states force scale 2 and one sector function -/

theorem axis_equations (u v : P → Int) (p q : Int) (hu0 : u (0, 0) = 0) (hv0 : v (0, 0) = 0)
    (h : Keeps u v p q) (x : P) :
    q * (u x + v x) = p * u x ∧
    q * (u x + v (pneg x)) = p * v x ∧
    q * (u (pneg x) + v (pneg x)) = p * u (pneg x) ∧
    q * (u (pneg x) + v x) = p * v (pneg x) := by
  have e1 := h x (0, 0)
  have e2 := h (0, 0) x
  have e3 := h (pneg x) (0, 0)
  have e4 := h (0, 0) (pneg x)
  unfold KeepsAt at e1 e2 e3 e4
  rw [padd_zero, psub_zero, hv0, Int.add_zero] at e1 e3
  rw [zero_padd, zero_psub, hu0, Int.zero_add] at e2 e4
  rw [pneg_pneg] at e4
  exact ⟨e1, e2, e3, e4⟩

/-- **Four-axis lemma.** A nonnegative, zero-normalised readout that keeps weight and is nonzero
somewhere has scale 2: `p = 2 q`. -/
theorem four_axis_scale_two (u v : P → Int) (p q : Int) (hu0 : u (0, 0) = 0)
    (hv0 : v (0, 0) = 0) (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) (h : Keeps u v p q)
    (x : P) (hx : 0 < u x + v x) : p = 2 * q := by
  have ⟨e1, e2, e3, e4⟩ := axis_equations u v p q hu0 hv0 h x
  have hT : 0 < u x + v x + u (pneg x) + v (pneg x) := by
    have := hu (pneg x); have := hv (pneg x); omega
  have hsum : (p - 2 * q) * (u x + v x + u (pneg x) + v (pneg x)) = 0 := by
    simp only [Int.sub_mul, Int.mul_add] at *
    rw [Int.mul_assoc 2 q, Int.mul_assoc 2 q, Int.mul_assoc 2 q, Int.mul_assoc 2 q]
    omega
  rcases Int.mul_eq_zero.mp hsum with h0 | h0
  · omega
  · omega

/-- At scale 2 (`p = 2 q`, `q > 0`) the two sector functions agree. -/
theorem sectors_equal (u v : P → Int) (q : Int) (hq : 0 < q) (hu0 : u (0, 0) = 0)
    (hv0 : v (0, 0) = 0) (h : Keeps u v (2 * q) q) : ∀ x, v x = u x := by
  intro x
  have ⟨e1, _, _, _⟩ := axis_equations u v (2 * q) q hu0 hv0 h x
  have : q * (u x + v x) = q * (u x + u x) := by
    rw [e1, Int.mul_comm 2 q, Int.mul_assoc]; congr 1; omega
  have := Int.eq_of_mul_eq_mul_left (by omega) this
  omega

/-- At scale 2 the common sector function is even. -/
theorem sector_even (f : P → Int) (q : Int) (hq : 0 < q) (h0 : f (0, 0) = 0)
    (h : Keeps f f (2 * q) q) : ∀ x, f (pneg x) = f x := by
  intro x
  have ⟨_, e2, _, _⟩ := axis_equations f f (2 * q) q h0 h0 h x
  have : q * (f x + f (pneg x)) = q * (f x + f x) := by
    rw [e2, Int.mul_comm 2 q, Int.mul_assoc]; congr 1; omega
  have := Int.eq_of_mul_eq_mul_left (by omega) this
  omega

/-- At scale 2 the common sector function satisfies the parallelogram law. -/
theorem keeping_gives_parallelogram (f : P → Int) (q : Int) (hq : 0 < q)
    (h : Keeps f f (2 * q) q) : Parallelogram f := by
  intro a b
  have e := h a b
  unfold KeepsAt at e
  rw [Int.mul_comm 2 q, Int.mul_assoc] at e
  exact Int.eq_of_mul_eq_mul_left (by omega) e

/-- Conversely, the parallelogram law is weight keeping at scale 2. -/
theorem parallelogram_keeps (f : P → Int) (hf : Parallelogram f) : Keeps f f 2 1 := by
  intro a b
  unfold KeepsAt
  rw [Int.one_mul]
  exact hf a b

/-! ## Second differences -/

/-- A sequence with zero second difference and two zero values vanishes. -/
theorem second_difference_zero (g : Int → Int) (hg : ∀ k, g (k + 1) + g (k - 1) = 2 * g k)
    (g0 : g 0 = 0) (g1 : g 1 = 0) : ∀ k, g k = 0 := by
  have up : ∀ n : Nat, g n = 0 ∧ g ((n : Int) + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨g0, by simpa using g1⟩
    | succ n ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have e := hg ((n : Int) + 1)
      have s : (n : Int) + 1 - 1 = n := by omega
      rw [s, ih.1, ih.2] at e
      have : ((n + 1 : Nat) : Int) + 1 = (n : Int) + 1 + 1 := by omega
      rw [this]; omega
  have down : ∀ n : Nat, g (-(n : Int)) = 0 ∧ g (-(n : Int) + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using g0, by simpa using g1⟩
    | succ n ih =>
      have e := hg (-(n : Int))
      rw [ih.1, ih.2] at e
      have s : -((n + 1 : Nat) : Int) = -(n : Int) - 1 := by omega
      have s2 : -(n : Int) - 1 + 1 = -(n : Int) := by omega
      rw [s, s2]
      exact ⟨by omega, ih.1⟩
  intro k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact (up n).1
  · exact (down n).1

/-- The model sequence `h0 + k E + A k²` has second difference `2 A`. -/
theorem model_second_difference (h0 E A k : Int) :
    (h0 + (k + 1) * E + A * ((k + 1) * (k + 1))) + (h0 + (k - 1) * E + A * ((k - 1) * (k - 1)))
      = 2 * (h0 + k * E + A * (k * k)) + 2 * A := by
  int_ring

/-- **Second-difference recurrence.** A sequence with constant second difference `2 A` is
`h 0 + k (h 1 − h 0 − A) + A k²`. -/
theorem second_difference_affine (h : Int → Int) (A : Int)
    (hk : ∀ k, h (k + 1) + h (k - 1) = 2 * h k + 2 * A) :
    ∀ k, h k = h 0 + k * (h 1 - h 0 - A) + A * (k * k) := by
  let e : Int → Int := fun k => h 0 + k * (h 1 - h 0 - A) + A * (k * k)
  have hz := second_difference_zero (fun k => h k - e k) (by
    intro k
    have m := model_second_difference (h 0) (h 1 - h 0 - A) A k
    have := hk k
    simp only [e]
    omega) (by simp [e]) (by simp only [e]; simp only [Int.one_mul, Int.mul_one]; omega)
  intro k
  have := hz k
  simp only [e] at this
  omega

/-! ## Parallelogram functions are quadratic forms -/

theorem quad_rearrange (A C E F1 m n : Int) (hF : F1 = A + n * E + C * (n * n)) :
    C * (n * n) + m * (F1 - C * (n * n) - A) + A * (m * m)
      = A * (m * m) + E * (m * n) + C * (n * n) := by
  subst hF
  int_ring

/-- **Parallelogram ⇒ quadratic form.** -/
theorem parallelogram_quadratic (f : P → Int) (h0 : f (0, 0) = 0) (hf : Parallelogram f) :
    ∀ z, f z = qf (f (1, 0)) (f (1, 1) - f (1, 0) - f (0, 1)) (f (0, 1)) z := by
  -- imaginary axis
  have imag : ∀ n, f (0, n) = f (0, 1) * (n * n) := by
    have r := second_difference_affine (fun n => f (0, n)) (f (0, 1)) (by
      intro n
      have e := hf (0, n) (0, 1)
      simp only [padd, psub, Int.add_zero, Int.sub_zero] at e
      try dsimp only
      omega)
    intro n
    have := r n
    rw [this, h0]
    int_ring
  -- each horizontal line
  have horiz : ∀ m n, f (m, n) = f (0, n) + m * (f (1, n) - f (0, n) - f (1, 0)) + f (1, 0) * (m * m) := by
    intro m n
    have r := second_difference_affine (fun m => f (m, n)) (f (1, 0)) (by
      intro m
      have e := hf (m, n) (1, 0)
      simp only [padd, psub, Int.add_zero, Int.sub_zero] at e
      try dsimp only
      omega)
    exact r m
  -- the line through 1
  have one : ∀ n, f (1, n) = f (1, 0) + n * (f (1, 1) - f (1, 0) - f (0, 1)) + f (0, 1) * (n * n) := by
    have r := second_difference_affine (fun n => f (1, n)) (f (0, 1)) (by
      intro n
      have e := hf (1, n) (0, 1)
      simp only [padd, psub, Int.add_zero, Int.sub_zero] at e
      try dsimp only
      omega)
    intro n
    exact r n
  intro ⟨m, n⟩
  rw [horiz m n, imag n]
  unfold qf
  exact quad_rearrange (f (1, 0)) (f (0, 1)) _ (f (1, n)) m n (one n)

/-- Every quadratic form satisfies the parallelogram law. -/
theorem quadratic_parallelogram (A D C : Int) : Parallelogram (qf A D C) := by
  intro ⟨m, n⟩ ⟨r, s⟩
  simp only [qf, padd, psub]
  int_ring

/-- Every quadratic form keeps weight at scale 2. -/
theorem quadratic_keeps (A D C : Int) : Keeps (qf A D C) (qf A D C) 2 1 :=
  parallelogram_keeps _ (quadratic_parallelogram A D C)

theorem qf_zero (A D C : Int) : qf A D C (0, 0) = 0 := by simp [qf]

/-! ## Nonnegativity is positive semidefiniteness -/

theorem witness_value (A D C : Int) :
    qf A D C (-D, 2 * A) = A * (4 * A * C - D * D) := by
  simp only [qf]
  int_ring

theorem complete_square (A D C m n : Int) :
    4 * A * qf A D C (m, n) = (2 * A * m + D * n) * (2 * A * m + D * n) + (4 * A * C - D * D) * (n * n) := by
  simp only [qf]
  int_ring

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
  · rw [h]; decide
  · exact Int.le_of_lt (Int.mul_pos h h)

/-- **Nonnegativity criterion.** `A m² + D m n + C n² ≥ 0` at every integer point iff
`A ≥ 0`, `C ≥ 0` and `D² ≤ 4 A C`. -/
theorem nonneg_iff_psd (A D C : Int) :
    (∀ z, 0 ≤ qf A D C z) ↔ 0 ≤ A ∧ 0 ≤ C ∧ D * D ≤ 4 * A * C := by
  constructor
  · intro h
    have hA : 0 ≤ A := by have := h (1, 0); simp [qf] at this; exact this
    have hC : 0 ≤ C := by have := h (0, 1); simp [qf] at this; exact this
    refine ⟨hA, hC, ?_⟩
    rcases Int.lt_or_eq_of_le hA with hA | hA
    · have w := h (-D, 2 * A)
      rw [witness_value] at w
      have : 0 ≤ 4 * A * C - D * D := by
        rcases Int.lt_or_le (4 * A * C - D * D) 0 with hn | hn
        · exact absurd w (Int.not_le.mpr (Int.mul_neg_of_pos_of_neg hA hn))
        · exact hn
      omega
    · subst hA
      -- with A = 0 the form at (-D (C+1), 1) is -D² (C+1) + C
      have w := h (-(D * (C + 1)), 1)
      simp only [qf, Int.zero_mul, Int.zero_add, Int.mul_one] at w
      have hDD := sq_nonneg_int D
      rcases Int.lt_or_eq_of_le hDD with hp | hz
      · have key : 0 ≤ (D * D - 1) * (C + 1) := Int.mul_nonneg (by omega) (by omega)
        have e : D * -(D * (C + 1)) + C = -((D * D - 1) * (C + 1)) - 1 := by
          simp only [Int.mul_neg, Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_assoc]
          omega
        omega
      · simp; omega
  · intro ⟨hA, hC, hD⟩ ⟨m, n⟩
    rcases Int.lt_or_eq_of_le hA with hA | hA
    · have e := complete_square A D C m n
      have s1 := sq_nonneg_int (2 * A * m + D * n)
      have s2 : 0 ≤ (4 * A * C - D * D) * (n * n) := Int.mul_nonneg (by omega) (sq_nonneg_int n)
      rcases Int.lt_or_le (qf A D C (m, n)) 0 with hn | hn
      · have : 4 * A * qf A D C (m, n) < 0 := Int.mul_neg_of_pos_of_neg (by omega) hn
        omega
      · exact hn
    · subst hA
      have hD0 : D * D = 0 := by have := sq_nonneg_int D; omega
      have : D = 0 := by rcases Int.mul_eq_zero.mp hD0 with h | h <;> exact h
      subst this
      simp only [qf, Int.zero_mul, Int.zero_add]
      exact Int.mul_nonneg hC (sq_nonneg_int n)

/-! ## The classification -/

/-- Pointwise: a keeping readout has equal sectors, without fixing the scale first. -/
theorem sectors_equal_any_scale (u v : P → Int) (p q : Int) (hq : 0 < q) (hu0 : u (0, 0) = 0)
    (hv0 : v (0, 0) = 0) (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) (h : Keeps u v p q) :
    ∀ x, v x = u x := by
  intro x
  rcases Int.lt_or_eq_of_le (Int.add_nonneg (hu x) (hv x)) with hx | hx
  · have hp := four_axis_scale_two u v p q hu0 hv0 hu hv h x hx
    subst hp
    exact sectors_equal u v q hq hu0 hv0 h x
  · have := hu x; have := hv x; omega

/-- Pointwise: a keeping sector function satisfies the parallelogram law at every scale. -/
theorem parallelogram_any_scale (f : P → Int) (p q : Int) (hq : 0 < q) (h0 : f (0, 0) = 0)
    (hf : ∀ z, 0 ≤ f z) (h : Keeps f f p q) : Parallelogram f := by
  intro a b
  rcases Int.lt_or_eq_of_le (Int.add_nonneg (hf a) (hf b)) with hx | hx
  · rcases Int.lt_or_eq_of_le (hf a) with ha | ha
    · have hp := four_axis_scale_two f f p q h0 h0 hf hf h a (by have := hf a; omega)
      subst hp
      exact keeping_gives_parallelogram f q hq h a b
    · have hp := four_axis_scale_two f f p q h0 h0 hf hf h b (by have := hf b; omega)
      subst hp
      exact keeping_gives_parallelogram f q hq h a b
  · have e := h a b
    unfold KeepsAt at e
    rw [← hx, Int.mul_zero] at e
    have h1 := hf (padd a b); have h2 := hf (psub a b)
    have : f (padd a b) + f (psub a b) = 0 := by
      rcases Int.lt_or_eq_of_le (Int.add_nonneg h1 h2) with hp | hp
      · exact absurd e (Int.ne_of_gt (Int.mul_pos hq hp))
      · exact hp.symm
    omega

/-- **Classification.** A nonnegative, zero-normalised separable readout keeps weight at scale
`p / q` (`q > 0`) under mixing iff `u = v` is a positive semidefinite integer quadratic form
`A m² + D m n + C n²` and either the scale is 2 (`p = 2 q`) or the form is zero. -/
theorem classification (u v : P → Int) (p q : Int) (hq : 0 < q) (hu0 : u (0, 0) = 0)
    (hv0 : v (0, 0) = 0) (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) :
    Keeps u v p q ↔
      ∃ A D C : Int, 0 ≤ A ∧ 0 ≤ C ∧ D * D ≤ 4 * A * C ∧
        (∀ z, u z = qf A D C z) ∧ (∀ z, v z = qf A D C z) ∧
        (p = 2 * q ∨ (A = 0 ∧ D = 0 ∧ C = 0)) := by
  constructor
  · intro h
    have hvu := sectors_equal_any_scale u v p q hq hu0 hv0 hu hv h
    have hfun : v = u := funext hvu
    subst hfun
    have hpar := parallelogram_any_scale v p q hq hv0 hv h
    have hquad := parallelogram_quadratic v hv0 hpar
    have hpsd := (nonneg_iff_psd (v (1, 0)) (v (1, 1) - v (1, 0) - v (0, 1)) (v (0, 1))).mp
      (fun z => by rw [← hquad z]; exact hv z)
    refine ⟨_, _, _, hpsd.1, hpsd.2.1, hpsd.2.2, hquad, hquad, ?_⟩
    rcases Int.lt_or_eq_of_le hpsd.1 with hA | hA
    · left; exact four_axis_scale_two v v p q hv0 hv0 hv hv h (1, 0) (by omega)
    · rcases Int.lt_or_eq_of_le hpsd.2.1 with hC | hC
      · left; exact four_axis_scale_two v v p q hv0 hv0 hv hv h (0, 1) (by omega)
      · right
        have hD := hpsd.2.2
        have e4 : 4 * v (1, 0) * v (0, 1) = 0 := by rw [← hA]; simp only [Int.mul_zero, Int.zero_mul]
        have hDD := sq_nonneg_int (v (1, 1) - v (1, 0) - v (0, 1))
        have h0 : (v (1, 1) - v (1, 0) - v (0, 1)) * (v (1, 1) - v (1, 0) - v (0, 1)) = 0 := by
          omega
        exact ⟨hA.symm, (Int.mul_eq_zero.mp h0).elim id id, hC.symm⟩
  · intro ⟨A, D, C, _, _, _, hU, hV, hcase⟩
    have hU' : u = qf A D C := funext hU
    have hV' : v = qf A D C := funext hV
    subst hU'; subst hV'
    rcases hcase with hp | ⟨hA, hD, hC⟩
    · subst hp
      intro a b
      have e := quadratic_parallelogram A D C a b
      unfold KeepsAt
      rw [e, Int.mul_comm 2 q, Int.mul_assoc]
    · subst hA; subst hD; subst hC
      intro a b
      unfold KeepsAt
      simp [qf]

/-- The zero readout keeps weight at every scale. -/
theorem zero_keeps (p q : Int) : Keeps (fun _ => 0) (fun _ => 0) p q := by
  intro a b; unfold KeepsAt; simp

/-- A nonzero keeping readout has scale 2. -/
theorem nonzero_forces_scale_two (u v : P → Int) (p q : Int) (hu0 : u (0, 0) = 0)
    (hv0 : v (0, 0) = 0) (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) (h : Keeps u v p q)
    (hne : ∃ x, 0 < u x + v x) : p = 2 * q :=
  let ⟨x, hx⟩ := hne
  four_axis_scale_two u v p q hu0 hv0 hu hv h x hx

/-! ## The square of the modulus is not forced -/

/-- `m² + 2 n²` keeps weight under mixing. -/
theorem anisotropic_keeps : Keeps (qf 1 0 2) (qf 1 0 2) 2 1 := quadratic_keeps 1 0 2

/-- `m² + 2 n²` is no multiple of `|z|²`. -/
theorem anisotropic_not_norm : ¬ ∃ w : Int, ∀ z, qf 1 0 2 z = w * norm z := by
  intro ⟨w, hw⟩
  have h1 := hw (1, 0)
  have h2 := hw (0, 1)
  simp [qf, norm] at h1 h2
  omega

/-- A form is `A |z|²` exactly when `A = C` and `D = 0`. -/
theorem qf_norm (w : Int) (z : P) : qf w 0 w z = w * norm z := by
  simp only [qf, norm, Int.zero_mul, Int.add_zero, Int.mul_add]

/-- **Quarter-turn term.** A quadratic form is invariant under `z ↦ i z` iff `A = C` and
`D = 0`, i.e. iff it is `A |z|²`. -/
theorem quarter_turn_iff (A D C : Int) :
    (∀ z, qf A D C (rot z) = qf A D C z) ↔ A = C ∧ D = 0 := by
  constructor
  · intro h
    have h1 := h (1, 0)
    have h2 := h (1, 1)
    simp only [qf, rot, Int.neg_zero, Int.mul_zero, Int.mul_one,
      Int.add_zero, Int.zero_add, Int.mul_neg, Int.neg_neg] at h1 h2
    exact ⟨by omega, by omega⟩
  · intro ⟨hAC, hD⟩ ⟨m, n⟩
    subst hAC; subst hD
    simp only [qf, rot, Int.zero_mul, Int.add_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

/-! ## No finite test set suffices -/

/-- A bound on the first coordinates of the `u`-arguments of a test list. -/
def bound : List (P × P) → Nat
  | [] => 0
  | s :: S => s.1.1.natAbs + (padd s.1 s.2).1.natAbs + bound S

theorem bound_mem (S : List (P × P)) (s : P × P) (hs : s ∈ S) :
    s.1.1.natAbs ≤ bound S ∧ (padd s.1 s.2).1.natAbs ≤ bound S := by
  induction S with
  | nil => cases hs
  | cons t S ih =>
    simp only [bound]
    rcases List.mem_cons.mp hs with h | h
    · subst h; exact ⟨by omega, by omega⟩
    · have := ih h; exact ⟨by omega, by omega⟩

/-- The untested point. -/
def zstar (S : List (P × P)) : P := ((bound S : Int) + 1, 0)

theorem zstar_ne (S : List (P × P)) (x : P) (hx : x.1.natAbs ≤ bound S) : x ≠ zstar S := by
  intro h
  rw [h] at hx
  simp only [zstar] at hx
  omega

/-- The perturbed readout: `|z|²` plus one unit at the untested point. -/
def uPert (S : List (P × P)) (z : P) : Int := norm z + (if z = zstar S then 1 else 0)

theorem norm_keeps : Keeps norm norm 2 1 := by
  have h := quadratic_keeps 1 0 1
  intro a b
  have e := h a b
  unfold KeepsAt at *
  rw [qf_norm, qf_norm, qf_norm, qf_norm] at e
  simpa using e

/-- **No finite test set suffices.** For every finite list of test states there is a
nonnegative, zero-normalised separable readout that keeps weight at scale 2 on every listed
state and fails at another. -/
theorem no_finite_test_suffices (S : List (P × P)) :
    ∃ u v : P → Int, u (0, 0) = 0 ∧ v (0, 0) = 0 ∧ (∀ z, 0 ≤ u z) ∧ (∀ z, 0 ≤ v z) ∧
      (∀ s ∈ S, KeepsAt u v 2 1 s.1 s.2) ∧ ∃ a b, ¬ KeepsAt u v 2 1 a b := by
  refine ⟨uPert S, norm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((0 : Int), (0 : Int)) ≠ zstar S := zstar_ne S _ (by simp)
    simp [uPert, norm, this]
  · simp [norm]
  · intro z
    have := sq_nonneg_int z.1; have := sq_nonneg_int z.2
    unfold uPert norm; split <;> omega
  · intro z; have := sq_nonneg_int z.1; have := sq_nonneg_int z.2; unfold norm; omega
  · intro s hs
    have ⟨b1, b2⟩ := bound_mem S s hs
    have n1 := zstar_ne S s.1 b1
    have n2 := zstar_ne S (padd s.1 s.2) b2
    have e := norm_keeps s.1 s.2
    unfold KeepsAt at *
    simp only [uPert, n1, n2, if_false, Int.add_zero]
    exact e
  · refine ⟨zstar S, (0, 0), ?_⟩
    unfold KeepsAt
    rw [padd_zero, psub_zero]
    simp only [uPert, if_true]
    simp [norm]
    omega

/-! ## Seventeen tests that accept data with no global extension -/

/-- `E(x)`: the four axial states of `x`. -/
def axial (x : P) : List (P × P) := [(x, (0, 0)), ((0, 0), x), (pneg x, (0, 0)), ((0, 0), pneg x)]

def S17 : List (P × P) :=
  axial (1, 0) ++ axial (0, 1) ++ axial (1, 1) ++ axial (1, -1) ++ [((1, 0), (0, 1))]

/-- Local data `(A, C, D₊, D₋) = (1, 0, 2, 0)` on the signed points, zero elsewhere. -/
def qloc (z : P) : Int :=
  if z = (1, 0) ∨ z = (-1, 0) then 1 else if z = (1, 1) ∨ z = (-1, -1) then 2 else 0

theorem s17_length : S17.length = 17 := by decide

theorem s17_passes : ∀ s ∈ S17, KeepsAt qloc qloc 2 1 s.1 s.2 := by
  unfold KeepsAt; decide

/-- The zero extension fails at the untested state `(1, 1)`. -/
theorem s17_zero_extension_fails : ¬ KeepsAt qloc qloc 2 1 (1, 0) (1, 0) := by
  unfold KeepsAt; decide

/-- Any parallelogram function with these four values takes `-1` at `1 - 2i`: no nonnegative
global solution extends the accepted data. -/
theorem s17_no_global_extension (f : P → Int) (h0 : f (0, 0) = 0) (hf : Parallelogram f)
    (hA : f (1, 0) = 1) (hC : f (0, 1) = 0) (hDp : f (1, 1) = 2) :
    f (1, -2) = -1 := by
  rw [parallelogram_quadratic f h0 hf (1, -2), hA, hC, hDp]
  decide

theorem s17_not_nonneg (f : P → Int) (h0 : f (0, 0) = 0) (hf : Parallelogram f)
    (hA : f (1, 0) = 1) (hC : f (0, 1) = 0) (hDp : f (1, 1) = 2) : ¬ ∀ z, 0 ≤ f z := by
  intro h
  have := h (1, -2)
  rw [s17_no_global_extension f h0 hf hA hC hDp] at this
  omega



end WitnessedDifference.MixingClassification
