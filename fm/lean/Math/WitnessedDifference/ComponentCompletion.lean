/-!
# Component completion: dyadic square-root bisection

Lean-core statements for the finite parts of the derivation proposal DP-5
(`coda_wdp_derivations_20261006`) over cleared dyadic denominators (`Int` and `Nat`).
Zero `Classical.choice`, AuthorityEffect: None.
-/
namespace WitnessedDifference.ComponentCompletion

/-- Absolute value on `Int`. -/
def qabs (x : Int) : Int := if x < 0 then -x else x

/-- A dyadic bracket `[l / s, u / s]` represented by numerators `l, u : Int` and scale `s : Int`. -/
structure Bracket where
  l : Int
  u : Int
  s : Int
  deriving DecidableEq, Repr

/-- Twice the midpoint numerator (`l + u`, over denominator `2 * s`). -/
def Bracket.mid (b : Bracket) : Int := b.l + b.u

/-- The numerator width `u - l` over denominator `s`. -/
def Bracket.width (b : Bracket) : Int := b.u - b.l

/-- One dyadic bisection step for `√a`: lifts scale `s ↦ 2 * s` and bisects at `l + u`. -/
def step (a : Int) (b : Bracket) : Bracket :=
  if b.mid * b.mid ≤ a * (2 * b.s) * (2 * b.s) then
    ⟨b.mid, 2 * b.u, 2 * b.s⟩
  else
    ⟨2 * b.l, b.mid, 2 * b.s⟩

/-- `n` bisection steps. -/
def iter (a : Int) : Nat → Bracket → Bracket
  | 0, b => b
  | n + 1, b => step a (iter a n b)

/-- The cleared-denominator bracket invariant `0 ≤ l ≤ u` and `l² ≤ a s² ≤ u²`. -/
def Inv (a : Int) (b : Bracket) : Prop :=
  0 ≤ b.l ∧ b.l ≤ b.u ∧ b.l * b.l ≤ a * b.s * b.s ∧ a * b.s * b.s ≤ b.u * b.u

/-- The start bracket `(0, max 1 a)` at scale `s = 1`. -/
def start (a : Int) : Bracket := ⟨0, if a ≤ 1 then 1 else a, 1⟩

/-- DP-5: the invariant holds at the start for `a ≥ 0`. -/
theorem inv_start (a : Int) (ha : 0 ≤ a) : Inv a (start a) := by
  unfold Inv start
  dsimp
  split
  · refine ⟨by omega, by omega, by omega, by omega⟩
  · next h =>
    have ha1 : 0 ≤ a - 1 := by omega
    have hm : 0 ≤ a * (a - 1) := Int.mul_nonneg ha ha1
    rw [Int.mul_sub, Int.mul_one] at hm
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- DP-5: one step preserves the invariant. -/
theorem inv_step (a : Int) (b : Bracket) (h : Inv a b) : Inv a (step a b) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold step
  split
  · next hm =>
    unfold Inv Bracket.mid at *
    dsimp
    have h4 : a * (2 * b.s) * (2 * b.s) = 4 * (a * b.s * b.s) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]; rfl
    have h5 : 2 * b.u * (2 * b.u) = 4 * (b.u * b.u) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]; rfl
    refine ⟨by omega, by omega, hm, by omega⟩
  · next hm =>
    unfold Inv Bracket.mid at *
    dsimp
    have h4 : a * (2 * b.s) * (2 * b.s) = 4 * (a * b.s * b.s) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]; rfl
    have h5 : 2 * b.l * (2 * b.l) = 4 * (b.l * b.l) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]; rfl
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- DP-5: the invariant holds after any number of steps. -/
theorem inv_iter (a : Int) (b : Bracket) (h : Inv a b) (n : Nat) :
    Inv a (iter a n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact inv_step a _ ih

/-- DP-5: one step preserves the numerator width while doubling the scale `s`. -/
theorem width_step (a : Int) (b : Bracket) :
    (step a b).width = b.width ∧ (step a b).s = 2 * b.s := by
  unfold step
  split <;> (unfold Bracket.width Bracket.mid; dsimp; constructor <;> omega)

/-- DP-5: the new bracket lies inside the doubled old endpoints `[2 l, 2 u]`. -/
theorem step_nested (a : Int) (b : Bracket) (h : b.l ≤ b.u) :
    2 * b.l ≤ (step a b).l ∧ (step a b).u ≤ 2 * b.u := by
  unfold step
  split <;> (unfold Bracket.mid; dsimp; constructor <;> omega)

/-- DP-5: after `n` steps, the numerator width equals the initial numerator width. -/
theorem width_iter (a : Int) (b : Bracket) (n : Nat) :
    (iter a n b).width = b.width := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (step a (iter a n b)).width = b.width
    rw [(width_step a (iter a n b)).1, ih]

/-- DP-5: a nonnegative scaled root `r` of `a * s²` lies in every bracket satisfying the invariant. -/
theorem root_in_bracket (a r : Int) (b : Bracket) (h : Inv a b)
    (hr : 0 ≤ r) (hra : r * r = a * b.s * b.s) : b.l ≤ r ∧ r ≤ b.u := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  constructor
  · if hle : b.l ≤ r then
      exact hle
    else
      have hpos1 : 0 < b.l - r := by omega
      have hpos2 : 0 < b.l + r := by omega
      have hmul : 0 < (b.l - r) * (b.l + r) := Int.mul_pos hpos1 hpos2
      have hexp : (b.l - r) * (b.l + r) = b.l * b.l - r * r := by
        simp only [Int.sub_mul, Int.mul_add, Int.mul_comm r b.l]
        omega
      omega
  · if hle : r ≤ b.u then
      exact hle
    else
      have hpos1 : 0 < r - b.u := by omega
      have hpos2 : 0 < r + b.u := by omega
      have hmul : 0 < (r - b.u) * (r + b.u) := Int.mul_pos hpos1 hpos2
      have hexp : (r - b.u) * (r + b.u) = r * r - b.u * b.u := by
        simp only [Int.sub_mul, Int.mul_add, Int.mul_comm b.u r]
        omega
      omega

/-- DP-5: the doubled point `2 * x` is within `b.width` of `b.mid = b.l + b.u`. -/
theorem mid_close (b : Bracket) (x : Int) (hl : b.l ≤ x) (hu : x ≤ b.u) :
    qabs (2 * x - b.mid) ≤ b.width := by
  unfold qabs Bracket.mid Bracket.width
  split <;> omega

/-- DP-5 control: dropping `0 ≤ l`, the bracket `[-1,-1]` satisfies
`l² ≤ 1 ≤ u²` but does not contain the root `1`. -/
theorem negative_endpoint_control :
    (-1 : Int) * -1 ≤ 1 ∧ (1 : Int) ≤ -1 * -1 ∧ ¬ ((1 : Int) ≤ -1) := by
  decide

/-- The step outcome when the midpoint square is at most `a * (2 * s)²`. -/
theorem step_of_le (a : Int) (b : Bracket) (h : b.mid * b.mid ≤ a * (2 * b.s) * (2 * b.s)) :
    step a b = ⟨b.mid, 2 * b.u, 2 * b.s⟩ := by
  unfold step; rw [if_pos h]

/-- The step outcome when the midpoint square exceeds `a * (2 * s)²`. -/
theorem step_of_gt (a : Int) (b : Bracket) (h : ¬ b.mid * b.mid ≤ a * (2 * b.s) * (2 * b.s)) :
    step a b = ⟨2 * b.l, b.mid, 2 * b.s⟩ := by
  unfold step; rw [if_neg h]

/-- Bracket equality from endpoint equalities. -/
theorem bracket_eq {b : Bracket} {l u s : Int} (hl : b.l = l) (hu : b.u = u) (hs : b.s = s) :
    b = ⟨l, u, s⟩ := by
  cases b; subst hl; subst hu; subst hs; rfl

/-- DP-5: the `a = 2` dyadic table, row by row. -/
theorem table_row1 : step 2 ⟨0, 2, 1⟩ = ⟨2, 4, 2⟩ := by decide
theorem table_row2 : step 2 ⟨2, 4, 2⟩ = ⟨4, 6, 4⟩ := by decide
theorem table_row3 : step 2 ⟨4, 6, 4⟩ = ⟨10, 12, 8⟩ := by decide
theorem table_row4 : step 2 ⟨10, 12, 8⟩ = ⟨22, 24, 16⟩ := by decide
theorem table_row5 : step 2 ⟨22, 24, 16⟩ = ⟨44, 46, 32⟩ := by decide
theorem table_row6 : step 2 ⟨44, 46, 32⟩ = ⟨90, 92, 64⟩ := by decide

/-- DP-5: the six-step iterate from the start `(0, 2, 1)` reaches `(90/64, 92/64) = (45/32, 23/16)`
    with next midpoint numerator `90 + 92 = 182` (`182 / 128 = 91 / 64`). -/
theorem table_iter6 : iter 2 6 ⟨0, 2, 1⟩ = ⟨90, 92, 64⟩ ∧
    (Bracket.mk 90 92 64).mid = 182 := by
  decide

/-- The start bracket for `a = 2` is `(0, 2, 1)`. -/
theorem start_two : start 2 = ⟨0, 2, 1⟩ := by decide

theorem sq_mod_two (n : Nat) : n * n % 2 = n % 2 := by
  rw [Nat.mul_mod]
  have : n % 2 < 2 := Nat.mod_lt _ (by decide)
  match n % 2, this with
  | 0, _ => rfl
  | 1, _ => rfl

/-- DP-5: Nat descent, `n² = 2d²` forces `n = d = 0`. -/
theorem nat_sq_two_descent : ∀ n d : Nat, n * n = 2 * (d * d) → n = 0 ∧ d = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro d h
    if hn : n = 0 then
      subst hn
      have hd : d * d = 0 := by omega
      exact ⟨rfl, by rcases Nat.mul_eq_zero.mp hd with h | h <;> exact h⟩
    else
      have he : n % 2 = 0 := by
        have := sq_mod_two n
        omega
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      have h2 : d * d = 2 * (k * k) := by
        have : 2 * (d * d) = 2 * (2 * (k * k)) := by
          rw [← h]
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        omega
      have hd : d % 2 = 0 := by
        have := sq_mod_two d
        omega
      obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j := ⟨d / 2, by omega⟩
      have h3 : k * k = 2 * (j * j) := by
        have : 2 * (k * k) = 2 * (2 * (j * j)) := by
          rw [← h2]
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        omega
      have hlt : k < 2 * k := by omega
      obtain ⟨hk, hj⟩ := ih k hlt j h3
      exact ⟨by omega, by omega⟩

/-- DP-5: no nonzero fraction `n / d` squares to `2`. -/
theorem no_rational_sqrt_two (n d : Nat) (hd : d ≠ 0) : n * n ≠ 2 * (d * d) := by
  intro h
  exact hd (nat_sq_two_descent n d h).2

end WitnessedDifference.ComponentCompletion
