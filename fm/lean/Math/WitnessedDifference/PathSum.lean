import WitnessedDifference.PathAction

/-!
The path sum on the finite paths of Succession (TFQ-0550), and its composition law
(DER-344). The amplitude with fixed ends is the sum, over the paths between them, of the
path weights; cutting at one middle configuration and summing over it is exact.

Supplied, not derived: that amplitudes of different paths add (the `add` of the carrier),
the listed set of configurations, and the one-step amplitude. Nothing here picks a root of
unity beyond the sign; the fixtures are over the integers.
-/

namespace WitnessedDifference.PathSum

open WitnessedDifference WitnessedDifference.FinitePath WitnessedDifference.PathAction

universe u g

/-- A carrier in which phases multiply and amplitudes add. Supplied. -/
structure AmpCarrier (A : Type g) extends PhaseCarrier A where
  zero : A
  add : A → A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero

variable {V : Type u} {A : Type g} (C : AmpCarrier A)

/-- The sum of `f` over a listed set of configurations. -/
def sum {X : Type _} (xs : List X) (f : X → A) : A :=
  match xs with
  | [] => C.zero
  | x :: rest => C.add (f x) (sum rest f)

theorem sum_congr {X : Type _} (xs : List X) (f h : X → A) (e : ∀ x, f x = h x) :
    sum C xs f = sum C xs h := by
  induction xs with
  | nil => rfl
  | cons x r ih => simp only [sum]; rw [ih, e]

theorem sum_append {X : Type _} (xs ys : List X) (f : X → A) :
    sum C (xs ++ ys) f = C.add (sum C xs f) (sum C ys f) := by
  induction xs with
  | nil => simp only [List.nil_append, sum]; rw [C.zero_add]
  | cons x r ih => simp only [List.cons_append, sum]; rw [ih, C.add_assoc]

theorem sum_map {X Y : Type _} (xs : List X) (m : X → Y) (f : Y → A) :
    sum C (xs.map m) f = sum C xs (fun x => f (m x)) := by
  induction xs with
  | nil => rfl
  | cons x r ih => simp only [List.map, sum]; rw [ih]

theorem mul_sum {X : Type _} (xs : List X) (c : A) (f : X → A) :
    C.mul c (sum C xs f) = sum C xs (fun x => C.mul c (f x)) := by
  induction xs with
  | nil => simp only [sum]; rw [C.mul_zero]
  | cons x r ih => simp only [sum]; rw [C.mul_add, ih]

theorem sum_mul {X : Type _} (xs : List X) (c : A) (f : X → A) :
    C.mul (sum C xs f) c = sum C xs (fun x => C.mul (f x) c) := by
  induction xs with
  | nil => simp only [sum]; rw [C.zero_mul]
  | cons x r ih => simp only [sum]; rw [C.add_mul, ih]

theorem sum_add {X : Type _} (xs : List X) (f h : X → A) :
    sum C xs (fun x => C.add (f x) (h x)) = C.add (sum C xs f) (sum C xs h) := by
  induction xs with
  | nil => simp only [sum]; rw [C.zero_add]
  | cons x r ih =>
      simp only [sum]
      rw [ih, C.add_assoc, C.add_assoc]
      congr 1
      rw [← C.add_assoc, ← C.add_assoc, C.add_comm (h x)]

theorem sum_zero {X : Type _} (xs : List X) : sum C xs (fun _ => C.zero) = C.zero := by
  induction xs with
  | nil => rfl
  | cons x r ih => simp only [sum]; rw [ih, C.zero_add]

/-- The order of two sums over listed sets does not matter. -/
theorem sum_swap {X Y : Type _} (xs : List X) (ys : List Y) (f : X → Y → A) :
    sum C xs (fun x => sum C ys (fun y => f x y)) =
      sum C ys (fun y => sum C xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [sum]; exact (sum_zero C ys).symm
  | cons x r ih => simp only [sum]; rw [ih, sum_add]

/-! ### The amplitude with `n` middle configurations -/

/-- `amp K cfg n a b`: the amplitude from `a` to `b` with `n` middle configurations,
each summed over the listed set `cfg`. `K` is the one-step amplitude. -/
def amp (K : V → V → A) (cfg : List V) : Nat → V → V → A
  | 0, a, b => K a b
  | n + 1, a, b => sum C cfg (fun x => C.mul (K a x) (amp K cfg n x b))

/-- Composition: cutting at one middle configuration and summing over it is exact. -/
theorem amp_compose (K : V → V → A) (cfg : List V) (m n : Nat) (a b : V) :
    amp C K cfg (m + n + 1) a b =
      sum C cfg (fun x => C.mul (amp C K cfg m a x) (amp C K cfg n x b)) := by
  induction m generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
      have e : m + 1 + n + 1 = (m + n + 1) + 1 := by omega
      have step : ∀ (k : Nat) (a c : V), amp C K cfg (k + 1) a c =
          sum C cfg (fun x => C.mul (K a x) (amp C K cfg k x c)) := fun _ _ _ => rfl
      rw [e, step (m + n + 1) a b]
      rw [sum_congr C cfg _ _ (fun y => by rw [ih y, mul_sum])]
      rw [sum_swap]
      apply sum_congr
      intro x
      rw [step m a x, sum_mul]
      apply sum_congr
      intro y
      rw [C.mul_assoc]

/-! ### The same amplitude as a sum over paths of TFQ-0550 -/

/-- Every configuration may follow every other. -/
abbrev Full (V : Type u) : V → V → Prop := fun _ _ => True

/-- The weight of a path: the product of the one-step amplitudes of its steps. -/
def pathWeight (K : V → V → A) : {a b : V} → FinitePath (Full V) a b → A
  | _, _, .nil _ => C.one
  | a, _, @FinitePath.cons _ _ _ x _ _ t => C.mul (K a x) (pathWeight K t)

/-- The path from `a` to `b` through the listed middle configurations. -/
def through (a : V) : List V → (b : V) → FinitePath (Full V) a b
  | [], b => FinitePath.cons (b := b) trivial (FinitePath.nil b)
  | x :: w, b => FinitePath.cons (b := x) trivial (through x w b)

/-- All lists of `n` middle configurations. -/
def words (cfg : List V) : Nat → List (List V)
  | 0 => [[]]
  | n + 1 => cfg.flatMap (fun x => (words cfg n).map (fun w => x :: w))

theorem sum_flatMap {X Y : Type _} (xs : List X) (m : X → List Y) (f : Y → A) :
    sum C (xs.flatMap m) f = sum C xs (fun x => sum C (m x) f) := by
  induction xs with
  | nil => rfl
  | cons x r ih => simp only [List.flatMap_cons, sum]; rw [sum_append, ih]

/-- The amplitude is the sum, over all paths with the given ends and `n` middle
configurations, of the path weights. -/
theorem amp_eq_sum_over_paths (K : V → V → A) (cfg : List V) (n : Nat) (a b : V) :
    amp C K cfg n a b =
      sum C (words cfg n) (fun w => pathWeight C K (through a w b)) := by
  induction n generalizing a with
  | zero =>
      simp only [amp, words, sum, through, pathWeight]
      rw [C.mul_one, C.add_comm, C.zero_add]
  | succ n ih =>
      simp only [amp, words]
      rw [sum_flatMap]
      apply sum_congr
      intro x
      rw [sum_map, ih x, mul_sum]
      rfl

/-- With the one-step amplitude `z ^ cost`, the weight of a path is its phase (DER-343). -/
theorem pathWeight_is_phase (z : A) (cost : V → V → Nat) {a b : V}
    (p : FinitePath (Full V) a b) :
    pathWeight C (fun x y => C.pow z (cost x y)) p =
      pathPhase C.toPhaseCarrier z (fun {x y} _ => cost x y) p := by
  induction p with
  | nil => rfl
  | cons s t ih => simp only [pathWeight, pathPhase]; rw [ih]

/-! ### Fixture: signs on two configurations -/

def intAmps : AmpCarrier Int where
  toPhaseCarrier := intPhases
  zero := 0
  add := (· + ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  mul_add := Int.mul_add
  add_mul := Int.add_mul
  mul_zero := Int.mul_zero
  zero_mul := Int.zero_mul

/-- Squared difference on `{0, 1}` as the per-step cost. -/
def sq (x y : Nat) : Nat := (x - y) * (x - y) + (y - x) * (y - x)

def signK (x y : Nat) : Int := intPhases.pow (-1) (sq x y)

/-- At two units to the turn, the sum over one middle configuration does not cancel:
it is twice the sign of the direct step, for every pair of ends. -/
theorem sign_two_step :
    ∀ a ∈ [0, 1], ∀ b ∈ [0, 1],
      amp intAmps signK [0, 1] 1 a b = 2 * signK a b := by decide

/-- The single quadratic sum does cancel at two units to the turn. -/
theorem sign_single_sum_zero :
    sum intAmps [0, 1] (fun y => intPhases.pow (-1) (y * y)) = 0 := by decide

/-- A cost linear in the middle configuration cancels exactly. -/
theorem sign_linear_cancels :
    sum intAmps [0, 1] (fun y => intPhases.pow (-1) y) = 0 := by decide

end WitnessedDifference.PathSum
