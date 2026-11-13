import WitnessedDifference.Succession

/-!
# Path action: pairing, additive action and phase on finite paths

New statements for the first three slices of the study "where action first appears"
(2026-11-13). Nothing is copied from a legacy repository. The path type, its concatenation
and the summed per-step value are those of `WitnessedDifference.Succession` (TFQ-0550,
TFQ-0551); nothing there is restated. Core Lean only.

Formal distinctions on declared finite paths. None is an operational specification or a
performed witnessing, and none is a statement about a physical system, an integral, a limit
or an equation of motion.

Supplied, not derived here: the step relation, the per-step cost, the carrier of phases
(an associative product with a unit) and the unit phase.

1. Pairing. A relabelling carries steps to steps. Paths go forward along it (`push`), a
   per-step value comes back (`pull`). The summed value on the pushed path equals the
   pulled-back value on the path (`pairing_invariant`); the number changes when the value
   is not moved (`unmoved_value_changes`). The pullback of a difference is the difference
   of the pullback (`pull_difference`), and one step paired with a difference is the change
   across the step (`difference_on_step`). A relabelling that keeps every per-step value
   keeps every path total (`total_kept`).
2. Action. `action` is `duration` read as cost. It adds under concatenation
   (`action_append`); every value on paths that is zero on empty paths and adds under
   concatenation is the action of its own per-step cost (`additive_is_action`,
   `additive_unique`). Control: one cost gives two paths with the same ends the actions 1
   and 2 and is the difference of no function (`action_tells_paths_apart`,
   `lop_not_a_difference`).
3. Phase. With actions in `Nat`, the product of the step phases is the unit phase raised
   to the action (`pathPhase_eq_pow_action`), and concatenation goes to the product
   (`pathPhase_append`). If `n` units make a full turn the phase reads the action modulo
   `n` only (`phase_of_action_mod`). With `-1` over the integers the phase is the parity
   sign (`sign_of_path`), and over the integers a unit phase with any full turn is `1` or
   `-1` (`int_turn_is_sign`). The phase does not give back the action
   (`phase_forgets_action`).

Not shown: signed actions (they need an inverse phase), any sum over paths, any root of
unity other than `-1`, and any reason to prefer one cost.
-/

namespace WitnessedDifference.PathAction

open WitnessedDifference WitnessedDifference.FinitePath

universe u v w g

/-- A relabelling: a map of configurations that carries steps to steps. -/
structure Relabel {V : Type u} {W : Type v} (N : V → V → Prop) (M : W → W → Prop) where
  on : V → W
  step : ∀ {a b : V}, N a b → M (on a) (on b)

variable {V : Type u} {W : Type v} {N : V → V → Prop} {M : W → W → Prop}

/-- Steps go forward along a relabelling. -/
def push (r : Relabel N M) : {a b : V} → FinitePath N a b → FinitePath M (r.on a) (r.on b)
  | _, _, .nil a => .nil (r.on a)
  | _, _, .cons s t => .cons (r.step s) (push r t)

/-- A per-step value comes back along a relabelling. -/
def pull {R : Type w} (r : Relabel N M) (wt : ∀ {x y : W}, M x y → R) :
    ∀ {a b : V}, N a b → R := fun s => wt (r.step s)

theorem push_append (r : Relabel N M) {a b c : V}
    (p : FinitePath N a b) (q : FinitePath N b c) :
    push r (append p q) = append (push r p) (push r q) := by
  induction p with
  | nil => rfl
  | cons s t ih => simp only [append, push]; rw [ih]

/-- The pairing does not change: value pulled back on the path = value on the pushed path. -/
theorem pairing_invariant {R : Type w} [AddMonoid R] (r : Relabel N M)
    (wt : ∀ {x y : W}, M x y → R) {a b : V} (p : FinitePath N a b) :
    duration wt (push r p) = duration (pull r wt) p := by
  induction p with
  | nil => rfl
  | cons s t ih => simp only [push, duration]; rw [ih]; rfl

/-- The pullback of a difference is the difference of the pullback. -/
theorem pull_difference {R : Type w} [Sub R] (r : Relabel N M) (f : W → R)
    {a b : V} (s : N a b) :
    pull r (potentialWeight (Next := M) f) s = potentialWeight (Next := N) (fun x => f (r.on x)) s :=
  rfl

/-- One step paired with a value is that value. -/
theorem one_step {R : Type w} [AddMonoid R] (wt : ∀ {x y : V}, N x y → R)
    {a b : V} (s : N a b) :
    duration (Next := N) wt (FinitePath.cons s (FinitePath.nil b)) = wt s :=
  AddMonoid.add_zero (wt s)

/-- One step paired with a difference is the change of the function across the step. -/
theorem difference_on_step {R : Type w} [AddCommGroup R] (f : V → R) {a b : V} (s : N a b) :
    duration (Next := N) (potentialWeight (Next := N) f)
      (FinitePath.cons s (FinitePath.nil b)) = f b - f a :=
  duration_potential f (FinitePath.cons s (FinitePath.nil b))

/-- If a relabelling of one step relation keeps every per-step value, it keeps every path total. -/
theorem total_kept {R : Type w} [AddMonoid R] (r : Relabel N N)
    (wt : ∀ {x y : V}, N x y → R) (keep : ∀ {a b : V} (s : N a b), wt (r.step s) = wt s)
    {a b : V} (p : FinitePath N a b) :
    duration wt (push r p) = duration wt p := by
  rw [pairing_invariant]
  induction p with
  | nil => rfl
  | cons s t ih => simp only [duration]; rw [ih]; exact congrArg (· + _) (keep s)

/-! ## Control: the value must travel with the relabelling -/

def Any (_ _ : Bool) : Prop := True

def flip : Relabel Any Any where
  on := fun b => !b
  step := fun _ => trivial

local instance intAdd : AddMonoid Int where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero

def lop : ∀ {x y : Bool}, Any x y → Int := fun {x y} _ => if x = false ∧ y = true then 1 else 0

def up : FinitePath Any false true := .cons trivial (.nil true)

theorem unmoved_value_changes :
    duration lop (push flip up) ≠ duration lop up := by decide

theorem moved_value_agrees :
    duration lop (push flip up) = duration (pull flip lop) up := pairing_invariant flip lop up


/-! ## Action as an additive count along a path -/

/-- The action of a path: the sum of a supplied per-step cost. It is `duration` read as cost. -/
abbrev action {R : Type w} [AddMonoid R] (cost : ∀ {x y : V}, N x y → R)
    {a b : V} (p : FinitePath N a b) : R := duration cost p

theorem action_nil {R : Type w} [AddMonoid R] (cost : ∀ {x y : V}, N x y → R) (a : V) :
    action (N := N) cost (FinitePath.nil a) = 0 := rfl

theorem action_append {R : Type w} [AddMonoid R] (cost : ∀ {x y : V}, N x y → R)
    {a b c : V} (p : FinitePath N a b) (q : FinitePath N b c) :
    action cost (append p q) = action cost p + action cost q :=
  duration_append cost p q

/-- A value on paths that is zero on empty paths and adds under concatenation. -/
structure Additive {R : Type w} [AddMonoid R]
    (F : ∀ {a b : V}, FinitePath N a b → R) : Prop where
  empty : ∀ a : V, F (FinitePath.nil a) = 0
  join : ∀ {a b c : V} (p : FinitePath N a b) (q : FinitePath N b c),
    F (append p q) = F p + F q

/-- The per-step cost read off a value on paths. -/
def stepCost {R : Type w} (F : ∀ {a b : V}, FinitePath N a b → R) :
    ∀ {x y : V}, N x y → R := fun {_ y} s => F (FinitePath.cons s (FinitePath.nil y))

/-- Every additive value on paths is the action of its own per-step cost. -/
theorem additive_is_action {R : Type w} [AddMonoid R]
    (F : ∀ {a b : V}, FinitePath N a b → R) (hF : Additive (N := N) F)
    {a b : V} (p : FinitePath N a b) : F p = action (stepCost (N := N) F) p := by
  induction p with
  | nil a => exact hF.empty a
  | cons s t ih =>
      have h := hF.join (FinitePath.cons s (FinitePath.nil _)) t
      simp only [append] at h
      rw [h, ih]
      rfl

theorem action_additive {R : Type w} [AddMonoid R] (cost : ∀ {x y : V}, N x y → R) :
    Additive (N := N) (fun {_ _} p => action cost p) :=
  ⟨fun _ => rfl, fun p q => duration_append cost p q⟩

/-- Two additive values with the same per-step cost are the same. -/
theorem additive_unique {R : Type w} [AddMonoid R]
    (F G : ∀ {a b : V}, FinitePath N a b → R)
    (hF : Additive (N := N) F) (hG : Additive (N := N) G)
    (same : ∀ {x y : V} (s : N x y), stepCost (N := N) F s = stepCost (N := N) G s)
    {a b : V} (p : FinitePath N a b) : F p = G p := by
  rw [additive_is_action F hF, additive_is_action G hG]
  induction p with
  | nil => rfl
  | cons s t ih => simp only [action, duration] at ih ⊢; rw [ih, same s]

/-- Control: the action tells apart two paths with the same ends. -/
def round : FinitePath Any false true :=
  @FinitePath.cons Bool Any false true true trivial
    (@FinitePath.cons Bool Any true false true trivial
      (@FinitePath.cons Bool Any false true true trivial (FinitePath.nil true)))

theorem action_tells_paths_apart : action lop up = 1 ∧ action lop round = 2 := by decide

/-- So this cost is not the difference of any function of the configuration. -/
theorem lop_not_a_difference (f : Bool → Int) :
    ¬ ∀ {x y : Bool} (s : Any x y), lop s = f y - f x := by
  intro h
  have h1 : lop (x := false) (y := true) trivial = f true - f false := h trivial
  have h2 : lop (x := true) (y := false) trivial = f false - f true := h trivial
  have e1 : lop (x := false) (y := true) trivial = 1 := by decide
  have e2 : lop (x := true) (y := false) trivial = 0 := by decide
  omega

/-! ## Phase -/

/-- A carrier for phases: an associative product with a unit. Supplied. -/
structure PhaseCarrier (G : Type g) where
  one : G
  mul : G → G → G
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x

namespace PhaseCarrier

variable {G : Type g} (C : PhaseCarrier G)

def pow (z : G) : Nat → G
  | 0 => C.one
  | n + 1 => C.mul z (pow z n)

theorem pow_add (z : G) (m n : Nat) : C.pow z (m + n) = C.mul (C.pow z m) (C.pow z n) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (C.one_mul _).symm
  | succ k ih =>
      rw [Nat.succ_add]
      simp only [pow]
      rw [ih, C.mul_assoc]

theorem one_pow (n : Nat) : C.pow C.one n = C.one := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [pow]; rw [ih, C.one_mul]

theorem pow_mul_turn (z : G) (n : Nat) (turn : C.pow z n = C.one) (k : Nat) :
    C.pow z (n * k) = C.one := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, pow_add, ih, turn, C.one_mul]

/-- If `n` units make a full turn, the phase reads the count modulo `n` only. -/
theorem pow_mod (z : G) (n : Nat) (turn : C.pow z n = C.one) (s : Nat) :
    C.pow z s = C.pow z (s % n) := by
  have h : s = n * (s / n) + s % n := (Nat.div_add_mod s n).symm
  have e : C.pow z s = C.pow z (n * (s / n) + s % n) := congrArg (C.pow z) h
  rw [e, pow_add, pow_mul_turn C z n turn, C.one_mul]

end PhaseCarrier

local instance natAdd : AddMonoid Nat where
  add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero

/-- The phase of a path: the product of the phases of its steps. -/
def pathPhase {G : Type g} (C : PhaseCarrier G) (z : G) (cost : ∀ {x y : V}, N x y → Nat) :
    {a b : V} → FinitePath N a b → G
  | _, _, .nil _ => C.one
  | _, _, .cons s t => C.mul (C.pow z (cost s)) (pathPhase C z cost t)

/-- The phase of a path is the unit phase raised to its action. -/
theorem pathPhase_eq_pow_action {G : Type g} (C : PhaseCarrier G) (z : G)
    (cost : ∀ {x y : V}, N x y → Nat) {a b : V} (p : FinitePath N a b) :
    pathPhase C z cost p = C.pow z (action cost p) := by
  induction p with
  | nil => rfl
  | cons s t ih =>
      simp only [pathPhase, action, duration]
      rw [ih]
      exact (C.pow_add z _ _).symm

/-- Joining paths multiplies phases. -/
theorem pathPhase_append {G : Type g} (C : PhaseCarrier G) (z : G)
    (cost : ∀ {x y : V}, N x y → Nat) {a b c : V}
    (p : FinitePath N a b) (q : FinitePath N b c) :
    pathPhase C z cost (append p q) = C.mul (pathPhase C z cost p) (pathPhase C z cost q) := by
  rw [pathPhase_eq_pow_action, pathPhase_eq_pow_action, pathPhase_eq_pow_action,
    action_append, C.pow_add]

/-- With `n` units to the turn, two paths whose actions agree modulo `n` have one phase. -/
theorem phase_of_action_mod {G : Type g} (C : PhaseCarrier G) (z : G) (n : Nat)
    (turn : C.pow z n = C.one) (cost : ∀ {x y : V}, N x y → Nat)
    {a b a' b' : V} (p : FinitePath N a b) (q : FinitePath N a' b')
    (h : action cost p % n = action cost q % n) :
    pathPhase C z cost p = pathPhase C z cost q := by
  rw [pathPhase_eq_pow_action, pathPhase_eq_pow_action, C.pow_mod z n turn (action cost p),
    C.pow_mod z n turn (action cost q), h]

/-- A relabelling that keeps every per-step cost keeps every phase. -/
theorem phase_kept {G : Type g} (C : PhaseCarrier G) (z : G) (r : Relabel N N)
    (cost : ∀ {x y : V}, N x y → Nat)
    (keep : ∀ {a b : V} (s : N a b), cost (r.step s) = cost s)
    {a b : V} (p : FinitePath N a b) :
    pathPhase C z cost (push r p) = pathPhase C z cost p := by
  rw [pathPhase_eq_pow_action, pathPhase_eq_pow_action]
  exact congrArg (C.pow z) (total_kept r cost keep p)

/-! ### The sign: two units to the turn, over the integers -/

def intPhases : PhaseCarrier Int where
  one := 1
  mul := (· * ·)
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one

theorem sign_turn : intPhases.pow (-1) 2 = 1 := by decide

theorem sign_even (k : Nat) : intPhases.pow (-1) (2 * k) = 1 :=
  intPhases.pow_mul_turn (-1) 2 sign_turn k

theorem sign_odd (k : Nat) : intPhases.pow (-1) (2 * k + 1) = -1 := by
  rw [intPhases.pow_add, sign_even]; decide

/-- The sign of a path is `1` when its action is even and `-1` when it is odd. -/
theorem sign_of_path (cost : ∀ {x y : V}, N x y → Nat) {a b : V} (p : FinitePath N a b) :
    (action cost p % 2 = 0 → pathPhase intPhases (-1) cost p = 1) ∧
    (action cost p % 2 = 1 → pathPhase intPhases (-1) cost p = -1) := by
  rw [pathPhase_eq_pow_action]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : action cost p = 2 * (action cost p / 2) := by omega
    rw [e]; exact sign_even _
  · have e : action cost p = 2 * (action cost p / 2) + 1 := by omega
    rw [e]; exact sign_odd _

/-- Over the integers the only phases with a full turn are `1` and `-1`. -/
theorem int_turn_is_sign (z : Int) (n : Nat) (hn : 0 < n) (turn : intPhases.pow z n = 1) :
    z = 1 ∨ z = -1 := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
      have h : z * intPhases.pow z k = 1 := turn
      have h2 : z.natAbs * (intPhases.pow z k).natAbs = 1 := by
        rw [← Int.natAbs_mul, h]; rfl
      have h3 : z.natAbs = 1 := Nat.dvd_one.mp ⟨_, h2.symm⟩
      omega

/-- Control: the phase does not give back the action. -/
theorem phase_forgets_action : intPhases.pow (-1) 0 = intPhases.pow (-1) 2 ∧ (0 : Nat) ≠ 2 := by
  decide

end WitnessedDifference.PathAction
