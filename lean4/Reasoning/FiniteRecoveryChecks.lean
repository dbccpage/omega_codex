import tfqm.PregenesisWdpBridgeObligations

/-! Finite checks from the Agent 4 intake. The accompanying table maps each theorem
to its original claim. The two tower schedules are separate historical inputs. -/
namespace Reasoning.FiniteRecoveryChecks

def levels (start : Nat) (increments : List Nat) : List Nat :=
  increments.scanl Nat.add start

def mayLevels := levels 2 [1, 1, 1, 2, 2, 1, 2, 1, 2, 1]
def mayFormula (n : Nat) := 9 + 3 * (n - 4) / 2

theorem may_formula_at_five :
    mayLevels[5]? = some 9 ∧ mayFormula 5 = 10 ∧ mayLevels[5]? ≠ some (mayFormula 5) := by decide

/-- The rational line is a nonzero vector space. Its identity fixes every vector. -/
theorem identity_fixed_points_and_kernel :
    (∀ q : Rat, id q = q) ∧ (∀ q : Rat, id q = 0 ↔ q = 0) ∧
      id (1 : Rat) = 1 ∧ id (1 : Rat) ≠ 0 := by
  exact ⟨fun _ => rfl, fun _ => Iff.rfl, rfl, by decide⟩

inductive Quantifier where | ex | all deriving DecidableEq

def switchesFrom (previous : Quantifier) : List Quantifier → Nat
  | [] => 0
  | q :: qs => (if previous = q then 0 else 1) + switchesFrom q qs

def blockCount : List Quantifier → Nat
  | [] => 0
  | q :: qs => 1 + switchesFrom q qs

theorem five_blocks_four_switches :
    blockCount [.ex, .all, .ex, .all, .ex] = 5 ∧
    switchesFrom .ex [.all, .ex, .all, .ex] = 4 := by decide

/-- A tag must distinguish every pair of the three original marks. -/
def separates {α : Type} (tag : Fin 3 → α) : Prop := ∀ x y, tag x = tag y → x = y

def code2 (x : Fin 3) : Bool × Bool := (x == 2, x == 1)

theorem three_mark_tag_minimum :
    (∀ (α : Type) (tag : Fin 3 → α), separates tag →
      tag 0 ≠ tag 1 ∧ tag 0 ≠ tag 2 ∧ tag 1 ≠ tag 2) ∧
    separates (id : Fin 3 → Fin 3) ∧
    (∀ bit : Fin 3 → Bool, ¬ separates bit) ∧ separates code2 := by
  refine ⟨?_, fun _ _ h => h, ?_, ?_⟩
  · intro α tag inj
    exact ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (inj _ _ h),
           fun h => (by decide : (0 : Fin 3) ≠ 2) (inj _ _ h),
           fun h => (by decide : (1 : Fin 3) ≠ 2) (inj _ _ h)⟩
  · intro bit inj
    have h01 : bit 0 ≠ bit 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (inj _ _ h)
    have h02 : bit 0 ≠ bit 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (inj _ _ h)
    have h12 : bit 1 ≠ bit 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (inj _ _ h)
    cases h0 : bit 0 <;> cases h1 : bit 1 <;> cases h2 : bit 2 <;> simp_all
  · unfold separates
    decide

def earlyLevels := levels 2 [1, 1, 1, 2, 1, 2, 1, 2, 1, 2]
def printedLevels : List Nat := [2, 3, 4, 5, 7, 9, 10, 12, 13, 15, 16]

theorem early_schedule_disagrees :
    earlyLevels = [2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 16] ∧
    earlyLevels.take 5 = printedLevels.take 5 ∧
    earlyLevels[5]? = some 8 ∧ printedLevels[5]? = some 9 := by decide

open PregenesisWdpBridgeObligations

theorem positive_square_obstruction (q : Nat) (positive : 0 < q) (p : Nat) :
    p * p ≠ 2 * (q * q) := no_sq_eq_two_sq q positive p

theorem directed_adjacency_readouts :
    (∀ m, IsDirectedStepCertificate (m := m) idAdj) ∧
    pairDefect edge01 0 1 = pairDefect edge10 0 1 ∧
    DirectedStep edge01 0 1 ∧ ¬ DirectedStep edge10 0 1 ∧
    DirectedStep edge10 1 0 ∧ ¬ DirectedStep edge01 1 0 := by
  obtain ⟨f, b, rest⟩ := witness_orientation_swap
  exact ⟨fun _ => idAdj_is_certificate, f.trans b.symm, rest⟩

def mass (weights : List Nat) : Nat := weights.sum
def supportedWeights (weights : List Nat) (support : List Nat) : List Nat :=
  support.map (fun i => weights[i]?.getD 0)
/-- Test equality of nonnegative fractions by cross multiplication, with both denominators positive. -/
def ratioIs (n d p q : Nat) : Bool := d > 0 && q > 0 && n * q == p * d

theorem restricted_token_weights :
    let w := [1, 2, 3, 4]
    let selected := supportedWeights w [0, 2]
    let selectedMass := mass selected
    selected = [1, 3] ∧ ratioIs selectedMass (mass w) 2 5 = true ∧
    ratioIs (selected[0]?.getD 0) selectedMass 1 4 = true ∧
    ratioIs (selected[1]?.getD 0) selectedMass 3 4 = true ∧
    ratioIs ((selected[0]?.getD 0) + (selected[1]?.getD 0)) selectedMass 1 1 = true ∧
    (∀ i : Fin 4, let single := supportedWeights w [i.val]
      ratioIs (single[0]?.getD 0) (mass single) 1 1 = true) := by decide

structure Support where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

def Support.size (s : Support) := s.a.toNat + s.b.toNat + s.c.toNat
def Support.resolves (s : Support) := (s.a && s.b) || s.c
def Support.sub (u v : Support) : Prop :=
  (u.a = true → v.a = true) ∧ (u.b = true → v.b = true) ∧ (u.c = true → v.c = true)

theorem irredundant_pair_and_minimum :
    let pair : Support := ⟨true, true, false⟩
    let single : Support := ⟨false, false, true⟩
    pair.resolves = true ∧ pair.size = 2 ∧
    (∀ t : Support, t.sub pair → t.resolves = true → t = pair) ∧
    single.resolves = true ∧ single.size = 1 ∧
    (∀ t : Support, t.resolves = true → 1 ≤ t.size) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩ <;>
    intro ⟨a,b,c⟩ <;> cases a <;> cases b <;> cases c <;> simp [Support.sub, Support.resolves, Support.size]

theorem success_denominators :
    let solved := 1
    let failed := 0
    let refused := 99
    ratioIs solved (solved + failed) 1 1 = true ∧
    ratioIs solved (solved + failed + refused) 1 100 = true := by decide

def iter {α : Type u} (step : α → α) : Nat → α → α
  | 0, s => s
  | n+1, s => step (iter step n s)

theorem iter_preserves_symmetry {α : Type u} {G : Type v} (act : G → α → α)
    (f : α → α) (equivariant : ∀ g s, act g (f s) = f (act g s))
    (g : G) (s : α) (fixed : act g s = s) (n : Nat) :
    act g (iter f n s) = iter f n s := by
  induction n with
  | zero => exact fixed
  | succ n ih => exact (equivariant g _).trans (congrArg f ih)

theorem simultaneous_flip_has_no_fixed_pair (x y : Bool) : (!x, !y) ≠ (x,y) := by
  cases x <;> cases y <;> decide

end Reasoning.FiniteRecoveryChecks
