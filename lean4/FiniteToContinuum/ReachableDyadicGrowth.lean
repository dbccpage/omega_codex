import FiniteToContinuum.SourceRealizationBoundary

/-!
OWE-10 targets 11 and 12. Generate the finite stages by legal lift
histories. Identify which lift preserves an old residue as a reading, and
which terms determine the entire system of cyclic orders and bonding maps.
-/
namespace FiniteToContinuum.ReachableDyadicGrowth

open WitnessedDifference.DyadicPresentation (order order_positive)
open FiniteToContinuum.SourceRealizationBoundary (FreshSteps)

/-- A history starts at zero and appends one of the two DER-56 lifts. -/
inductive Reached : Nat → Nat → Prop where
  | seed : Reached 0 0
  | lower : Reached n a → Reached (n+1) a
  | upper : Reached n a → Reached (n+1) (a + order n)

theorem reached_iff (n a : Nat) : Reached n a ↔ a < order n := by
  constructor
  · intro history
    induction history with
    | seed => decide
    | @lower n a _ ih => simp only [order]; omega
    | @upper n a _ ih => simp only [order]; omega
  · induction n generalizing a with
    | zero =>
      intro h
      have : a = 0 := by simpa [order] using h
      subst a
      exact .seed
    | succ n ih =>
      intro h
      simp only [order] at h
      by_cases small : a < order n
      · exact .lower (ih a small)
      · have sub := ih (a - order n) (by omega)
        have join : a - order n + order n = a := by omega
        rw [← join]
        exact .upper sub

/-- The carrier consists of readings with histories, rather than arbitrary
inhabitants of a larger ambient set. The new reading is the upper lift of 0. -/
def reachableSteps : FreshSteps Nat where
  V n := {a : Nat // Reached n a}
  read _ x := x.val
  seed := ⟨0, .seed⟩
  keep _ x := ⟨x.val, .lower x.property⟩
  newPoint n := ⟨0 + order n, .upper ((reached_iff n 0).mpr (order_positive n))⟩
  preserves _ _ := rfl
  fresh n x := by
    have h := (reached_iff n x.val).mp x.property
    simp only [Nat.zero_add]
    omega

theorem reachable_keep_injective (n : Nat) : Function.Injective (reachableSteps.keep n) :=
  reachableSteps.keep_injective n (fun _ _ h => Subtype.ext h)

/-- Even the first nontrivial dual-index restriction has no additive
zero-preserving section. Keeping the low lift preserves the reading but
cannot at the same time serve as a cyclic group embedding over restriction. -/
theorem no_additive_section_four_to_two
    (s : Fin 2 → Fin 4) (zero : s 0 = 0)
    (sectionLaw : ∀ x, (s x).val % 2 = x.val)
    (add : ∀ x y, s (x+y) = s x + s y) : False := by
  have odd : (s 1).val % 2 = 1 := sectionLaw 1
  have twice := add 1 1
  change s 0 = s 1 + s 1 at twice
  rw [zero] at twice
  have val := congrArg Fin.val twice
  change 0 = ((s 1).val + (s 1).val) % 4 at val
  omega

/-- Observing a constant increment on each performed step determines the
reading of the whole finite walk. The bound includes exactly the observations
needed to evaluate its last reading. -/
theorem reading_of_steps (read : Nat → Nat) (stride modulus last : Nat)
    (origin : read 0 = 0)
    (step : ∀ i, i < last → read (i+1) = (read i + stride) % modulus) :
    read last = (last * stride) % modulus := by
  induction last with
  | zero => simpa using origin
  | succ k ih =>
    rw [step k (by omega), ih (fun i hi => step i (by omega)),
      Nat.mod_add_mod, Nat.succ_mul]

/-- One coarse generator walk advances by two fine units and returns to
zero after its coarse period. The reverse, dual-index map advances by one
coarse unit. These observations determine both the sizes and the actual
bond values at all levels, on the named cyclic terms. -/
theorem selected_tower_and_bonds (M : Nat → Nat) (pointWalk bond : Nat → Nat → Nat)
    (seed : M 0 = 1) (grow : ∀ n, M n < M (n+1))
    (start : ∀ n, pointWalk n 0 = 0)
    (advance : ∀ n i, i < M n →
      pointWalk n (i+1) = (pointWalk n i + 2) % M (n+1))
    (returns : ∀ n, pointWalk n (M n) = 0)
    (origin : ∀ n, bond n 0 = 0)
    (unitStep : ∀ n i, i+1 < M (n+1) → bond n (i+1) = (bond n i + 1) % M n) :
    (∀ n, M n = 2^n) ∧ (∀ n i, i < M (n+1) → bond n i = i % (2^n)) := by
  have pos : ∀ n, 0 < M n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => exact Nat.lt_trans ih (grow n)
  have period (n) : M (n+1) ∣ 2 * M n := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_comm, ← reading_of_steps _ _ _ _ (start n) (advance n), returns]
  have sizes := (Owe10TowerSelection.dyadic_orders_iff M).mp
    ⟨seed, fun n => Owe10TowerSelection.proper_generator_square_forces_double _ _
      (pos n) (grow n) (period n)⟩
  refine ⟨sizes, fun n i inside => ?_⟩
  have h := reading_of_steps (bond n) 1 (M n) i (origin n)
    (fun j hj => unitStep n j (by omega))
  simpa only [Nat.mul_one, sizes n] using h

/-- A rival identical through level L cannot carry the same returning
double-step walk at its very first triple refinement. -/
theorem late_triple_excludes_return (L : Nat) (walk : Nat → Nat)
    (start : walk 0 = 0)
    (advance : ∀ i, i < order L →
      walk (i+1) = (walk i + 2) % Owe10TowerSelection.mixed L (L+1)) :
    walk (order L) ≠ 0 := by
  have size := (Owe10TowerSelection.mixed_first_extra_branch L 0 (order_positive L)).1
  have pos := order_positive L
  rw [reading_of_steps walk 2 _ (order L) start advance, size,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Even with the orders fixed, agreeing on the origin and surjecting does
not fix the bonding operation. The rival groups the four indices in
consecutive pairs. The reading at 1 detects the omitted unit step. -/
theorem competing_bond_at_order_four :
    (0 / 2 = 0 % 2) ∧ (∀ r : Fin 2, ∃ i : Fin 4, i.val / 2 = r.val) ∧
    (1 / 2 ≠ 1 % 2 : Prop) := by
  refine ⟨rfl, fun r => ?_, by decide⟩
  exact ⟨⟨2*r.val, by have := r.isLt; omega⟩, by simp⟩

#print axioms reached_iff
#print axioms reachable_keep_injective
#print axioms no_additive_section_four_to_two
#print axioms reading_of_steps
#print axioms selected_tower_and_bonds
#print axioms late_triple_excludes_return
#print axioms competing_bond_at_order_four

end FiniteToContinuum.ReachableDyadicGrowth
