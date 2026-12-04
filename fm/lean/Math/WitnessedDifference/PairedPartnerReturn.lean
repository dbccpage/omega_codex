import WitnessedDifference.ReturnOrbit
import WitnessedDifference.ObserverResolution

/-!
# Exact four-step return from two supplied partners

Both maps are supplied on the same carrier. Repeating their ordered composite is
the step. The eight-position lower bound concerns a seed with exact period four
when both maps are fixed-point-free involutions.
-/

namespace WitnessedDifference.PairedPartnerReturn

open ReturnOrbit
open BinaryReturnLift (Lift)

def combined {X : Type} (a b : X → X) (x : X) : X := b (a x)

def Involution {X : Type} (a : X → X) : Prop := ∀ x, a (a x) = x

def Free {X : Type} (a : X → X) : Prop := ∀ x, a x ≠ x

private theorem injective_of_involution {X : Type} {a : X → X}
    (ha : Involution a) : Function.Injective a := by
  intro x y same
  exact (ha x).symm.trans ((congrArg a same).trans (ha y))

theorem combined_injective {X : Type} (a b : X → X)
    (ha : Involution a) (hb : Involution b) : Function.Injective (combined a b) := by
  intro x y same
  exact injective_of_involution ha (injective_of_involution hb same)

theorem combined_identity_iff {X : Type} (a b : X → X) (hb : Involution b) :
    (∀ x, combined a b x = x) ↔ ∀ x, a x = b x := by
  constructor
  · intro h x
    exact (hb (a x)).symm.trans (congrArg b (h x))
  · intro h x
    unfold combined
    rw [h x]
    exact hb x

private theorem swapped_right_inverse {X : Type} (a b : X → X)
    (ha : Involution a) (hb : Involution b) (x : X) :
    combined a b (combined b a x) = x := by
  unfold combined
  rw [ha, hb]

theorem combined_inverse {X : Type} (a b : X → X)
    (ha : Involution a) (hb : Involution b) (x : X) :
    combined a b (combined b a x) = x ∧ combined b a (combined a b x) = x :=
  ⟨swapped_right_inverse a b ha hb x, swapped_right_inverse b a hb ha x⟩

theorem combined_square_identity_iff {X : Type} (a b : X → X)
    (ha : Involution a) (hb : Involution b) :
    (∀ x, advance (combined a b) 2 x = x) ↔ ∀ x, a (b x) = b (a x) := by
  constructor
  · intro h x
    have eq := congrArg (combined a b) (swapped_right_inverse a b ha hb x)
    exact (h (combined b a x)).symm.trans eq
  · intro h x
    change combined a b (b (a x)) = x
    rw [← h x]
    exact swapped_right_inverse a b ha hb x

private theorem reverse_step {X : Type} (a b : X → X)
    (ha : Involution a) (hb : Involution b) (x : X) :
    combined a b (a (combined a b x)) = a x := by
  unfold combined
  rw [ha, hb]

private theorem reverse_advance {X : Type} (a b : X → X)
    (ha : Involution a) (hb : Involution b) (n : Nat) (x : X) :
    advance (combined a b) n (a (advance (combined a b) n x)) = a x := by
  let t := combined a b
  induction n with
  | zero => rfl
  | succ n ih =>
    change advance t (n + 1) (a (advance t (n + 1) x)) = a x
    rw [advance_add t n 1]
    change advance t n (t (a (t (advance t n x)))) = a x
    have reverse : t (a (t (advance t n x))) = a (advance t n x) :=
      reverse_step a b ha hb _
    exact (congrArg (advance t n) reverse).trans ih

private theorem partner_outside_cycle {X : Type} (a b : X → X)
    (ha : Involution a) (hb : Involution b) (fa : Free a) (fb : Free b) (x : X)
    (closes : advance (combined a b) 4 x = x) (k : Nat) (bound : k < 4) :
    a x ≠ advance (combined a b) k x := by
  let t := combined a b
  have inj := combined_injective a b ha hb
  have rev := reverse_step a b ha hb x
  have b_eq (y : X) : b y = t (a y) := by
    change b y = b (a (a y))
    rw [ha y]
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact fa x
  · intro same
    have ax : a (t x) = x := inj (rev.trans same)
    exact fb (t x) ((b_eq (t x)).trans (congrArg t ax))
  · intro same
    exact fa (t x) (inj (rev.trans same))
  · intro same
    exact fb x ((b_eq x).trans ((congrArg t same).trans closes))

private def twoRows {X : Type} (a b : X → X) (x : X) : Bool × Lift → X
  | (false, i) => orbit (combined a b) x i
  | (true, i) => a (orbit (combined a b) x i)

private theorem twoRows_injective {X : Type} (a b : X → X)
    (ha : Involution a) (hb : Involution b) (fa : Free a) (fb : Free b) (x : X)
    (closes : advance (combined a b) 4 x = x)
    (retains : advance (combined a b) 2 x ≠ x) :
    Function.Injective (twoRows a b x) := by
  let t := combined a b
  have row := orbit_has_exactly_four_distinct_labels t (combined_injective a b ha hb) x closes retains
  have disjoint (i j : Lift) (same : a (orbit t x i) = orbit t x j) : False := by
    have h := (reverse_advance a b ha hb (labelIndex i) x).symm.trans
      (congrArg (advance t (labelIndex i)) same)
    change a x = advance t (labelIndex i) (advance t (labelIndex j) x) at h
    rw [← advance_add, closing_orbit_factors_all_forward_histories t x closes] at h
    exact partner_outside_cycle a b ha hb fa fb x closes _ (by omega) h
  rintro ⟨p, i⟩ ⟨q, j⟩ same
  cases p <;> cases q
  · exact congrArg (fun k => (false, k)) (row same)
  · exact (disjoint j i same.symm).elim
  · exact (disjoint i j same).elim
  · exact congrArg (fun k => (true, k)) (row (injective_of_involution ha same))

private def eightIndex (i : Fin 8) : Bool × Lift :=
  (decide (4 ≤ i.val),
    if i.val % 2 = 0 then .e else .r,
    if i.val % 4 < 2 then .e else .r)

private theorem eightIndex_injective : Function.Injective eightIndex := by
  show ∀ x y : Fin 8, eightIndex x = eightIndex y → x = y
  decide

/-- The return orbit and its partner image supply eight distinct points. -/
theorem exact_four_embeds_eight {X : Type} (a b : X → X)
    (ha : Involution a) (hb : Involution b) (fa : Free a) (fb : Free b) (x : X)
    (closes : advance (combined a b) 4 x = x)
    (retains : advance (combined a b) 2 x ≠ x) :
    ∃ f : Fin 8 → X, Function.Injective f := by
  refine ⟨fun i => twoRows a b x (eightIndex i), ?_⟩
  intro i j same
  exact eightIndex_injective (twoRows_injective a b ha hb fa fb x closes retains same)

def RealizesFour (X : Type) : Prop :=
  ∃ (a b : X → X) (x : X),
    Involution a ∧ Involution b ∧ Free a ∧ Free b ∧
      advance (combined a b) 4 x = x ∧ advance (combined a b) 2 x ≠ x

private def leftEight (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => 4 | 1 => 7 | 2 => 6 | 3 => 5
  | 4 => 0 | 5 => 3 | 6 => 2 | _ => 1

private def rightEight (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => 5 | 1 => 4 | 2 => 7 | 3 => 6
  | 4 => 1 | 5 => 0 | 6 => 3 | _ => 2

/-- Eight is attained among finite carriers supporting an exact four-step seed. -/
theorem minimum_eight : RealizesFour (Fin 8) ∧ ∀ n, RealizesFour (Fin n) → 8 ≤ n := by
  constructor
  · refine ⟨leftEight, rightEight, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ∀ x : Fin 8, leftEight (leftEight x) = x; decide
    · show ∀ x : Fin 8, rightEight (rightEight x) = x; decide
    · show ∀ x : Fin 8, leftEight x ≠ x; decide
    · show ∀ x : Fin 8, rightEight x ≠ x; decide
    · decide
    · decide
  · rintro n ⟨a, b, x, ha, hb, fa, fb, closes, retains⟩
    obtain ⟨f, inj⟩ := exact_four_embeds_eight a b ha hb fa fb x closes retains
    by_cases h : 8 ≤ n
    · exact h
    · exact (ObserverResolution.not_injective_fin_of_lt n 8 (by omega) f inj).elim

/-- DER-9147's two-even-arrival criterion gives the closure needed by this bound. -/
theorem two_even_arrivals_embed_eight {X : Type} (a b : X → X)
    (ha : Involution a) (hb : Involution b) (fa : Free a) (fb : Free b) (x : X)
    (retains : advance (combined a b) 2 x ≠ x)
    (evenArrivals : TwoEvenArrivals (combined a b) x) :
    ∃ f : Fin 8 → X, Function.Injective f := by
  have closes := two_even_arrivals_force_four_step_closure (combined a b)
    (combined_injective a b ha hb) x retains evenArrivals
  exact exact_four_embeds_eight a b ha hb fa fb x closes retains

theorem exact_four_intertwines_cyclic_product {X : Type} (a b : X → X) (x : X)
    (closes : advance (combined a b) 4 x = x) (u v : Lift) :
    orbit (combined a b) x (BinaryReturnLift.product .r u v) =
      advance (combined a b) (labelIndex u) (orbit (combined a b) x v) :=
  recovered_orbit_intertwines_product (combined a b) x closes u v

private def leftSix (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 2 | _ => 1

private def rightSix (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 0 | _ => 2

/-- Retaining the double arrival is compatible with a three-step return. -/
theorem double_arrival_can_survive_without_fourth_closure :
    ∃ (a b : Fin 6 → Fin 6) (x : Fin 6),
      Involution a ∧ Involution b ∧ Free a ∧ Free b ∧
      advance (combined a b) 2 x ≠ x ∧
      advance (combined a b) 3 x = x ∧ advance (combined a b) 4 x ≠ x := by
  refine ⟨leftSix, rightSix, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ∀ x : Fin 6, leftSix (leftSix x) = x; decide
  · show ∀ x : Fin 6, rightSix (rightSix x) = x; decide
  · show ∀ x : Fin 6, leftSix x ≠ x; decide
  · show ∀ x : Fin 6, rightSix x ≠ x; decide
  · decide
  · decide
  · decide

private def leftFour (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2

private def rightFour (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => 2 | 1 => 1 | 2 => 0 | _ => 3

/-- An involution with a fixed point can complete the task on four positions. -/
theorem dropping_freeness_allows_four_positions :
    ∃ (a b : Fin 4 → Fin 4) (x : Fin 4),
      Involution a ∧ Involution b ∧ Free a ∧ (∃ y, b y = y) ∧
      advance (combined a b) 4 x = x ∧ advance (combined a b) 2 x ≠ x := by
  refine ⟨leftFour, rightFour, 0, ?_, ?_, ?_, ⟨1, rfl⟩, ?_, ?_⟩
  · show ∀ x : Fin 4, leftFour (leftFour x) = x; decide
  · show ∀ x : Fin 4, rightFour (rightFour x) = x; decide
  · show ∀ x : Fin 4, leftFour x ≠ x; decide
  · decide
  · decide

end WitnessedDifference.PairedPartnerReturn

#print axioms WitnessedDifference.PairedPartnerReturn.combined_injective
#print axioms WitnessedDifference.PairedPartnerReturn.combined_identity_iff
#print axioms WitnessedDifference.PairedPartnerReturn.combined_inverse
#print axioms WitnessedDifference.PairedPartnerReturn.combined_square_identity_iff
#print axioms WitnessedDifference.PairedPartnerReturn.exact_four_embeds_eight
#print axioms WitnessedDifference.PairedPartnerReturn.minimum_eight
#print axioms WitnessedDifference.PairedPartnerReturn.two_even_arrivals_embed_eight
#print axioms WitnessedDifference.PairedPartnerReturn.exact_four_intertwines_cyclic_product
#print axioms WitnessedDifference.PairedPartnerReturn.double_arrival_can_survive_without_fourth_closure
#print axioms WitnessedDifference.PairedPartnerReturn.dropping_freeness_allows_four_positions
