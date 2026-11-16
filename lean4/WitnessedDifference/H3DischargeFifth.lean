/-!
Fifth discharge on one explicit finite carrier.

Pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.
Headlines read from `paper/fifth/claim_ledger.md` (derived rows D1–D18; D19 not decided),
`lean4/Fifth/Cost.lean` (`lostA5`, `costA5 = size + 2 * lostA5`),
`lean4/Fifth/Rename.lean` (one transposition preserves cost),
`lean4/Fifth/Step.lean` (four kinds; no added loop; no identification of a related pair).

No import. The sixth module is not used. The state is `(n, atoms, a, b)` with `atoms`
a list of ordered pairs. Multiplicity is repetition in that list.
`size` counts terms and assertion copies. `lost` is `2` when `a = b`, else `1` when
`(a, b)` is absent, else `0`. `cost` is `size + 2 * lost`.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeFifth

structure St where
  n : Nat
  atoms : List (Nat × Nat)
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

inductive Kind where
  | addTerm
  | addAssertion (x y : Nat)
  | remove (x y : Nat)
  | identify (u v : Nat)
  deriving DecidableEq, Repr

def count : List (Nat × Nat) → Nat × Nat → Nat
  | [], _ => 0
  | p :: ps, q => (if p = q then 1 else 0) + count ps q

def erase1 : List (Nat × Nat) → Nat × Nat → List (Nat × Nat)
  | [], _ => []
  | p :: ps, q => if p = q then ps else p :: erase1 ps q

/-- `v` is sent to `u`. Every index above `v` drops by one. -/
def merge (u v t : Nat) : Nat :=
  if t = v then u else if v < t then t - 1 else t

def mapAtoms (u v : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => (merge u v p.1, merge u v p.2) :: mapAtoms u v ps

def perform (s : St) : Kind → St
  | .addTerm => { s with n := s.n + 1 }
  | .addAssertion x y => { s with atoms := (x, y) :: s.atoms }
  | .remove x y => { s with atoms := erase1 s.atoms (x, y) }
  | .identify u v =>
      { n := s.n - 1
        atoms := mapAtoms u v s.atoms
        a := merge u v s.a
        b := merge u v s.b }

/-- Fifth performed change: no added loop, and no identification of a related pair. -/
def isStep5 (s : St) : Kind → Prop
  | .addTerm => True
  | .addAssertion x y => x < s.n ∧ y < s.n ∧ x ≠ y
  | .remove x y => count s.atoms (x, y) ≠ 0
  | .identify u v =>
      u < v ∧ v < s.n ∧ count s.atoms (u, v) = 0 ∧ count s.atoms (v, u) = 0

/-- `n` steps. Length `0` is the same state. -/
def ReachFrom : St → Nat → St → Prop
  | s, 0, t => s = t
  | s, n + 1, t => ∃ u : St, ∃ k : Kind, ReachFrom s n u ∧ isStep5 u k ∧ t = perform u k

def size (s : St) : Nat := s.n + s.atoms.length

/-- Destroyed givens when the beginning has `arb` and not `bra`. -/
def lost (s : St) : Nat :=
  if s.a = s.b then 2 else if count s.atoms (s.a, s.b) = 0 then 1 else 0

/-- Pin headline: size, counting assertion copies, plus twice the destroyed givens. -/
def cost (s : St) : Nat := size s + 2 * lost s

/-- Terms `0` and `1`, assertion `(0, 1)` once, names apart. -/
def given : St where
  n := 2
  atoms := [(0, 1)]
  a := 0
  b := 1

/-- Same terms, assertion list empty, names still apart. -/
def bare : St where
  n := 2
  atoms := []
  a := 0
  b := 1

/-- One term, both names on it, assertion list empty. -/
def cleared : St where
  n := 1
  atoms := []
  a := 0
  b := 0

/-- Both directions once. Removing `(1, 0)` lands on `given`. -/
def begunBra : St where
  n := 2
  atoms := [(1, 0), (0, 1)]
  a := 0
  b := 1

/-- Three terms, `arb` kept. -/
def twoPlusTerm : St where
  n := 3
  atoms := [(0, 1)]
  a := 0
  b := 1

/-- Three terms, both directions once. -/
def threeBra : St where
  n := 3
  atoms := [(1, 0), (0, 1)]
  a := 0
  b := 1

/-- Three terms, assertion list empty, names apart. -/
def threeBare : St where
  n := 3
  atoms := []
  a := 0
  b := 1

/-- Image of `given` under the transposition of `0` and `1`. -/
def swappedAtom : St where
  n := 2
  atoms := [(1, 0)]
  a := 1
  b := 0

theorem names_apart_given : given.a ≠ given.b := by
  decide

/-- If `(a, b)` is present and `(a, a)` is absent, the two names are not one term. -/
theorem names_apart_if_arb (s : St)
    (hpos : count s.atoms (s.a, s.b) ≠ 0)
    (hloop : count s.atoms (s.a, s.a) = 0) : s.a ≠ s.b := by
  intro hab
  have hp : (s.a, s.b) = (s.a, s.a) := Prod.ext rfl hab.symm
  rw [hp] at hpos
  exact hpos hloop

theorem cost_given : cost given = 3 := rfl

theorem cost_cleared : cost cleared = 5 := rfl

theorem cost_gap : cost cleared = cost given + 2 := rfl

theorem remove_arb : isStep5 given (Kind.remove 0 1) := by
  unfold isStep5
  decide

theorem perform_remove : perform given (Kind.remove 0 1) = bare := rfl

theorem identify_bare : isStep5 bare (Kind.identify 0 1) := by
  unfold isStep5
  decide

theorem perform_identify : perform bare (Kind.identify 0 1) = cleared := rfl

theorem identify_given_blocked : ¬ isStep5 given (Kind.identify 0 1) := by
  intro h
  dsimp [isStep5, given] at h
  have hone : count [(0, 1)] (0, 1) = 1 := rfl
  have hz : (1 : Nat) = 0 := hone.symm.trans h.2.2.1
  exact False.elim (Nat.succ_ne_zero 0 hz)

theorem add_term_given : isStep5 given Kind.addTerm := trivial

/-- Adding `(x, x)` is refused on every state of this carrier. -/
theorem add_loop_refused (s : St) (x : Nat) : ¬ isStep5 s (Kind.addAssertion x x) := by
  intro h
  obtain ⟨_, _, hne⟩ := h
  exact False.elim (hne rfl)

theorem add_loop_refused_on_given : ¬ isStep5 given (Kind.addAssertion 0 0) :=
  add_loop_refused given 0

theorem reach_bare : ReachFrom given 1 bare :=
  ⟨given, Kind.remove 0 1, rfl, remove_arb, perform_remove.symm⟩

theorem reach_cleared : ReachFrom given 2 cleared :=
  ⟨bare, Kind.identify 0 1, reach_bare, identify_bare, perform_identify.symm⟩

theorem not_in_one (k : Kind) (hk : isStep5 given k) : perform given k ≠ cleared := by
  cases k with
  | addTerm =>
      intro h
      have hn := congrArg St.n h
      have h1 : (perform given Kind.addTerm).n = 3 := rfl
      have h2 : cleared.n = 1 := rfl
      rw [h1, h2] at hn
      exact False.elim (Nat.succ_ne_zero 1 (Nat.succ.inj hn))
  | addAssertion x y =>
      intro h
      have hn := congrArg St.n h
      have h1 : (perform given (Kind.addAssertion x y)).n = 2 := rfl
      have h2 : cleared.n = 1 := rfl
      rw [h1, h2] at hn
      exact False.elim (Nat.succ_ne_zero 0 (Nat.succ.inj hn))
  | remove x y =>
      intro h
      have hn := congrArg St.n h
      have h1 : (perform given (Kind.remove x y)).n = 2 := rfl
      have h2 : cleared.n = 1 := rfl
      rw [h1, h2] at hn
      exact False.elim (Nat.succ_ne_zero 0 (Nat.succ.inj hn))
  | identify u v =>
      dsimp [isStep5, given] at hk
      rcases hk with ⟨huv, hv, hcu, _⟩
      have hu0 : u = 0 := by omega
      have hv1 : v = 1 := by omega
      subst hu0
      subst hv1
      have hone : count given.atoms (0, 1) = 1 := rfl
      have hz : (1 : Nat) = 0 := hone.symm.trans hcu
      exact False.elim (Nat.succ_ne_zero 0 hz)

/-- Task: reach `cleared` from `given`.
    Comparison class: `ReachFrom given n cleared` by fifth changes on this carrier.
    Cost measure: the number of changes `n`, set beside `cost cleared - cost given`.
    Lower bound: `2`. The attaining steps remove `(0, 1)`, then identify `0` with `1`. -/
theorem cleared_minimum :
    cost cleared = cost given + 2 ∧
      ReachFrom given 2 cleared ∧
      ∀ n, ReachFrom given n cleared → 2 ≤ n := by
  refine ⟨cost_gap, reach_cleared, ?_⟩
  intro n h
  cases n with
  | zero =>
      exact False.elim ((by decide : given ≠ cleared) h)
  | succ n1 =>
      cases n1 with
      | zero =>
          rcases h with ⟨u, k, hu, hk, ht⟩
          subst hu
          exact False.elim ((not_in_one k hk) ht.symm)
      | succ n2 =>
          have _ := h
          exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n2))

/-- Swap `0` and `1`. Every other numeral stays. -/
def swap01 (t : Nat) : Nat :=
  if t = 0 then 1 else if t = 1 then 0 else t

def rename01 (s : St) : St where
  n := s.n
  atoms := s.atoms.map fun p => (swap01 p.1, swap01 p.2)
  a := swap01 s.a
  b := swap01 s.b

theorem rename_given : rename01 given = swappedAtom := rfl

theorem rename_preserves_cost : cost (rename01 given) = cost given := rfl

theorem add_bra_step : isStep5 given (Kind.addAssertion 1 0) := by
  unfold isStep5
  decide

theorem perform_add_bra : perform given (Kind.addAssertion 1 0) = begunBra := rfl

theorem remove_bra_step : isStep5 begunBra (Kind.remove 1 0) := by
  unfold isStep5
  decide

theorem perform_remove_bra : perform begunBra (Kind.remove 1 0) = given := rfl

/-- Removing `bra` from the two-assertion beginning is a fifth change onto `given`. -/
theorem removing_bra_is_a_step :
    isStep5 begunBra (Kind.remove 1 0) ∧ perform begunBra (Kind.remove 1 0) = given :=
  ⟨remove_bra_step, perform_remove_bra⟩

theorem reach_bra : ReachFrom given 1 begunBra :=
  ⟨given, Kind.addAssertion 1 0, rfl, add_bra_step, perform_add_bra.symm⟩

theorem reach_back : ReachFrom begunBra 1 given :=
  ⟨begunBra, Kind.remove 1 0, rfl, remove_bra_step, perform_remove_bra.symm⟩

/-- The two beginnings reach each other in one change. A return by removing `bra` is a step. -/
theorem no_return_fails :
    ReachFrom given 1 begunBra ∧ ReachFrom begunBra 1 given :=
  ⟨reach_bra, reach_back⟩

theorem cycle2_given : ReachFrom given 2 given :=
  ⟨begunBra, Kind.remove 1 0, reach_bra, remove_bra_step, perform_remove_bra.symm⟩

theorem length_not_unique : ReachFrom given 0 given ∧ ReachFrom given 2 given :=
  ⟨rfl, cycle2_given⟩

theorem size_can_fall : size bare + 1 = size given ∧ ReachFrom given 1 bare :=
  ⟨rfl, reach_bare⟩

theorem step_names_stay_merged (s : St) (k : Kind) (hab : s.a = s.b) :
    (perform s k).a = (perform s k).b := by
  cases k with
  | addTerm => exact hab
  | addAssertion _ _ => exact hab
  | remove _ _ => exact hab
  | identify _ _ =>
      show merge _ _ s.a = merge _ _ s.b
      rw [hab]

theorem reach_names_stay_merged {s t : St} {n : Nat}
    (h : ReachFrom s n t) (hab : s.a = s.b) : t.a = t.b := by
  induction n generalizing t with
  | zero =>
      subst h
      exact hab
  | succ n ih =>
      rcases h with ⟨u, k, hu, hk, ht⟩
      have _ := hk
      have huab : u.a = u.b := ih hu
      rw [ht]
      exact step_names_stay_merged u k huab

theorem merged_never_given {n : Nat} (h : ReachFrom cleared n given) : False :=
  names_apart_given (reach_names_stay_merged h rfl)

def pairOn (s : St) (x y : Nat) : Bool :=
  decide (count s.atoms (x, y) ≠ 0)

def chainOk (s : St) (x y z : Nat) : Bool :=
  !(pairOn s x y && pairOn s y z) || pairOn s x z

/-- Passing on, checked on the two indices `0` and `1`. -/
def passesOnTwo (s : St) : Bool :=
  chainOk s 0 0 0 && chainOk s 0 0 1 && chainOk s 0 1 0 && chainOk s 0 1 1 &&
    chainOk s 1 0 0 && chainOk s 1 0 1 && chainOk s 1 1 0 && chainOk s 1 1 1

theorem passes_on_given : passesOnTwo given = true := rfl

theorem passes_on_fails_on_bra : passesOnTwo begunBra = false := rfl

theorem begun_bra_both_directions :
    count begunBra.atoms (0, 1) = 1 ∧ count begunBra.atoms (1, 0) = 1 ∧
      count begunBra.atoms (0, 0) = 0 ∧ count begunBra.atoms (1, 1) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem reach_two_plus : ReachFrom given 1 twoPlusTerm :=
  ⟨given, Kind.addTerm, rfl, add_term_given, rfl⟩

theorem step_bra_on_two_plus : isStep5 twoPlusTerm (Kind.addAssertion 1 0) := by
  unfold isStep5
  decide

theorem perform_bra_on_two_plus :
    perform twoPlusTerm (Kind.addAssertion 1 0) = threeBra := rfl

theorem reach_three_from_term : ReachFrom twoPlusTerm 1 threeBra :=
  ⟨twoPlusTerm, Kind.addAssertion 1 0, rfl, step_bra_on_two_plus, perform_bra_on_two_plus.symm⟩

theorem reach_three_from_bra : ReachFrom begunBra 1 threeBra :=
  ⟨begunBra, Kind.addTerm, rfl, trivial, rfl⟩

theorem two_plus_ne_bra : twoPlusTerm ≠ begunBra := by
  decide

theorem three_bra_cost_gap : cost threeBra = cost given + 2 := rfl

theorem not_three_bra_one (k : Kind) (_hk : isStep5 given k) : perform given k ≠ threeBra := by
  intro h
  cases k with
  | addTerm =>
      have hl := congrArg (fun s : St => s.atoms.length) h
      have h1 : (perform given Kind.addTerm).atoms.length = 1 := rfl
      have h2 : threeBra.atoms.length = 2 := rfl
      rw [h1, h2] at hl
      exact False.elim (Nat.succ_ne_zero 0 (Nat.succ.inj hl).symm)
  | addAssertion x y =>
      have hn := congrArg St.n h
      have h1 : (perform given (Kind.addAssertion x y)).n = 2 := rfl
      have h2 : threeBra.n = 3 := rfl
      rw [h1, h2] at hn
      exact False.elim (Nat.succ_ne_zero 0 (Nat.succ.inj (Nat.succ.inj hn)).symm)
  | remove x y =>
      have hn := congrArg St.n h
      have h1 : (perform given (Kind.remove x y)).n = 2 := rfl
      have h2 : threeBra.n = 3 := rfl
      rw [h1, h2] at hn
      exact False.elim (Nat.succ_ne_zero 0 (Nat.succ.inj (Nat.succ.inj hn)).symm)
  | identify u v =>
      have hn := congrArg St.n h
      have h1 : (perform given (Kind.identify u v)).n = 1 := rfl
      have h2 : threeBra.n = 3 := rfl
      rw [h1, h2] at hn
      exact False.elim (Nat.succ_ne_zero 1 (Nat.succ.inj hn).symm)

/-- Task: reach `threeBra` from `given`.
    Comparison class: `ReachFrom given n threeBra` on this carrier.
    Cost measure: the number of changes `n`, set beside `cost threeBra - cost given`.
    Lower bound: `2`. One route adds the third term, then `(1, 0)`. The other adds `(1, 0)`, then the term. -/
theorem three_bra_minimum :
    cost threeBra = cost given + 2 ∧
      ReachFrom given 2 threeBra ∧
      twoPlusTerm ≠ begunBra ∧
      ∀ n, ReachFrom given n threeBra → 2 ≤ n := by
  refine ⟨three_bra_cost_gap, ?_, two_plus_ne_bra, ?_⟩
  · exact ⟨twoPlusTerm, Kind.addAssertion 1 0, reach_two_plus, step_bra_on_two_plus,
      perform_bra_on_two_plus.symm⟩
  · intro n h
    cases n with
    | zero =>
        exact False.elim ((by decide : given ≠ threeBra) h)
    | succ n1 =>
        cases n1 with
        | zero =>
            rcases h with ⟨u, k, hu, hk, ht⟩
            subst hu
            exact False.elim ((not_three_bra_one k hk) ht.symm)
        | succ n2 =>
            have _ := h
            exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n2))

theorem routes_to_three_bra :
    ReachFrom given 1 twoPlusTerm ∧ ReachFrom twoPlusTerm 1 threeBra ∧
      ReachFrom given 1 begunBra ∧ ReachFrom begunBra 1 threeBra :=
  ⟨reach_two_plus, reach_three_from_term, reach_bra, reach_three_from_bra⟩

theorem remove_on_two_plus : isStep5 twoPlusTerm (Kind.remove 0 1) := by
  unfold isStep5
  decide

theorem perform_remove_on_two_plus : perform twoPlusTerm (Kind.remove 0 1) = threeBare := rfl

theorem reach_three_bare_from_term : ReachFrom twoPlusTerm 1 threeBare :=
  ⟨twoPlusTerm, Kind.remove 0 1, rfl, remove_on_two_plus, perform_remove_on_two_plus.symm⟩

theorem reach_three_bare_from_bare : ReachFrom bare 1 threeBare :=
  ⟨bare, Kind.addTerm, rfl, trivial, rfl⟩

theorem three_bare_cost_gap : cost threeBare = cost given + 2 := rfl

theorem bare_ne_two_plus : bare ≠ twoPlusTerm := by
  decide

theorem not_three_bare_one (k : Kind) (_hk : isStep5 given k) : perform given k ≠ threeBare := by
  intro h
  cases k with
  | addTerm =>
      have hl := congrArg (fun s : St => s.atoms.length) h
      have h1 : (perform given Kind.addTerm).atoms.length = 1 := rfl
      have h2 : threeBare.atoms.length = 0 := rfl
      rw [h1, h2] at hl
      exact False.elim (Nat.succ_ne_zero 0 hl)
  | addAssertion x y =>
      have hn := congrArg St.n h
      have h1 : (perform given (Kind.addAssertion x y)).n = 2 := rfl
      have h2 : threeBare.n = 3 := rfl
      rw [h1, h2] at hn
      exact False.elim (Nat.succ_ne_zero 0 (Nat.succ.inj (Nat.succ.inj hn)).symm)
  | remove x y =>
      have hn := congrArg St.n h
      have h1 : (perform given (Kind.remove x y)).n = 2 := rfl
      have h2 : threeBare.n = 3 := rfl
      rw [h1, h2] at hn
      exact False.elim (Nat.succ_ne_zero 0 (Nat.succ.inj (Nat.succ.inj hn)).symm)
  | identify u v =>
      have hn := congrArg St.n h
      have h1 : (perform given (Kind.identify u v)).n = 1 := rfl
      have h2 : threeBare.n = 3 := rfl
      rw [h1, h2] at hn
      exact False.elim (Nat.succ_ne_zero 1 (Nat.succ.inj hn).symm)

/-- Task: reach `threeBare` from `given`.
    Comparison class: `ReachFrom given n threeBare` on this carrier.
    Cost measure: the number of changes `n`, set beside `cost threeBare - cost given`.
    Lower bound: `2`. One route removes `(0, 1)`, then adds a term. The other adds a term, then removes `(0, 1)`. -/
theorem three_bare_minimum :
    cost threeBare = cost given + 2 ∧
      ReachFrom given 2 threeBare ∧
      bare ≠ twoPlusTerm ∧
      ∀ n, ReachFrom given n threeBare → 2 ≤ n := by
  refine ⟨three_bare_cost_gap, ?_, bare_ne_two_plus, ?_⟩
  · exact ⟨bare, Kind.addTerm, reach_bare, trivial, rfl⟩
  · intro n h
    cases n with
    | zero =>
        exact False.elim ((by decide : given ≠ threeBare) h)
    | succ n1 =>
        cases n1 with
        | zero =>
            rcases h with ⟨u, k, hu, hk, ht⟩
            subst hu
            exact False.elim ((not_three_bare_one k hk) ht.symm)
        | succ n2 =>
            have _ := h
            exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n2))

theorem routes_to_three_bare :
    ReachFrom given 1 bare ∧ ReachFrom bare 1 threeBare ∧
      ReachFrom given 1 twoPlusTerm ∧ ReachFrom twoPlusTerm 1 threeBare :=
  ⟨reach_bare, reach_three_bare_from_bare, reach_two_plus, reach_three_bare_from_term⟩

/-
Fifth row D19 says the two readings give the same cost; on this one bra-given
identification the costs differ. This file does not assign the row to another seed.
-/

/-- Sum reading of identifying the two names when `arb` and `bra` each have multiplicity one. -/
def sumLoop : Nat := 1 + 1

/-- Larger-of-the-two reading of that same identification. -/
def largerLoop : Nat := max 1 1

theorem readings_differ_on_one_bra : sumLoop ≠ largerLoop := by
  decide

/-- One remaining term plus the loop multiplicity. -/
def costOf (loopMult : Nat) : Nat := 1 + loopMult

theorem same_cost_fails_on_one_bra :
    costOf sumLoop = 3 ∧ costOf largerLoop = 2 ∧ costOf sumLoop ≠ costOf largerLoop := by
  decide

/-- Sum reading with `bra` absent: multiplicity of `arb` is one and of `bra` is zero. -/
def sumBare : Nat := 1 + 0

/-- Larger-of-the-two reading with `bra` absent. -/
def largerBare : Nat := max 1 0

theorem bare_readings_agree : sumBare = largerBare := by
  decide

end WitnessedDifference.H3DischargeFifth
