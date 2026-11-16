/-!
Choice-free finite checks for paper 002.
Empty import closure. The fixed-bit side bound stays at SideRecordMinimum.
The source image decoder is not ported.
-/

namespace Paper002Institutions

inductive Status where
  | found
  | noAdmitted
  | certifiedDistinct
  deriving DecidableEq

def boundedSearch : List Bool -> Status
  | [] => .noAdmitted
  | b :: rest => if b then .found else boundedSearch rest

theorem failed_pair_is_not_a_certificate :
    boundedSearch [false, false] = .noAdmitted := by
  decide

theorem empty_search_is_not_certified :
    boundedSearch [] ≠ .certifiedDistinct := by
  decide

theorem found_outside_a_failed_prefix :
    boundedSearch [false, false] = .noAdmitted ∧
      boundedSearch [false, false, true] = .found := by
  decide

theorem relative_non_identification {P V : Type} (admitted : P -> P -> Prop) (J : P -> V)
    (preserves : ∀ a b, admitted a b → J a = J b)
    (a b : P) (separates : J a ≠ J b) : ¬ admitted a b := by
  intro h
  exact separates (preserves a b h)

def bitAdmitted (a b : Bool) : Prop := a = b

theorem bool_values_separate : ¬ bitAdmitted true false :=
  relative_non_identification bitAdmitted id (fun _ _ h => h) true false (by decide)

def separateStatus (verified : Bool) (left right : Nat) : Status :=
  if !verified then .noAdmitted
  else if left != right then .certifiedDistinct
  else .noAdmitted

theorem unverified_is_not_certified :
    separateStatus false 1 2 = .noAdmitted := by
  decide

theorem verified_difference_is_certified :
    separateStatus true 1 2 = .certifiedDistinct := by
  decide

theorem verified_equality_is_not_certified :
    separateStatus true 1 1 = .noAdmitted := by
  decide

def findAnswer : List (Nat × Nat) -> Nat -> Option Nat
  | [], _ => none
  | (y, z) :: rest, y' => if Nat.beq y y' then some z else findAnswer rest y'

def consistent : List (Nat × Nat) -> Bool
  | [] => true
  | (y, z) :: rest =>
      consistent rest &&
        match findAnswer rest y with
        | none => true
        | some z' => Nat.beq z z'

theorem consistent_tail (y z : Nat) (rest : List (Nat × Nat))
    (h : consistent ((y, z) :: rest) = true) : consistent rest = true := by
  unfold consistent at h
  simp [Bool.and_eq_true] at h
  exact h.1

theorem stored_answer_agrees (y z : Nat) (rest : List (Nat × Nat))
    (h : consistent ((y, z) :: rest) = true) :
    findAnswer rest y = none ∨ findAnswer rest y = some z := by
  unfold consistent at h
  simp [Bool.and_eq_true] at h
  cases hFind : findAnswer rest y with
  | none => exact Or.inl rfl
  | some z' =>
      simp [hFind] at h
      exact Or.inr (congrArg some h.2.symm)

theorem nat_beq_refl : ∀ y : Nat, Nat.beq y y = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

theorem lookup_head (y z : Nat) (rest : List (Nat × Nat)) :
    findAnswer ((y, z) :: rest) y = some z := by
  unfold findAnswer
  rw [nat_beq_refl y]
  rfl

theorem collision_blocks {Y Z : Type} (C : Nat -> Y) (q : Nat -> Z) (d : Y -> Z)
    (x x' : Nat) (same : C x = C x') (hx : d (C x) = q x) (hx' : d (C x') = q x') :
    q x = q x' := by
  rw [← hx, ← hx', same]

def voteRows : List (Nat × Nat) := [(2, 0), (2, 1)]

theorem vote_count_inconsistent : consistent voteRows = false := by
  decide

structure Bit3 where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

def nbit : Bool -> Nat
  | false => 0
  | true => 1

def sum3 (x : Bit3) : Nat := nbit x.a + nbit x.b + nbit x.c

def pack (x : Bit3) : Nat := nbit x.a + 2 * nbit x.b + 4 * nbit x.c

def oneA : Bit3 := ⟨true, false, false⟩
def oneB : Bit3 := ⟨false, true, false⟩

theorem same_sum_different_order :
    sum3 oneA = sum3 oneB ∧ pack oneA ≠ pack oneB := by
  decide

theorem profile_splits {X Y Z : Type} (C : X -> Y) (q1 q2 : X -> Z) (x x' : X) :
    (C x = C x' → q1 x = q1 x' ∧ q2 x = q2 x') ↔
      ((C x = C x' → q1 x = q1 x') ∧ (C x = C x' → q2 x = q2 x')) := by
  constructor
  · intro h
    exact And.intro (fun hc => (h hc).1) (fun hc => (h hc).2)
  · intro h hc
    exact And.intro (h.1 hc) (h.2 hc)

def constTrue (_ : Bool) : Bool := true

theorem profile_not_constant :
    constTrue false = constTrue true ∧ false ≠ true := by
  decide

def chainSat (t0 t1 t2 : Bool) : Bool :=
  (t0 == t1) && (t1 == t2) && (t2 != t0)

theorem joint_chain_empty (t0 t1 t2 : Bool) : chainSat t0 t1 t2 = false := by
  cases t0 <;> cases t1 <;> cases t2 <;> rfl

def pair01 (t0 t1 t2 : Bool) : Bool := (t0 == t1) && (t1 == t2)
def pair02 (t0 t1 t2 : Bool) : Bool := (t0 == t1) && (t2 != t0)
def pair12 (t0 t1 t2 : Bool) : Bool := (t1 == t2) && (t2 != t0)

theorem pair_locals :
    pair01 false false false = true ∧
      pair02 false false true = true ∧
      pair12 false true true = true := by
  decide

theorem equality_cycle_false {A : Type} (a b c : A)
    (hab : a = b) (hbc : b = c) (hca : c ≠ a) : False :=
  hca (hab.trans hbc).symm

def containsN : List Nat -> Nat -> Bool
  | [], _ => false
  | y :: ys, a => (y == a) || containsN ys a

def inAll : List (List Nat) -> Nat -> Bool
  | [], _ => true
  | s :: rest, a => containsN s a && inAll rest a

theorem shutdown_in_both : inAll [[0, 1], [0, 2]] 0 = true := by
  decide

theorem repair_not_shared : inAll [[0, 1], [0, 2]] 1 = false := by
  decide

theorem opposed_actions_empty :
    inAll [[0], [1]] 0 = false ∧ inAll [[0], [1]] 1 = false := by
  decide

theorem in_all_implies_head (s : List Nat) (rest : List (List Nat)) (a : Nat)
    (h : inAll (s :: rest) a = true) : containsN s a = true := by
  unfold inAll at h
  simp [Bool.and_eq_true] at h
  exact h.1

theorem reasons_stay_distinct :
    inAll [[0, 1], [0, 2]] 0 = true ∧ (1 : Nat) ≠ 2 := by
  decide

def hits (axis : Nat) (pairs : List (Nat × Nat)) (v : Nat) : Bool :=
  pairs.any fun p => (if axis == 0 then p.1 else p.2) == v

def relEq : List (Nat × Nat) := [(0, 0), (1, 1)]
def relNeq : List (Nat × Nat) := [(0, 1), (1, 0)]

theorem projections_cover :
    hits 0 relEq 0 = true ∧ hits 0 relEq 1 = true ∧
      hits 1 relEq 0 = true ∧ hits 1 relEq 1 = true ∧
      hits 0 relNeq 0 = true ∧ hits 0 relNeq 1 = true ∧
      hits 1 relNeq 0 = true ∧ hits 1 relNeq 1 = true := by
  decide

structure Mandate where
  mid : Nat
  executor : Nat
  action : Nat
  expiry : Nat
  verified : Bool
  deriving DecidableEq

def permitted (action executor now : Nat) (m : Option Mandate) : Bool :=
  match m with
  | none => false
  | some k =>
      k.verified && k.mid != 0 && k.executor == executor &&
        k.action == action && decide (now < k.expiry)

def signed : Mandate := { mid := 1, executor := 1, action := 7, expiry := 20, verified := true }
def unsigned : Mandate := { signed with verified := false }

theorem missing_mandate_refuses : permitted 7 1 10 none = false := by
  decide

theorem unsigned_refuses : permitted 7 1 10 (some unsigned) = false := by
  decide

theorem signed_accepts : permitted 7 1 10 (some signed) = true := by
  decide

theorem wrong_action_refuses : permitted 7 1 10 (some signed) = true ∧ permitted 8 1 10 (some signed) = false := by
  decide

theorem wrong_executor_refuses : permitted 7 2 10 (some signed) = false := by
  decide

theorem expired_refuses : permitted 7 1 20 (some signed) = false := by
  decide

def reaches (step : Nat -> Option Nat) : Nat -> Nat -> Nat -> Bool
  | 0, start, target => start == target
  | fuel + 1, start, target =>
      if start == target then true
      else
        match step start with
        | none => false
        | some nxt => reaches step fuel nxt target

def pathBefore (n : Nat) : Option Nat :=
  if n == 0 then some 1 else if n == 1 then some 2 else none

def pathCut (n : Nat) : Option Nat :=
  if n == 1 then some 2 else none

def pathRepair (n : Nat) : Option Nat :=
  if n == 0 then some 3 else if n == 3 then some 2 else none

theorem cut_drops_reach :
    reaches pathBefore 4 0 2 = true ∧ reaches pathCut 4 0 2 = false := by
  decide

theorem repair_restores_reach : reaches pathRepair 4 0 2 = true := by
  decide

theorem archive_edge_remains :
    pathCut 1 = some 2 ∧ pathBefore 1 = some 2 := by
  decide

end Paper002Institutions




