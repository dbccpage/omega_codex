/-!
Choice-free finite checks for the atlas spine manuscript and the claim ledger.
Empty import closure.
The fibre criterion stays at the action-sufficiency result.
Report-only acceptance stays at the report-acceptor floor.
Bell checks stay at the CHSH node.
The coboundary obstruction stays at the overlap node.
Manuscript prose, individual ledger rows, and change-log notes are not restated as checked identities.
-/

namespace AtlasSpineLinks

def report : Bool → Bool := fun _ => true

def answer : Bool → Bool := id

theorem post_keeps_equal_report (f : Bool → Bool) (x x' : Bool) (h : x = x') :
    f x = f x' :=
  congrArg f h

theorem same_report_blocks_two_answers (d : Bool → Bool) :
    ¬ (d true = true ∧ d true = false) := by
  intro h
  exact Bool.false_ne_true (h.1.symm.trans h.2).symm

theorem same_report_distinct_answers :
    report false = report true ∧ answer false ≠ answer true := by
  decide

theorem post_still_agrees (f : Bool → Bool) :
    f (report false) = f (report true) := by
  rfl

theorem disc_above_two : (3 : Nat) > 2 := by
  decide

theorem disc_not_above_four : ¬ ((3 : Nat) > 4) := by
  decide

def authorized (e m : Bool) : Bool := e && m

theorem mandate_blocks : authorized true false = false := by
  decide

theorem both_flags : authorized true true = true := by
  decide

def inA (n : Nat) : Bool := n == 0 || n == 1
def inB (n : Nat) : Bool := n == 1 || n == 2
def inC (n : Nat) : Bool := n == 0 || n == 2

theorem pairwise_overlaps :
    (inA 1 && inB 1) = true ∧ (inB 2 && inC 2) = true ∧ (inC 0 && inA 0) = true := by
  decide

theorem triple_empty :
    (inA 0 && inB 0 && inC 0) = false ∧
      (inA 1 && inB 1 && inC 1) = false ∧
      (inA 2 && inB 2 && inC 2) = false := by
  decide

def fibreAccept (reported ok : Bool) : Bool := !reported || ok

theorem occupied_rejected : fibreAccept true false = false := by
  decide

theorem unoccupied_accepted :
    fibreAccept false true = true ∧ fibreAccept false false = true := by
  decide

def sgn : Bool → Int
  | true => 1
  | false => -1

def chshScore (a0 a1 b0 b1 : Bool) : Int :=
  sgn a0 * (sgn b0 + sgn b1) + sgn a1 * (sgn b0 - sgn b1)

def chshOk (a0 a1 b0 b1 : Bool) : Bool :=
  let s := chshScore a0 a1 b0 b1
  (s == 2) || (s == -2)

theorem chsh_closed (a0 a1 b0 b1 : Bool) : chshOk a0 a1 b0 b1 = true := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

theorem score_344_above_two : (344 : Nat) > 2 * 125 := by
  decide

theorem score_14_above_two : (14 : Nat) > 2 * 5 := by
  decide

theorem fraction_344 : (4 * 125 - 344) / 2 = 78 ∧ (125 - 78) = 47 := by
  decide

theorem repair_344 : (2 : Nat) * 47 = 94 := by
  decide

theorem fraction_14 : (4 * 5 - 14) / 2 = 3 ∧ (5 - 3) = 2 := by
  decide

theorem repair_14 : (2 : Nat) * 2 = 4 := by
  decide

theorem nine_click : (9 : Nat) = 2 * 4 + 1 ∧ 9 - 2 * 4 = 1 := by
  decide

theorem nine_restricted : (9 : Nat) - 2 * 3 = 3 := by
  decide

theorem nine_not_even_small :
    (9 : Nat) ≠ 2 * 0 ∧ 9 ≠ 2 * 1 ∧ 9 ≠ 2 * 2 ∧ 9 ≠ 2 * 3 ∧ 9 ≠ 2 * 4 ∧
      2 * 5 > 9 ∧ 9 = 2 * 4 + 1 ∧ 9 % 2 = 1 := by
  decide

theorem eighteen_rays : (18 : Nat) = 2 * 9 := by
  decide

theorem star_gap : (2 : Nat) ≠ 0 := by
  decide

def hasCycle (e01 e12 e20 : Bool) : Bool := e01 && e12 && e20

theorem two_edges_open :
    hasCycle true true false = false ∧ hasCycle true false true = false ∧
      hasCycle false true true = false ∧ hasCycle true true true = true := by
  decide

theorem cover_three_short :
    (3 : Nat) < 4 ∧ (0 : Nat) < 1 ∧ 1 < 2 ∧ 2 < 3 ∧ (3 : Nat) > 2 := by
  decide

def jointCode (i : Nat) : Nat := if i < 6 then i else 0

theorem early_is_index (i : Nat) (h : i < 6) : jointCode i = i := by
  unfold jointCode
  rw [if_pos h]

theorem seventh_repeats : jointCode 6 = jointCode 0 := by
  decide

theorem product_is_six : (2 * 3 : Nat) = 6 ∧ (7 : Nat) > 6 := by
  decide

def alt (t : Nat) : Nat := t % 2

theorem alt_lag : alt 0 = alt 2 ∧ alt 1 = alt 3 ∧ alt 0 ≠ alt 1 := by
  decide

theorem budget_examples :
    ((3 + 2 : Nat) ≤ 5) ∧ ((4 + 1 : Nat) = 3 + 2) ∧ ((2 * (1 + 1) : Nat) = 4) ∧
      ((3 * 3 : Nat) = 9) ∧ (min 4 2 = 2) := by
  decide

theorem slide (x y z : Int) : (x - y) + (y - z) = x - z := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [← Int.add_assoc (x + -y) y (-z)]
  rw [Int.add_assoc x (-y) y]
  rw [Int.add_left_neg y]
  rw [Int.add_zero]

theorem cancel_pair (x y : Int) : (x - y) + (y - x) = 0 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [← Int.add_assoc (x + -y) y (-x)]
  rw [Int.add_assoc x (-y) y]
  rw [Int.add_left_neg y]
  rw [Int.add_zero]
  rw [Int.add_right_neg]

theorem triangle_telescopes (a b c : Int) : (b - a) + (c - b) + (a - c) = 0 := by
  rw [Int.add_assoc]
  rw [Int.add_comm (c - b) (a - c)]
  rw [← Int.add_assoc]
  rw [slide b a c]
  exact cancel_pair b c

theorem filled_triangle : ((0 : Int) + 0 + 0) = 0 := by
  decide

theorem unfilled_cycle : (1 : Int) ≠ 0 := by
  decide

theorem stale_cancel : ((1 : Int) + (-1)) = 0 := by
  decide

def statusSum : Nat :=
  1816 + 4582 + 1394 + 1296 + 1347 + 49 + 166 + 599 + 725 + 1043 + 330 + 229 + 27109 + 95 + 1

theorem status_total : statusSum = 40781 := by
  decide

theorem review_owed_not_total : (27109 : Nat) ≠ 40781 := by
  decide

theorem rust_replay_row : (1 : Nat) ≠ 40781 := by
  decide

theorem lean_replay_related : (599 + 725 : Nat) = 1324 := by
  decide

theorem changelog_headings : (111 : Nat) ≠ 40781 := by
  decide

theorem state_pair_cases : (2 ^ 16 : Nat) = 65536 ∧ (2 : Nat) < 3 := by
  decide

end AtlasSpineLinks