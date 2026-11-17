/-
Choice-free finite checks for perception divergence cascades.
Empty import closure.
The fibre criterion stays at the action-sufficiency result.
Report-only acceptance stays at the report-acceptor floor.
The query budget stays at the query-budget result.
Actor names, flight stories, and assumption essays are not restated as checked identities.
-/

namespace PerceptionDivergence

abbrev Sig := Fin 4

def E (s : Sig) : Int :=
  5 - s.val

def reclass (theta : Nat) (s : Sig) : Sig :=
  if s.val < theta then 0 else s

def step (theta : Nat) (o : Sig) : Nat :=
  max theta (o.val + 1)

def theta (theta0 : Nat) (hist : List Sig) : Nat :=
  hist.foldl step theta0

def flights : List Sig :=
  [1, 2, 3]

def toSig (n : Nat) : Sig :=
  if h : n < 4 then ⟨n, h⟩ else 0

def natMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

def poolMax (a b c : Sig) : Sig :=
  toSig (natMax a.val (natMax b.val c.val))

def topReport (th : Nat) (a b c : Sig) : Sig :=
  reclass th (reclass th (poolMax a b c))

def gap (th : Nat) (a b c : Sig) : Int :=
  E (topReport th a b c) - E (poolMax a b c)

def dist (a b : Int) : Int :=
  if a ≤ b then b - a else a - b

theorem step_mono (th : Nat) (o : Sig) : th ≤ step th o :=
  Nat.le_max_left _ _

theorem theta_mono (hist : List Sig) : ∀ theta0, theta0 ≤ theta theta0 hist := by
  induction hist with
  | nil =>
    intro theta0
    exact Nat.le_refl _
  | cons o rest ih =>
    intro theta0
    exact Nat.le_trans (step_mono theta0 o) (ih (step theta0 o))

theorem drift :
    theta 1 [] = 1 ∧ theta 1 [1] = 2 ∧ theta 1 [1, 2] = 3 ∧ theta 1 flights = 4 := by
  decide

theorem gap_by_prefix :
    gap (theta 1 []) 3 3 0 = 0 ∧ gap (theta 1 [1]) 3 3 0 = 0 ∧
      gap (theta 1 [1, 2]) 3 3 0 = 0 ∧ gap (theta 1 flights) 3 3 0 = 3 := by
  decide

theorem identity_channel :
    ((0 : Nat) ≤ 1 ∧ 1 ≤ 2 ∧ 2 ≤ 3) ∧ (0 ≤ 0 ∧ 1 ≤ 1 ∧ 2 ≤ 2 ∧ 3 ≤ 3) := by
  decide

theorem zero_forces_constant {S R : Type} (pooled : S → Int) (report : S → R)
    (agg : R → Int) (h : ∀ s, agg (report s) - pooled s = 0)
    (s t : S) (hst : report s = report t) : pooled s = pooled t := by
  have hs : agg (report s) = pooled s := (Int.sub_eq_zero).mp (h s)
  have ht : agg (report t) = pooled t := (Int.sub_eq_zero).mp (h t)
  rw [hst] at hs
  exact hs.symm.trans ht

theorem challenger_gap : gap (theta 1 flights) 3 3 0 = 3 := by
  decide

theorem chain_residuals :
    gap 1 3 3 0 = 0 ∧ gap 4 3 3 0 = 3 ∧
      E (topReport 4 3 3 0) = 5 ∧ E (poolMax 3 3 0) = 2 := by
  decide

theorem no_drift_no_gap : ∀ a b c : Sig, gap 1 a b c = 0 := by
  decide

theorem gap_nonneg : ∀ th : Fin 6, ∀ a b c : Sig, 0 ≤ gap th.val a b c := by
  decide

theorem local_green :
    theta 1 flights = 4 ∧ ∀ s : Sig, reclass 4 (reclass 4 s) = reclass 4 s := by
  decide

theorem global_red :
    ¬ ∃ agg : Sig → Int, ∀ s : Sig, agg (reclass 4 s) - E s = 0 := by
  intro hex
  cases hex with
  | intro agg hall =>
    have hsame :=
      zero_forces_constant E (fun s : Sig => reclass 4 s) agg hall 0 3
        (by decide : reclass 4 (0 : Sig) = reclass 4 3)
    exact absurd hsame (by decide : E (0 : Sig) ≠ E 3)

theorem top_always_zero : ∀ a b c : Sig, reclass 4 (poolMax a b c) = 0 := by
  decide

theorem exp_spread : ∀ s t : Sig, dist (E s) (E t) ≤ 3 := by
  decide

theorem exp_attained : dist (E 0) (E 3) = 3 := by
  decide

theorem irreducible_two : ((3 + 1) / 2 : Int) = 2 := by
  decide

theorem collision_pair :
    reclass 4 (poolMax 0 0 0) = 0 ∧ reclass 4 (poolMax 1 0 0) = 0 ∧
      E (poolMax 0 0 0) = 5 ∧ E (poolMax 1 0 0) = 4 ∧ ((5 : Int) ≠ 4) := by
  decide

theorem unjustified_one :
    theta 1 [] = 1 ∧ theta 1 flights = 4 ∧ (3 ≠ (4 : Nat)) ∧ ((3 + 1 + 1 + 1 : Nat) = 6) := by
  decide

def shade : Sig → Sig
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 2

theorem biased_channel :
    E (shade 3) - E 3 = 1 ∧ shade 0 = 0 ∧ shade 1 = 0 ∧ shade 2 = 2 ∧ shade 3 = 2 ∧
      E 0 - E 1 = 1 ∧ E 2 - E 3 = 1 ∧ ((1 + 1) / 2 : Int) = 1 := by
  decide

theorem enum_bounds : (4 ^ 3 : Nat) ≤ 2 ^ 22 ∧ 2 ^ 22 < 4 ^ 12 := by
  decide

theorem cycle_returns : (4 + 1 = 5) ∧ (5 + 1 = 6) ∧ (6 ≠ 4) := by
  decide

def kstep (tau : List Nat) (d : Nat) : Nat :=
  (tau.filter (fun t => decide (t ≤ d))).length

def kiter (tau : List Nat) : Nat → Nat → Nat
  | 0, d => d
  | n + 1, d => kiter tau n (kstep tau d)

def cascade (tau : List Nat) : Nat :=
  kiter tau tau.length 0

theorem kstep_mono (tau : List Nat) {d d' : Nat} (h : d ≤ d') : kstep tau d ≤ kstep tau d' := by
  induction tau with
  | nil => exact Nat.le_refl _
  | cons t rest ih =>
    cases Nat.decLe t d with
    | isTrue h1 =>
      have h2 : t ≤ d' := Nat.le_trans h1 h
      simp [kstep, h1, h2]
      unfold kstep at ih
      exact ih
    | isFalse h1 =>
      cases Nat.decLe t d' with
      | isTrue h2 =>
        simp [kstep, h1, h2]
        exact Nat.le_succ_of_le ih
      | isFalse h2 =>
        simp [kstep, h1, h2]
        exact ih

theorem kstep_le (tau : List Nat) (d : Nat) : kstep tau d ≤ tau.length :=
  List.length_filter_le _ _

def room : List Nat :=
  [0, 0, 3, 3, 4]

theorem room_stalls : cascade room = 2 ∧ kstep room 2 = 2 := by
  decide

theorem room_tips : cascade (2 :: room) = 6 := by
  decide

theorem falsification_gap : room.length - cascade room = 3 := by
  decide

theorem tipping_one :
    cascade room ≠ room.length ∧ cascade (0 :: room) = 6 ∧ (0 :: room).length = 6 := by
  decide

def cascadeIndex (idx x : Int) : Int :=
  if idx ≤ -2 ∨ 2 ≤ idx then idx else idx + x

def cascadeAction (idx x : Int) : Int :=
  if idx ≤ -2 ∨ 2 ≤ idx then
    if 0 ≤ idx then 1 else -1
  else
    let v := idx + x
    if v = 0 then x else if 0 < v then 1 else -1

theorem bhw_hides :
    cascadeIndex 0 1 = 1 ∧ cascadeAction 0 1 = 1 ∧
      cascadeIndex 1 1 = 2 ∧ cascadeAction 1 1 = 1 ∧
      cascadeIndex 2 (-1) = 2 ∧ cascadeAction 2 (-1) = 1 ∧
      ((1 + 1 + (-1) + (-1) + (-1) + (-1) : Int) - 2 = -4) := by
  decide

end PerceptionDivergence