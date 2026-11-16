/-!
Choice-free finite checks for paper 001.
Empty import closure. Each declared theorem is axiom-checked.
-/

namespace Paper001Contextual

abbrev Entry := Nat × Nat

def verifyFrom (h : Nat -> Nat -> Nat) : Nat -> List Entry -> Bool
  | _, [] => true
  | prev, (payload, recorded) :: rest =>
      (recorded == h prev payload) && verifyFrom h recorded rest

def tip (genesis : Nat) : List Entry -> Nat
  | [] => genesis
  | [e] => e.2
  | _ :: rest => tip genesis rest

theorem verify_append_left (h : Nat -> Nat -> Nat) (prev : Nat) (xs ys : List Entry)
    (hv : verifyFrom h prev (xs ++ ys) = true) : verifyFrom h prev xs = true := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk payload recorded =>
      simp only [List.cons_append, verifyFrom, Bool.and_eq_true] at hv |-
      exact And.intro hv.1 (ih recorded hv.2)

theorem prefix_verifies (h : Nat -> Nat -> Nat) (genesis n : Nat) (es : List Entry)
    (hv : verifyFrom h genesis es = true) : verifyFrom h genesis (es.take n) = true := by
  have hsplit : es = es.take n ++ es.drop n := (List.take_append_drop n es).symm
  rw [hsplit] at hv
  exact verify_append_left h genesis (es.take n) (es.drop n) hv

def hh (prev payload : Nat) : Nat := 2 * prev + payload + 1

def ledger : List Entry := [(5, 6), (7, 20)]

def completeAgainst (h : Nat -> Nat -> Nat) (genesis pinned : Nat) (es : List Entry) : Bool :=
  verifyFrom h genesis es && (tip genesis es == pinned)

theorem ledger_verifies : verifyFrom hh 0 ledger = true := by
  decide

theorem truncation_invisible : verifyFrom hh 0 (ledger.take 1) = true := by
  decide

theorem pinned_tip_separates :
    completeAgainst hh 0 20 ledger = true /\ completeAgainst hh 0 20 (ledger.take 1) = false := by
  decide

theorem tamper_detected : verifyFrom hh 0 [(5, 6), (8, 20)] = false := by
  decide

theorem internal_check_is_not_completeness :
    verifyFrom hh 0 ledger = true /\
    verifyFrom hh 0 (ledger.take 1) = true /\
    completeAgainst hh 0 20 ledger = true /\
    completeAgainst hh 0 20 (ledger.take 1) = false := by
  decide

theorem invariant_verdict_blind {C R : Type} (V : C -> R) (g : C -> C)
    (hinv : forall K, V (g K) = V K) (K : C) : V (g K) = V K :=
  hinv K

theorem invariant_export_blind {C X R : Type} (Exp : C -> X) (Vbar : X -> R) (g : C -> C)
    (hExp : forall K, Exp (g K) = Exp K) (K : C) :
    Vbar (Exp (g K)) = Vbar (Exp K) := by
  rw [hExp]

def relabel01 (n : Nat) : Nat :=
  if n = 0 then 1 else if n = 1 then 0 else n

def relabelCarrier (k : List Nat) : List Nat :=
  k.map relabel01

def firstIsZero (k : List Nat) : Bool :=
  match k with
  | [] => false
  | n :: _ => n == 0

theorem noninvariant_first_token_separates :
    Not (firstIsZero [0] = firstIsZero (relabelCarrier [0])) := by
  decide

def pin0 : Nat -> Nat -> Nat := fun _ _ => 0

theorem constant_hash_collides :
    completeAgainst pin0 0 0 [] = true /\
    completeAgainst pin0 0 0 [(7, 0)] = true := by
  decide

theorem constant_hash_histories_differ :
    Not (([] : List Entry) = [(7, 0)]) := by
  intro h
  cases h

def envelope (L initial : Nat) (residual : Nat -> Nat) : Nat -> Nat
  | 0 => initial
  | k + 1 => L * envelope L initial residual k + residual k

theorem envelope_step_bound (L initial : Nat) (residual err : Nat -> Nat)
    (h0 : err 0 <= initial)
    (hstep : forall k, err (k + 1) <= L * err k + residual k) :
    forall k, err k <= envelope L initial residual k := by
  intro k
  induction k with
  | zero =>
    exact h0
  | succ k ih =>
    exact Nat.le_trans (hstep k)
      (Nat.add_le_add_right (Nat.mul_le_mul_left L ih) (residual k))

theorem envelope_one_closed (initial eta k : Nat) :
    envelope 1 initial (fun _ => eta) k = initial + k * eta := by
  induction k with
  | zero =>
    unfold envelope
    rw [Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    rw [envelope, ih, Nat.one_mul, Nat.add_assoc, Nat.succ_mul]

theorem envelope_waiting_window (initial eta tolerance k : Nat)
    (h : initial + k * eta <= tolerance) :
    envelope 1 initial (fun _ => eta) k <= tolerance := by
  rw [envelope_one_closed]
  exact h

theorem window_four_inside :
    envelope 1 2 (fun _ => 3) 4 = 14 /\ envelope 1 2 (fun _ => 3) 4 <= 14 := by
  decide

theorem window_five_outside :
    envelope 1 2 (fun _ => 3) 5 = 17 /\ Not (envelope 1 2 (fun _ => 3) 5 <= 14) := by
  decide

theorem capacity_gap (nu c t defect remaining removed : Nat)
    (hc : c <= nu)
    (hdef : nu * t <= defect)
    (hrem : removed <= c * t)
    (hsplit : defect <= remaining + removed) :
    (nu - c) * t <= remaining /\ nu * t - c * t + c * t = nu * t := by
  have hct : c * t <= nu * t := Nat.mul_le_mul_right t hc
  have hsub : nu * t - c * t <= remaining := by
    have h1 : nu * t - c * t <= nu * t - removed := Nat.sub_le_sub_left hrem (nu * t)
    have h2 : nu * t - removed <= defect - removed := Nat.sub_le_sub_right hdef removed
    have h3 : defect - removed <= remaining := (Nat.sub_le_iff_le_add).mpr hsplit
    exact Nat.le_trans (Nat.le_trans h1 h2) h3
  refine And.intro ?_ (Nat.sub_add_cancel hct)
  rw [Nat.mul_sub_right_distrib]
  exact hsub

theorem capacity_example :
    (5 - 2) * 4 <= 12 :=
  (capacity_gap 5 2 4 20 12 8 (by decide) (by decide) (by decide) (by decide)).1

def runWord {S U : Type} (step : U -> S -> S) : List U -> S -> S
  | [], s => s
  | u :: us, s => runWord step us (step u s)

theorem report_stable_along_word {S U B : Type} (report : S -> B) (step : U -> S -> S)
    (h : forall u s t, report s = report t -> report (step u s) = report (step u t))
    (word : List U) (s t : S) (heq : report s = report t) :
    report (runWord step word s) = report (runWord step word t) := by
  induction word generalizing s t with
  | nil =>
    exact heq
  | cons u us ih =>
    exact ih (step u s) (step u t) (h u s t heq)

theorem fibers_iff_words {S U B : Type} (report : S -> B) (step : U -> S -> S) :
    (forall u s t, report s = report t -> report (step u s) = report (step u t)) <->
      (forall word s t, report s = report t ->
        report (runWord step word s) = report (runWord step word t)) := by
  constructor
  · intro h word s t heq
    exact report_stable_along_word report step h word s t heq
  · intro h u s t heq
    exact h [u] s t heq

theorem intertwining_preserves {S U B : Type}
    (report : S -> B) (step : U -> S -> S) (reduced : U -> B -> B)
    (h : forall u s, report (step u s) = reduced u (report s)) :
    forall u s t, report s = report t -> report (step u s) = report (step u t) := by
  intro u s t heq
  rw [h u s, h u t, heq]

abbrev K2 := Bool × Bool

def proj : K2 -> Bool := fun s => s.1

def swap : K2 -> K2 := fun s => (s.2, s.1)

theorem hidden_bit_is_next_report (s : K2) : proj (swap s) = s.2 := rfl

theorem swap_not_descends :
    Not (Exists fun f : Bool -> Bool => forall s, proj (swap s) = f (proj s)) := by
  intro hex
  rcases hex with ⟨f, hf⟩
  have h1 : false = f false := hf (false, false)
  have h2 : true = f false := hf (false, true)
  rw [← h1] at h2
  exact Bool.false_ne_true h2.symm

theorem same_report_differs_after_swap :
    proj (false, false) = proj (false, true) /\
    Not (proj (swap (false, false)) = proj (swap (false, true))) := by
  decide

structure Roles where
  proposer : Nat
  evaluator : Nat
  authorizer : Nat
  prose : Bool
  root : Option Nat

def hasNat (xs : List Nat) (r : Nat) : Bool :=
  xs.any (fun x => x == r)

def strictPass (g : Roles) (roots : List Nat) : Bool :=
  g.proposer != g.authorizer &&
  g.evaluator != g.authorizer &&
  g.proposer != g.evaluator &&
  !g.prose &&
  match g.root with
  | none => false
  | some r => hasNat roots r && r != g.proposer && r != g.evaluator

theorem self_proposer_refused :
    strictPass ⟨1, 2, 1, false, some 4⟩ [4] = false := by
  decide

theorem self_evaluator_refused :
    strictPass ⟨1, 2, 2, false, some 4⟩ [4] = false := by
  decide

theorem prose_refused :
    strictPass ⟨1, 2, 3, true, some 4⟩ [4] = false := by
  decide

theorem missing_root_refused :
    strictPass ⟨1, 2, 3, false, none⟩ [4] = false := by
  decide

theorem delegated_nats_pass :
    strictPass ⟨1, 2, 3, false, some 4⟩ [4] = true := by
  decide

theorem root_equals_proposer_refused :
    strictPass ⟨1, 2, 3, false, some 1⟩ [1] = false := by
  decide

theorem pass_leaves_action_unmarked :
    strictPass ⟨1, 2, 3, false, some 4⟩ [4] = true /\ ((1 == 0) = false) := by
  decide

def chainPass (steps : List Bool) : Bool :=
  match steps with
  | [] => true
  | b :: bs => b && chainPass bs

theorem chain_refuses_false (steps : List Bool) (h : false ∈ steps) : chainPass steps = false := by
  induction steps with
  | nil =>
    cases h
  | cons b bs ih =>
    cases b with
    | false =>
      unfold chainPass
      rfl
    | true =>
      unfold chainPass
      rw [Bool.true_and]
      apply ih
      cases h with
      | tail _ hmem =>
        exact hmem

end Paper001Contextual