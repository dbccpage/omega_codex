/-!
Choice-free finite checks for papers 004 through 008.
Empty import closure.
The kernel join stays at KernelJoin.
The fibre criterion stays at the action-sufficiency result.
Campaign notes and the full coarse-rule search are not restated.
-/

namespace Papers004to008

theorem reserve_same_sum :
    ((80 : Int) + 20 = 100) ∧ ((120 : Int) + (-20) = 100) ∧
      ((80 : Int) + 20 = (120 : Int) + (-20)) := by
  decide

theorem reserve_sign_split :
    ((0 : Int) ≤ 80 ∧ (0 : Int) ≤ 20) ∧ ¬ ((0 : Int) ≤ 120 ∧ (0 : Int) ≤ -20) := by
  decide

theorem sum_does_not_fix_nonneg (d : Int → Bool)
    (h : ∀ a b : Int, d (a + b) = true ↔ (0 ≤ a ∧ 0 ≤ b)) : False := by
  have hAgree : (80 : Int) + 20 = (120 : Int) + (-20) := reserve_same_sum.2.2
  have hPos : d ((80 : Int) + 20) = true := (h 80 20).mpr reserve_sign_split.1
  have hNot : d ((120 : Int) + (-20)) ≠ true := by
    intro ht
    exact reserve_sign_split.2 ((h 120 (-20)).mp ht)
  rw [hAgree] at hPos
  exact hNot hPos

def idx3 (l c r : Bool) : Nat :=
  (if l then 4 else 0) + (if c then 2 else 0) + (if r then 1 else 0)

def on (rule : Nat) (l c r : Bool) : Bool :=
  decide ((rule / (2 ^ idx3 l c r)) % 2 = 1)

def step4 (rule : Nat) (a b c d e f : Bool) : Bool × Bool × Bool × Bool :=
  (on rule a b c, on rule b c d, on rule c d e, on rule d e f)

def step2 (rule : Nat) (a b c d : Bool) : Bool × Bool :=
  (on rule a b c, on rule b c d)

def evolve (rule : Nat) (a b c d e f : Bool) : Bool × Bool :=
  let (w, x, y, z) := step4 rule a b c d e f
  step2 rule w x y z

def futOr (rule : Nat) (a b c d e f : Bool) : Bool :=
  let (x, y) := evolve rule a b c d e f
  x || y

theorem rule30_same_key :
    ((false || false, false || true, false || false) : Bool × Bool × Bool) =
      (false || false, true || false, false || false) := by
  rfl

theorem rule30_futures :
    futOr 30 false false false true false false = true ∧
      futOr 30 false false true false false false = false := by
  decide

theorem rule110_same_key :
    ((false || false, false || true, false || true) : Bool × Bool × Bool) =
      (false || false, true || false, true || false) := by
  rfl

theorem rule110_futures :
    futOr 110 false false false true false true = true ∧
      futOr 110 false false true false true false = false := by
  decide

theorem rule90_left_commutes (a b c d e f : Bool) :
    (evolve 90 a b c d e f).1 = on 90 a c e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem rule90_flip_left (a b c d e f : Bool) :
    !((evolve 90 a b c d e f).1) = on 165 (!a) (!c) (!e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

def pop3 (a b c : Bool) : Nat :=
  (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)

theorem eight_graphs : 2 * 2 * 2 = 8 := by
  decide

theorem pop_image :
    pop3 false false false = 0 ∧ pop3 true false false = 1 ∧
      pop3 true true false = 2 ∧ pop3 true true true = 3 ∧
      ∀ a b c : Bool, pop3 a b c ≤ 3 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro a b c
  cases a <;> cases b <;> cases c <;> decide

def connected (a b c : Bool) : Bool :=
  decide (pop3 a b c ≥ 2)

theorem count_refines_connected (a b c d e f : Bool)
    (h : pop3 a b c = pop3 d e f) :
    connected a b c = connected d e f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    first | rfl | cases h

theorem connected_misses_count :
    pop3 false false false = 0 ∧ pop3 true false false = 1 ∧
      connected false false false = connected true false false ∧
      pop3 false false false ≠ pop3 true false false := by
  decide

def edge01 (a _b _c : Bool) : Bool := a

theorem count_misses_edge :
    pop3 true false false = pop3 false true false ∧
      edge01 true false false ≠ edge01 false true false := by
  decide

theorem edge_misses_count :
    edge01 true false false = edge01 true true false ∧
      pop3 true false false ≠ pop3 true true false := by
  decide

def par3 (a b c : Bool) : Nat := pop3 a b c % 2

theorem count_refines_par (a b c d e f : Bool)
    (h : pop3 a b c = pop3 d e f) :
    par3 a b c = par3 d e f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    first | rfl | cases h

theorem par_misses_count :
    par3 false false false = par3 true true false ∧
      pop3 false false false ≠ pop3 true true false := by
  decide

def reachable (a b c d e f : Bool) : Bool :=
  (a == d && b == e && c == f) ||
    (a == d && b == f && c == e) ||
    (a == f && b == e && c == d) ||
    (a == e && b == d && c == f) ||
    (a == e && b == f && c == d) ||
    (a == f && b == d && c == e)

theorem iso_iff_count (a b c d e f : Bool) :
    reachable a b c d e f = true ↔ pop3 a b c = pop3 d e f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem common_constant (g : Bool → Bool → Bool → Nat)
    (hP : ∀ a b c d e f : Bool, pop3 a b c = pop3 d e f → g a b c = g d e f)
    (hE : ∀ a b c d e f : Bool, edge01 a b c = edge01 d e f → g a b c = g d e f) :
    ∀ a b c : Bool, g a b c = g false false false := by
  intro a b c
  cases a <;> cases b <;> cases c
  · rfl
  · exact (hP false false true false true false (by decide)).trans
      (hE false true false false false false rfl)
  · exact hE false true false false false false rfl
  · exact (hP false true true true true false (by decide)).trans
      ((hE true true false true false false rfl).trans
        ((hP true false false false true false (by decide)).trans
          (hE false true false false false false rfl)))
  · exact (hP true false false false true false (by decide)).trans
      (hE false true false false false false rfl)
  · exact (hE true false true true false false rfl).trans
      ((hP true false false false true false (by decide)).trans
        (hE false true false false false false rfl))
  · exact (hE true true false true false false rfl).trans
      ((hP true false false false true false (by decide)).trans
        (hE false true false false false false rfl))
  · exact (hE true true true true false false rfl).trans
      ((hP true false false false true false (by decide)).trans
        (hE false true false false false false rfl))

theorem common_one_block (g : Bool → Bool → Bool → Nat)
    (hP : ∀ a b c d e f : Bool, pop3 a b c = pop3 d e f → g a b c = g d e f)
    (hE : ∀ a b c d e f : Bool, edge01 a b c = edge01 d e f → g a b c = g d e f)
    (a b c d e f : Bool) :
    g a b c = g d e f :=
  (common_constant g hP hE a b c).trans (common_constant g hP hE d e f).symm

def symPop (a b c d e f : Bool) : Nat :=
  pop3 (a != d) (b != e) (c != f)

theorem sym_attains :
    symPop false false false true false false = 1 ∧
      symPop false false false true true false = 2 ∧
      symPop false false false true true true = 3 := by
  decide

theorem sym_between (a b c d e f : Bool) (h : (a, b, c) ≠ (d, e, f)) :
    symPop a b c d e f = 1 ∨ symPop a b c d e f = 2 ∨ symPop a b c d e f = 3 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (by decide))
      | exact absurd rfl h

def signed (a b c d e f : Bool) : Int :=
  (pop3 d e f : Int) - (pop3 a b c : Int)

theorem signed_not_from_sym :
    symPop false false false true false false = symPop true true true true true false ∧
      signed false false false true false false = 1 ∧
      signed true true true true true false = -1 := by
  decide

theorem sym_fixes_signed_parity (a b c d e f : Bool) :
    signed a b c d e f % 2 = (symPop a b c d e f : Int) % 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

abbrev Mark := Unit

structure Reading where
  interp : Mark → Bool

def readFalse : Reading := ⟨fun _ => false⟩
def readTrue : Reading := ⟨fun _ => true⟩

theorem no_shared_reading :
    ¬ ∃ f : Mark → Bool, ∀ K : Reading, ∀ e : Mark, f e = K.interp e := by
  intro h
  rcases h with ⟨f, hf⟩
  have h1 : f () = false := hf readFalse ()
  have h2 : f () = true := hf readTrue ()
  rw [h1] at h2
  cases h2

theorem selection_supplies_reading (select : Mark → Reading) :
    ∃ f : Mark → Bool, ∀ e : Mark, f e = (select e).interp e :=
  ⟨fun e => (select e).interp e, fun _ => rfl⟩

structure OpCarrier where
  Sem : Type
  interp : Mark → Sem
  op : Sem → Sem → Sem
  accept : Sem → Prop

structure Transport (H A : OpCarrier) where
  map : H.Sem → A.Sem
  preserves_interp : ∀ e, map (H.interp e) = A.interp e
  preserves_op : ∀ x y, map (H.op x y) = A.op (map x) (map y)
  preserves_accept : ∀ x, H.accept x → A.accept (map x)

def hostAccept : OpCarrier where
  Sem := Unit
  interp := fun _ => ()
  op := fun _ _ => ()
  accept := fun _ => True

def hostReject : OpCarrier where
  Sem := Unit
  interp := fun _ => ()
  op := fun _ _ => ()
  accept := fun _ => False

theorem same_interp (e : Mark) : hostAccept.interp e = hostReject.interp e := rfl

theorem accept_blocks_transport : Transport hostAccept hostReject → False := by
  intro T
  exact T.preserves_accept () trivial

structure Comm (e : Mark) (H A : OpCarrier) where
  transport : Transport H A
  agrees : transport.map (H.interp e) = A.interp e

theorem no_comm_accept (e : Mark) : Comm e hostAccept hostReject → False := by
  intro c
  exact accept_blocks_transport c.transport

def hostOff : OpCarrier where
  Sem := Bool
  interp := fun _ => false
  op := fun _ _ => false
  accept := fun x => x = true

def hostNone : OpCarrier where
  Sem := Unit
  interp := fun _ => ()
  op := fun _ _ => ()
  accept := fun _ => False

def imageAccept (H A : OpCarrier) : Prop :=
  ∀ e, H.accept (H.interp e) → A.accept (A.interp e)

def imageOp (H A : OpCarrier) : Prop :=
  ∀ e e' e'', H.op (H.interp e) (H.interp e') = H.interp e'' →
    A.op (A.interp e) (A.interp e') = A.interp e''

theorem off_image_accept : imageAccept hostOff hostNone := by
  intro _ h
  cases h

theorem off_image_op : imageOp hostOff hostNone := by
  intro _ _ _ _
  rfl

theorem off_image_no_transport : Transport hostOff hostNone → False := by
  intro T
  exact T.preserves_accept true rfl

theorem image_gap :
    imageAccept hostOff hostNone ∧ imageOp hostOff hostNone ∧
      (Transport hostOff hostNone → False) :=
  ⟨off_image_accept, off_image_op, off_image_no_transport⟩

inductive Term
  | contact
  | noise
  deriving DecidableEq

structure Ev where
  carrier : Option Unit
  gauge : Option Unit
  transport : Option Unit
  replay : Option Unit

structure Termz where
  step : Ev → Term
  contactNeedsAll : ∀ E, step E = Term.contact →
    E.carrier.isSome ∧ E.gauge.isSome ∧ E.transport.isSome ∧ E.replay.isSome

def raw (e : Unit) : Ev := ⟨some e, none, none, none⟩

theorem raw_not_contact (t : Termz) (e : Unit) : t.step (raw e) ≠ Term.contact := by
  intro hc
  have hall := t.contactNeedsAll (raw e) hc
  have hg : (raw e).gauge.isSome = true := hall.2.1
  cases hg

end Papers004to008