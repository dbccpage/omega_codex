/-! Source slices and target mappings are recorded in the companion proof table. -/
namespace Reasoning.SwapCycleEvidence

inductive ExtendedEvent : Type where
  | supply : ExtendedEvent
  | addData : ExtendedEvent
  | addForm : ExtendedEvent
  | addInstance : ExtendedEvent
  | addRule : ExtendedEvent
  | addSeparation : ExtendedEvent
  | swap : ExtendedEvent
  deriving DecidableEq, Repr

structure MiniRegime where
  nData : Nat
  instances : List (Nat × Nat)
  deriving DecidableEq, Repr

def transposition (i j x : Nat) : Nat :=
  if x = i then j else if x = j then i else x

theorem transposition_involutive (i j x : Nat) :
    transposition i j (transposition i j x) = x := by
  dsimp [transposition]
  split <;> rename_i h1
  · split <;> rename_i h2
    · subst_vars; rfl
    · split <;> rename_i h3
      · subst_vars; rfl
      · contradiction
  · split <;> rename_i h2
    · split <;> rename_i h3
      · subst_vars; rfl
      · contradiction
    · rfl

def swapStep (r : MiniRegime) (i j : Nat) : MiniRegime :=
  { nData := r.nData,
    instances := r.instances.map (fun p => (transposition i j p.1, transposition i j p.2)) }

theorem swap_regime_involutive (r : MiniRegime) (i j : Nat) :
    swapStep (swapStep r i j) i j = r := by
  cases r with | mk nData insts =>
  dsimp [swapStep]
  congr 1
  induction insts with
  | nil => rfl
  | cons head tail ih =>
      dsimp [List.map]
      rw [transposition_involutive i j head.1, transposition_involutive i j head.2]
      rw [ih]

def r0 : MiniRegime := { nData := 2, instances := [(0, 1)] }

def r1 : MiniRegime := swapStep r0 0 1

theorem r1_instances_eval : r1.instances = [(1, 0)] := by
  dsimp [r1, r0, swapStep, transposition]
  decide

theorem r0_ne_r1 : r0 ≠ r1 := by
  intro h_eq
  have h_inst : r0.instances = r1.instances := by rw [h_eq]
  dsimp [r0] at h_inst
  rw [r1_instances_eval] at h_inst
  revert h_inst
  decide

theorem swap_returns_to_r0 : swapStep r1 0 1 = r0 := by
  dsimp [r1]
  exact swap_regime_involutive r0 0 1

structure DirectedEdge where
  src : MiniRegime
  dst : MiniRegime
  deriving DecidableEq, Repr

abbrev Chain1 := List (DirectedEdge × Int)

def boundaryAt (c : Chain1) (v : MiniRegime) : Int :=
  c.foldl (fun acc (e, w) =>
    acc + (if v = e.dst then w else 0) - (if v = e.src then w else 0)
  ) 0

def isCycle (c : Chain1) : Prop :=
  ∀ v, boundaryAt c v = 0

def gamma2 : Chain1 :=
  [ (⟨r0, r1⟩, 1), (⟨r1, r0⟩, 1) ]

theorem gamma2_is_cycle : isCycle gamma2 := by
  intro v
  dsimp [gamma2, boundaryAt]
  omega

theorem z1_extended_nontrivial :
    ∃ (c : Chain1), c ≠ [] ∧ isCycle c ∧ (∀ (p : DirectedEdge × Int), p ∈ c → p.1.src ≠ p.1.dst ∧ p.2 ≠ 0) := by
  refine ⟨gamma2, ?_, gamma2_is_cycle, ?_⟩
  · intro h_nil
    cases h_nil
  · intro p hp
    cases hp with
    | head =>
        exact ⟨r0_ne_r1, by decide⟩
    | tail _ hp2 =>
        cases hp2 with
        | head =>
            exact ⟨Ne.symm r0_ne_r1, by decide⟩
        | tail _ hp3 =>
            cases hp3

def Isomorphic (a b : MiniRegime) : Prop :=
  a.nData = b.nData ∧
  ∃ (pi : Nat → Nat) (inv : Nat → Nat),
    (∀ x, inv (pi x) = x) ∧
    (∀ x, pi (inv x) = x) ∧
    b.instances = a.instances.map (fun p => (pi p.1, pi p.2))

theorem swap_step_isomorphic (r : MiniRegime) :
    Isomorphic r (swapStep r 0 1) := by
  dsimp [Isomorphic]
  refine ⟨rfl, transposition 0 1, transposition 0 1, ?_, ?_, rfl⟩
  · intro x
    exact transposition_involutive 0 1 x
  · intro x
    exact transposition_involutive 0 1 x

theorem quotient_cycle_collapse (q : MiniRegime → Nat)
    (h_iso : ∀ a b, Isomorphic a b → q a = q b) :
    q r0 = q r1 := by
  have h_iso_r0_r1 := swap_step_isomorphic r0
  dsimp [r1]
  exact h_iso r0 (swapStep r0 0 1) h_iso_r0_r1

def presentationSignCochain (_ : DirectedEdge) : Int := 1

def descendedCoboundary (P : Nat → Int) (q : MiniRegime → Nat) (e : DirectedEdge) : Int :=
  P (q e.dst) - P (q e.src)

theorem presentation_quotient_obstruction
    (q : MiniRegime → Nat)
    (h_iso : ∀ a b, Isomorphic a b → q a = q b)
    (P : Nat → Int) :
    presentationSignCochain ⟨r0, r1⟩ - descendedCoboundary P q ⟨r0, r1⟩ = 1 := by
  dsimp [presentationSignCochain, descendedCoboundary]
  have h_eq : q r1 = q r0 := by
    have h := quotient_cycle_collapse q h_iso
    exact h.symm
  rw [h_eq]
  omega

def mu1 : ExtendedEvent → Nat
  | ExtendedEvent.supply => 0
  | ExtendedEvent.addData => 1
  | ExtendedEvent.addForm => 1
  | ExtendedEvent.addInstance => 1
  | ExtendedEvent.addRule => 1
  | ExtendedEvent.addSeparation => 1
  | ExtendedEvent.swap => 0

def cumulativeCost (c : ExtendedEvent → Nat) : List ExtendedEvent → Nat
  | [] => 0
  | e :: es => c e + cumulativeCost c es

def cumulativeMu1 (es : List ExtendedEvent) : Nat := cumulativeCost mu1 es

def mu2 : ExtendedEvent → Nat
  | ExtendedEvent.supply => 0
  | ExtendedEvent.addData => 1
  | ExtendedEvent.addForm => 1
  | ExtendedEvent.addInstance => 1
  | ExtendedEvent.addRule => 1
  | ExtendedEvent.addSeparation => 1
  | ExtendedEvent.swap => 1

def cumulativeMu2 (es : List ExtendedEvent) : Nat := cumulativeCost mu2 es

def cycle2Events : List ExtendedEvent :=
  [ExtendedEvent.swap, ExtendedEvent.swap]

theorem cycle2_mu1_circulation_zero : cumulativeMu1 cycle2Events = 0 := by
  dsimp [cycle2Events, cumulativeMu1, cumulativeCost, mu1]

theorem cycle2_mu2_circulation_strictly_positive :
    cumulativeMu2 cycle2Events = 2 := by
  dsimp [cycle2Events, cumulativeMu2, cumulativeCost, mu2]
/-- Supply has zero operational price in the pinned grammar. The two swaps each cost one. -/
theorem event_prices (e : ExtendedEvent) :
    (mu2 e = if e = .supply then 0 else 1) ∧
    cumulativeMu1 cycle2Events = 0 ∧ cumulativeMu2 cycle2Events = 2 := by
  cases e <;> decide

end Reasoning.SwapCycleEvidence
