/-!
# Additive transport and the scream witness (Milestone 10.3)

Layer: formal distinction with an operational specification of a comparison; no
physical reading of the tally.

A finite graph has `n` places and `m` links; link `e` runs from `src e` to
`tgt e` and carries an integer tally `w e` in one common comparison unit. A
formal walk follows links forward (adding the tally) or backward (subtracting
it: a formal reverse subtracts a record, it is not a return journey).

* `tally_append`, `tally_reverse`: the walk tally is additive and a reverse
  negates it.
* `exact_tally`: if `w = dφ`, every walk tallies `φ v - φ u`.
* `closed_zero_iff_path_indep`: zero tally on every closed walk is the same as
  equal tallies for any two walks with common ends.
* `exact_iff_closed_zero`: on a graph with a root reaching every place, the
  tally is exact exactly when every closed walk tallies zero.
* `transport_append`, `transport_reverse`, `exact_transport_indep`: additive
  transport `T_γ z = z + W γ` composes along walks, a reverse undoes it, and an
  exact tally makes it independent of the walk.
* `tally_length_bound`: a walk of length `L` over links with `|w| ≤ M` tallies
  at most `L M` in absolute value (the bound behind `N (2LM + 1)` memory).
* Fixtures: the reunion graph P1 → P2 → P3 (tallies 1, 1) with a direct
  aggregated passage P1 → P3 (tally 40) has scream witness `40 - 2 = 38` and is
  not exact; the chain alone is exact although its potential differs at P1 and
  P3, which are reported alike; two participants each exact on one link (40
  and 1) still compare to 39, so one common tally is needed.

Terms used: `S0_lean_core_host`. Not claimed: that a tally counts years, or any
gravitational rate law.
-/
set_option autoImplicit false

namespace OmegaCodex.Reasoning.WalkHolonomy

structure Graph (n m : Nat) where
  src : Fin m → Fin n
  tgt : Fin m → Fin n
  w : Fin m → Int

variable {n m : Nat}

inductive Walk (G : Graph n m) : Fin n → Fin n → Type where
  | nil (v : Fin n) : Walk G v v
  | fwd (e : Fin m) {v : Fin n} : Walk G (G.tgt e) v → Walk G (G.src e) v
  | bwd (e : Fin m) {v : Fin n} : Walk G (G.src e) v → Walk G (G.tgt e) v

namespace Walk

variable {G : Graph n m}

def tally : {u v : Fin n} → Walk G u v → Int
  | _, _, nil _ => 0
  | _, _, fwd e p => G.w e + tally p
  | _, _, bwd e p => -G.w e + tally p

def length : {u v : Fin n} → Walk G u v → Nat
  | _, _, nil _ => 0
  | _, _, fwd _ p => length p + 1
  | _, _, bwd _ p => length p + 1

def append : {u v x : Fin n} → Walk G u v → Walk G v x → Walk G u x
  | _, _, _, nil _, q => q
  | _, _, _, fwd e p, q => fwd e (append p q)
  | _, _, _, bwd e p, q => bwd e (append p q)

def reverse : {u v : Fin n} → Walk G u v → Walk G v u
  | _, _, nil v => nil v
  | _, _, fwd e p => append (reverse p) (bwd e (nil _))
  | _, _, bwd e p => append (reverse p) (fwd e (nil _))

theorem tally_append {u v x : Fin n} (p : Walk G u v) (q : Walk G v x) :
    tally (append p q) = tally p + tally q := by
  induction p with
  | nil _ => simp [append, tally]
  | fwd e p ih => simp only [append, tally, ih]; omega
  | bwd e p ih => simp only [append, tally, ih]; omega

theorem tally_reverse {u v : Fin n} (p : Walk G u v) :
    tally (reverse p) = - tally p := by
  induction p with
  | nil _ => simp [reverse, tally]
  | fwd e p ih => simp only [reverse, tally_append, tally, ih]; omega
  | bwd e p ih => simp only [reverse, tally_append, tally, ih]; omega

end Walk

open Walk

/-- The tally is exact: a potential on places whose differences give it. -/
def Exact (G : Graph n m) : Prop :=
  ∃ φ : Fin n → Int, ∀ e, G.w e = φ (G.tgt e) - φ (G.src e)

def ClosedZero (G : Graph n m) : Prop :=
  ∀ v (p : Walk G v v), tally p = 0

def PathIndep (G : Graph n m) : Prop :=
  ∀ u v (p q : Walk G u v), tally p = tally q

theorem exact_tally (G : Graph n m) (φ : Fin n → Int)
    (hφ : ∀ e, G.w e = φ (G.tgt e) - φ (G.src e)) {u v : Fin n} (p : Walk G u v) :
    tally p = φ v - φ u := by
  induction p with
  | nil _ => simp [tally]
  | fwd e p ih => simp only [tally, ih, hφ e]; omega
  | bwd e p ih => simp only [tally, ih, hφ e]; omega

theorem exact_closed_zero (G : Graph n m) (h : Exact G) : ClosedZero G := by
  obtain ⟨φ, hφ⟩ := h
  intro v p
  rw [exact_tally G φ hφ p]; omega

theorem closed_zero_iff_path_indep (G : Graph n m) : ClosedZero G ↔ PathIndep G := by
  constructor
  · intro h u v p q
    have := h u (append p (reverse q))
    rw [tally_append, tally_reverse] at this
    omega
  · intro h v p
    exact h v v p (nil v)

/-- Zero closed tallies give an exact tally, read off walks from a root. -/
theorem closed_zero_exact (G : Graph n m) (r : Fin n) (ρ : ∀ v, Walk G r v)
    (h : ClosedZero G) : Exact G := by
  refine ⟨fun v => tally (ρ v), fun e => ?_⟩
  show G.w e = tally (ρ (G.tgt e)) - tally (ρ (G.src e))
  have := h r (append (ρ (G.src e)) (fwd e (reverse (ρ (G.tgt e)))))
  rw [tally_append] at this
  simp only [tally, tally_reverse] at this
  omega

theorem exact_iff_closed_zero (G : Graph n m) (r : Fin n) (ρ : ∀ v, Walk G r v) :
    Exact G ↔ ClosedZero G :=
  ⟨exact_closed_zero G, closed_zero_exact G r ρ⟩

/-- Additive transport along a walk. -/
def transport {G : Graph n m} {u v : Fin n} (p : Walk G u v) (z : Int) : Int :=
  z + tally p

theorem transport_append {G : Graph n m} {u v x : Fin n} (p : Walk G u v)
    (q : Walk G v x) (z : Int) :
    transport (append p q) z = transport q (transport p z) := by
  simp only [transport, tally_append]; omega

theorem transport_reverse {G : Graph n m} {u v : Fin n} (p : Walk G u v) (z : Int) :
    transport (reverse p) (transport p z) = z := by
  simp only [transport, tally_reverse]; omega

theorem exact_transport_indep (G : Graph n m) (h : Exact G) {u v : Fin n}
    (p q : Walk G u v) (z : Int) : transport p z = transport q z := by
  simp only [transport]
  rw [(closed_zero_iff_path_indep G).mp (exact_closed_zero G h) u v p q]

theorem tally_length_bound (G : Graph n m) (M : Nat) (hM : ∀ e, (G.w e).natAbs ≤ M)
    {u v : Fin n} (p : Walk G u v) : (tally p).natAbs ≤ length p * M := by
  induction p with
  | nil _ => simp [tally, length]
  | fwd e p ih =>
    simp only [tally, length, Nat.succ_mul]
    have := hM e
    have := Int.natAbs_add_le (G.w e) (tally p)
    omega
  | bwd e p ih =>
    simp only [tally, length, Nat.succ_mul]
    have := hM e
    have := Int.natAbs_add_le (-G.w e) (tally p)
    have : (-G.w e).natAbs = (G.w e).natAbs := Int.natAbs_neg _
    omega

/-! ## Fixtures -/

/-- The reunion graph: links P1 → P2 (1), P2 → P3 (1), P1 → P3 (40). -/
def reunion : Graph 3 3 where
  src := fun e => if e.val = 1 then 1 else 0
  tgt := fun e => if e.val = 0 then 1 else 2
  w := fun e => if e.val = 2 then 40 else 1

def twoStep : Walk reunion 0 2 := fwd (G := reunion) 0 (fwd (G := reunion) 1 (nil 2))
def direct : Walk reunion 0 2 := fwd (G := reunion) 2 (nil 2)

theorem reunion_tallies : tally twoStep = 2 ∧ tally direct = 40 := by
  decide

/-- The scream witness of the reunion graph. -/
theorem reunion_scream : tally direct - tally twoStep = 38 := by
  decide

theorem reunion_not_exact : ¬ Exact reunion := by
  intro h
  have := (closed_zero_iff_path_indep reunion).mp (exact_closed_zero reunion h)
    0 2 twoStep direct
  rw [reunion_tallies.1, reunion_tallies.2] at this
  omega

/-- The chain alone: P1 → P2 → P3 with tallies 1, 1. -/
def chain : Graph 3 2 where
  src := fun e => if e.val = 0 then 0 else 1
  tgt := fun e => if e.val = 0 then 1 else 2
  w := fun _ => 1

/-- Exact on the chain, yet the potential differs at P1 and P3, which a
separation report reads alike: exactness does not forbid the scream. -/
theorem chain_exact_not_descending :
    (∀ e, chain.w e = (fun v : Fin 3 => (v.val : Int)) (chain.tgt e)
                    - (fun v : Fin 3 => (v.val : Int)) (chain.src e)) ∧
    (fun v : Fin 3 => (v.val : Int)) 0 ≠ (fun v : Fin 3 => (v.val : Int)) 2 := by
  decide

/-- Two participants, one link each way of comparison: each exact alone (40 and
1 on one link), the comparison is 39. -/
def oneLink (t : Int) : Graph 2 1 where
  src := fun _ => 0
  tgt := fun _ => 1
  w := fun _ => t

theorem separate_exact_unequal :
    Exact (oneLink 40) ∧ Exact (oneLink 1) ∧
    tally (fwd (G := oneLink 40) 0 (nil 1)) - tally (fwd (G := oneLink 1) 0 (nil 1)) = 39 := by
  refine ⟨⟨fun v => if v.val = 1 then 40 else 0, ?_⟩, ⟨fun v => if v.val = 1 then 1 else 0, ?_⟩, ?_⟩
  · decide
  · decide
  · decide

end OmegaCodex.Reasoning.WalkHolonomy
