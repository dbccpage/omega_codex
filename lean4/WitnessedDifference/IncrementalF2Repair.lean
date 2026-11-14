import WitnessedDifference.F2WitnessTrichotomy

/-!
# Incremental F2 Syndrome, Dual-Basis Maintenance, and Rank-One Row-Update Repair

Formal foundation for `HYP-B2` (incremental cochain perturbation + local repair)
and `Finding B-5` (static cocycle invalidation under `D0` edge-incidence mutation
plus exact F2 rank-one augmented-matrix `L = U * D0` basis repair).

Separates:
1. Formal distinction & linear maintenance laws (`syndrome_vadd`,
   `exact_iff_pairings_zero`, `trajectory_fold_maintains`).
2. Structural obstruction under `D0` mutation (`toggleEntry_breaks_cocycle`) and
   F2 rank-one Woodbury/Schur maintenance (`matMulRow_rowUpdate`, `rowAdd_preserves_mul`,
   `cocycle_vadd_repair_rowUpdate`).
3. Concrete kernel witnesses on the 3-edge `triangle` board (`decide`).

Lean 4 core only (`propext`, `Quot.sound` ceiling; zero `Classical.choice`, zero `sorry`).
AuthorityEffect: None.
-/

namespace WitnessedDifference.IncrementalF2Repair

open WitnessedDifference.F2WitnessTrichotomy

/-! ### Part 1: Incremental Syndrome and Closed-Step State Maintenance -/

/-- Syndrome linearity across F2 cochain edits: `D1 (a + d) = D1 a + D1 d`. -/
theorem syndrome_vadd (B : Board) (a d : Vec) (f : Nat) :
    syndrome B (vadd a d) f = xor (syndrome B a f) (syndrome B d f) :=
  apply_vadd B.d1 B.nE a d f

/-- Starting from a flat cochain `a`, applying perturbation `d` and repair `r`
restores flatness iff the repair syndrome matches the delta syndrome on every face. -/
theorem flat_after_repair_iff (B : Board) (a d r : Vec) (ha : Flat B a) :
    Flat B (vadd (vadd a d) r) ↔ Agree B.nF (syndrome B d) (syndrome B r) := by
  constructor
  · intro hflat f hf
    have hf0 := hflat f hf
    have ha0 : syndrome B a f = false := ha f hf
    rw [syndrome_vadd, syndrome_vadd, ha0] at hf0
    cases hd : syndrome B d f <;> cases hr' : syndrome B r f <;> rw [hd, hr'] at hf0 <;> first | rfl | exact absurd hf0 Bool.false_ne_true | exact absurd hf0.symm Bool.false_ne_true
  · intro hagree f hf
    rw [syndrome_vadd, syndrome_vadd, ha f hf, hagree f hf]
    cases syndrome B r f <;> rfl

/-- Coboundary closure under symmetric difference. -/
theorem gaugeExact_vadd (B : Board) (a b : Vec)
    (ha : GaugeExact B a) (hb : GaugeExact B b) :
    GaugeExact B (vadd a b) := by
  obtain ⟨la, hla⟩ := ha
  obtain ⟨lb, hlb⟩ := hb
  refine ⟨vadd la lb, fun e he => ?_⟩
  rw [apply_vadd, hla e he, hlb e he]
  rfl

/-- An exact dual-basis witness `(b1, G, S)` for flat cochains on a board `B`:
each separator `S k` (`k < b1`) lies in `ker(D0^T)`, and whenever a flat cochain `a`
has zero pairing with every `S k`, `G a` reconstructs a valid vertex gauge `l`
with `D0 l = a` on `0..nE-1`. -/
structure DualBasis (B : Board) (b1 : Nat) (G : Mat) (S : Nat → Vec) : Prop where
  seps_in_ker : ∀ k, k < b1 → Zero B.nV (applyT B.d0 B.nE (S k))
  extractor_sound :
    ∀ a : Vec, Flat B a →
      (∀ k, k < b1 → dot B.nE a (S k) = false) →
      Agree B.nE (apply B.d0 B.nV (apply G B.nE a)) a

theorem pairing_vadd (B : Board) (a step z : Vec) :
    dot B.nE (vadd a step) z = xor (dot B.nE a z) (dot B.nE step z) :=
  dot_vadd_left B.nE a step z

theorem extractor_vadd (B : Board) (G : Mat) (a step : Vec) (v : Nat) :
    apply G B.nE (vadd a step) v = xor (apply G B.nE a v) (apply G B.nE step v) :=
  apply_vadd G B.nE a step v

/-- Every nonzero separator pairing certifies non-exactness without solving `D0`. -/
theorem separator_of_nonzero_pairing {B : Board} {b1 : Nat} {G : Mat} {S : Nat → Vec}
    (hD : DualBasis B b1 G S) (a : Vec) {k : Nat} (hk : k < b1)
    (hp : dot B.nE a (S k) = true) :
    IsSeparator B a (S k) ∧ ¬ GaugeExact B a := by
  have hs : IsSeparator B a (S k) := ⟨hD.seps_in_ker k hk, hp⟩
  exact ⟨hs, separator_not_exact B a (S k) hs⟩

/-- Complete F2 equivalence on closed states given a dual basis `(b1, G, S)`:
a flat cochain is gauge-exact iff all `b1` dual separator pairings vanish. -/
theorem exact_iff_pairings_zero {B : Board} {b1 : Nat} {G : Mat} {S : Nat → Vec}
    (hD : DualBasis B b1 G S) (a : Vec) (hf : Flat B a) :
    GaugeExact B a ↔ ∀ k, k < b1 → dot B.nE a (S k) = false := by
  constructor
  · intro he k hk
    by_cases hp : dot B.nE a (S k) = true
    · exact absurd he (separator_of_nonzero_pairing hD a hk hp).2
    · cases hd : dot B.nE a (S k)
      · rfl
      · exact absurd hd hp
  · intro hzero
    exact ⟨apply G B.nE a, hD.extractor_sound a hf hzero⟩

/-- Incremental step transition on a dual basis: updating the cochain by a repaired
perturbation `step = vadd d r` maintains `Flat`, updates both `l_hat` and all dual
parities additively, and determines exactness without re-running `D0` elimination. -/
theorem dualBasis_step_invariant {B : Board} {b1 : Nat} {G : Mat} {S : Nat → Vec}
    (hD : DualBasis B b1 G S) (a d r : Vec)
    (ha : Flat B a) (hr : Agree B.nF (syndrome B d) (syndrome B r)) :
    let step := vadd d r
    Flat B (vadd a step) ∧
      (∀ v, apply G B.nE (vadd a step) v = xor (apply G B.nE a v) (apply G B.nE step v)) ∧
      (∀ k, dot B.nE (vadd a step) (S k) = xor (dot B.nE a (S k)) (dot B.nE step (S k))) ∧
      (GaugeExact B (vadd a step) ↔
        ∀ k, k < b1 → xor (dot B.nE a (S k)) (dot B.nE step (S k)) = false) := by
  intro step
  have hflat' : Flat B (vadd a step) := by
    have ha_rep : Flat B (vadd (vadd a d) r) := (flat_after_repair_iff B a d r ha).mpr hr
    intro f hf
    have heq : syndrome B (vadd a (vadd d r)) f = syndrome B (vadd (vadd a d) r) f := by
      unfold syndrome apply
      apply bsum_congr
      intro e _
      simp only [vadd]
      cases a e <;> cases d e <;> cases r e <;> cases B.d1 f e <;> rfl
    rw [heq]
    exact ha_rep f hf
  refine ⟨hflat', fun v => extractor_vadd B G a step v, fun k => pairing_vadd B a step (S k), ?_⟩
  rw [exact_iff_pairings_zero hD (vadd a step) hflat']
  constructor
  · intro h k hk
    rw [← pairing_vadd B a step (S k)]
    exact h k hk
  · intro h k hk
    rw [pairing_vadd B a step (S k)]
    exact h k hk

/-- Multi-step trajectory invariant: starting from a flat initial state `a0` and
maintaining incremental accumulator `(a_cur, l_cur, m_cur)` over a sequence of
`(delta, repair)` pairs whose syndromes match, every intermediate and final state
remains flat with exact `l_cur = G * a_cur` and exact separator bitmask `m_cur`. -/
def runSteps (G : Mat) (S : Nat → Vec) (nE : Nat) :
    List (Vec × Vec) → Vec × Vec × (Nat → Bool) → Vec × Vec × (Nat → Bool)
  | [], st => st
  | (d, r) :: rest, (a, l, m) =>
    let step := vadd d r
    runSteps G S nE rest
      (vadd a step,
       fun v => xor (l v) (apply G nE step v),
       fun k => xor (m k) (dot nE step (S k)))

def ValidRepairs (B : Board) : List (Vec × Vec) → Prop
  | [] => True
  | (d, r) :: rest => Agree B.nF (syndrome B d) (syndrome B r) ∧ ValidRepairs B rest

theorem runSteps_maintains {B : Board} {b1 : Nat} {G : Mat} {S : Nat → Vec}
    (hD : DualBasis B b1 G S) :
    ∀ (steps : List (Vec × Vec)) (a0 l0 : Vec) (m0 : Nat → Bool),
      Flat B a0 →
      (∀ v, l0 v = apply G B.nE a0 v) →
      (∀ k, m0 k = dot B.nE a0 (S k)) →
      ValidRepairs B steps →
      let res := runSteps G S B.nE steps (a0, l0, m0)
      Flat B res.1 ∧
        (∀ v, res.2.1 v = apply G B.nE res.1 v) ∧
        (∀ k, res.2.2 k = dot B.nE res.1 (S k)) ∧
        (GaugeExact B res.1 ↔ ∀ k, k < b1 → res.2.2 k = false)
  | [], a0, l0, m0, ha0, hl0, hm0, _ => by
    dsimp only [runSteps]
    refine ⟨ha0, hl0, hm0, ?_⟩
    rw [exact_iff_pairings_zero hD a0 ha0]
    constructor
    · intro h k hk; rw [hm0 k]; exact h k hk
    · intro h k hk; rw [← hm0 k]; exact h k hk
  | (d, r) :: rest, a0, l0, m0, ha0, hl0, hm0, ⟨hr, hrest⟩ => by
    have hstep := dualBasis_step_invariant hD a0 d r ha0 hr
    have hl1 : ∀ v, xor (l0 v) (apply G B.nE (vadd d r) v) =
        apply G B.nE (vadd a0 (vadd d r)) v := by
      intro v; rw [hl0 v, hstep.2.1 v]
    have hm1 : ∀ k, xor (m0 k) (dot B.nE (vadd d r) (S k)) =
        dot B.nE (vadd a0 (vadd d r)) (S k) := by
      intro k; rw [hm0 k, hstep.2.2.1 k]
    exact runSteps_maintains hD rest
      (vadd a0 (vadd d r))
      (fun v => xor (l0 v) (apply G B.nE (vadd d r) v))
      (fun k => xor (m0 k) (dot B.nE (vadd d r) (S k)))
      hstep.1 hl1 hm1 hrest

/-! ### Part 2: Finding B-5 Obstruction and Rank-One `D0` Dual-Basis Maintenance -/

/-- Replace row `r0` of `A` by `A[r0] xor u` (rank-one outer product `e_{r0} * u^T`). -/
def rowUpdate (A : Mat) (r0 : Nat) (u : Vec) : Mat :=
  fun r c => if r = r0 then xor (A r c) (u c) else A r c

/-- Toggle a single entry `(r0, c0)` of `A`. -/
def toggleEntry (A : Mat) (r0 c0 : Nat) : Mat :=
  rowUpdate A r0 (unit c0)

private theorem bsum_ite_eq (m r0 : Nat) (hr0 : r0 < m) (b : Bool) :
    bsum m (fun r => if r = r0 then b else false) = b := by
  induction m with
  | zero => exact absurd hr0 (Nat.not_lt_zero r0)
  | succ m ih =>
    simp only [bsum]
    rcases Nat.lt_or_ge r0 m with hlt | hge
    · have ih' := ih hlt
      have hne : m ≠ r0 := Nat.ne_of_gt hlt
      rw [ih', if_neg hne]
      cases b <;> rfl
    · have heq : m = r0 := Nat.le_antisymm hge (Nat.le_of_lt_succ hr0)
      subst heq
      have hzero : bsum m (fun r => if r = m then b else false) = false := by
        rw [bsum_congr m _ (fun _ => false) (fun r hr => if_neg (Nat.ne_of_lt hr))]
        exact bsum_false m
      rw [hzero, if_pos rfl]
      cases b <;> rfl

/-- Exact rank-one adjoint perturbation law:
`((A + e_{r0} u^T)^T z)_c = (A^T z)_c xor (z_{r0} && u_c)`. -/
theorem applyT_rowUpdate (A : Mat) (m r0 : Nat) (hr0 : r0 < m) (u z : Vec) (c : Nat) :
    applyT (rowUpdate A r0 u) m z c = xor (applyT A m z c) (z r0 && u c) := by
  unfold applyT rowUpdate
  have hpoint :
      ∀ r, ((if r = r0 then xor (A r c) (u c) else A r c) && z r) =
        xor (A r c && z r) (if r = r0 then z r0 && u c else false) := by
    intro r
    by_cases h : r = r0
    · subst h; rw [if_pos rfl, if_pos rfl]; cases A r c <;> cases u c <;> cases z r <;> rfl
    · rw [if_neg h, if_neg h]; cases A r c <;> cases z r <;> rfl
  rw [bsum_congr m _ _ (fun r _ => hpoint r), bsum_xor, bsum_ite_eq m r0 hr0 (z r0 && u c)]

/-- Finding B-5 formal obstruction: flipping edge-vertex incidence `(r0, c0)`
in `D0` invalidates every static cocycle `z ∈ ker(D0^T)` supported at `r0`. -/
theorem toggleEntry_breaks_cocycle (A : Mat) (m n r0 c0 : Nat)
    (hr0 : r0 < m) (hc0 : c0 < n) (z : Vec)
    (hz : Zero n (applyT A m z)) (hzr : z r0 = true) :
    applyT (toggleEntry A r0 c0) m z c0 = true ∧
      ¬ Zero n (applyT (toggleEntry A r0 c0) m z) := by
  have heval : applyT (toggleEntry A r0 c0) m z c0 = true := by
    unfold toggleEntry
    rw [applyT_rowUpdate A m r0 hr0 (unit c0) z c0, hz c0 hc0, hzr]
    have hu : unit c0 c0 = true := decide_eq_true rfl
    rw [hu]; rfl
  refine ⟨heval, fun hzero => ?_⟩
  rw [hzero c0 hc0] at heval
  exact Bool.false_ne_true heval

/-- A cocycle with `z_{r0} = false` survives any row update at `r0`. -/
theorem cocycle_survives_rowUpdate_of_zero (A : Mat) (m n r0 : Nat)
    (hr0 : r0 < m) (u z : Vec)
    (hz : Zero n (applyT A m z)) (hzr : z r0 = false) :
    Zero n (applyT (rowUpdate A r0 u) m z) := by
  intro c hc
  rw [applyT_rowUpdate A m r0 hr0 u z c, hz c hc, hzr]
  rfl

/-- Two cocycles that both flip on row `r0` combine by F2 addition to restore a cocycle
in `ker((A + e_{r0} u^T)^T)` because the rank-one defect `z_{r0} && u_c` cancels pairwise. -/
theorem cocycle_vadd_repair_rowUpdate (A : Mat) (m n r0 : Nat)
    (hr0 : r0 < m) (u z1 z2 : Vec)
    (hz1 : Zero n (applyT A m z1)) (hz2 : Zero n (applyT A m z2))
    (h1 : z1 r0 = true) (h2 : z2 r0 = true) :
    Zero n (applyT (rowUpdate A r0 u) m (vadd z1 z2)) := by
  intro c hc
  rw [applyT_rowUpdate A m r0 hr0 u (vadd z1 z2) c, applyT_vadd A m z1 z2 c, hz1 c hc, hz2 c hc]
  simp only [vadd, h1, h2]
  rfl

/-- Entry `(r, c)` of the left-multiplied matrix `L = U * A` (where `A` is `m × n`). -/
def matMulRow (U A : Mat) (m : Nat) : Mat :=
  fun r c => applyT A m (U r) c

/-- Augmented RREF update law: when row `r0` of `A` changes by `u`, row `r` of
`L = U * A` changes by `u` iff `U r r0 = true` (leaving untouched all rows with `U r r0 = false`). -/
theorem matMulRow_rowUpdate (U A : Mat) (m r0 : Nat) (hr0 : r0 < m) (u : Vec) (r c : Nat) :
    matMulRow U (rowUpdate A r0 u) m r c = xor (matMulRow U A m r c) (U r r0 && u c) :=
  applyT_rowUpdate A m r0 hr0 u (U r) c

/-- Elementary row addition `U[dst] := U[dst] xor U[src]` preserves the factor identity
`(U' * A)[dst] = (U * A)[dst] xor (U * A)[src]`. -/
theorem rowAdd_preserves_mul (U A : Mat) (m dst src c : Nat) :
    applyT A m (vadd (U dst) (U src)) c =
      xor (matMulRow U A m dst c) (matMulRow U A m src c) :=
  applyT_vadd A m (U dst) (U src) c

/-- Any row `r` of `U` whose product `(U * A)[r]` vanishes on `0..n-1` witnesses
a cocycle `U r ∈ ker(A^T)`. -/
theorem zero_mulRow_is_cocycle (U A : Mat) (m n r : Nat)
    (hz : Zero n (matMulRow U A m r)) :
    Zero n (applyT A m (U r)) :=
  hz

/-! ### Part 3: Concrete Kernel Witness on `triangle` -/

/-- Before mutation, `vec [1, 1, 1]` lies in `ker(triD0^T)`. -/
theorem tri_static_cocycle_ok :
    Zero 3 (applyT triD0 3 (vec [1, 1, 1])) := by decide

/-- Finding B-5 concrete witness: toggling edge `0`'s vertex `2` incidence breaks
static cocycle `vec [1, 1, 1]` at vertex `2`. -/
theorem tri_toggle_breaks_static_cocycle :
    applyT (toggleEntry triD0 0 2) 3 (vec [1, 1, 1]) 2 = true ∧
      ¬ Zero 3 (applyT (toggleEntry triD0 0 2) 3 (vec [1, 1, 1])) := by
  exact toggleEntry_breaks_cocycle triD0 3 3 0 2 (by decide) (by decide) (vec [1, 1, 1])
    tri_static_cocycle_ok (by decide)

/-- On `diamondD0` (4 edges on 3 vertices with `b1 = 2`), flipping `(0, 2)` breaks both
`vec [1, 1, 1, 0]` and `vec [1, 0, 0, 1]`, while `vadd` restores the surviving cocycle
`vec [0, 1, 1, 1]` via `cocycle_vadd_repair_rowUpdate`. -/
def diamondD0 : Mat := ofRows [[1, 1, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]]

theorem diamond_cocycle1_ok : Zero 3 (applyT diamondD0 4 (vec [1, 1, 1, 0])) := by decide

theorem diamond_cocycle2_ok : Zero 3 (applyT diamondD0 4 (vec [1, 0, 0, 1])) := by decide

theorem diamond_toggle_vadd_repaired :
    Zero 3 (applyT (toggleEntry diamondD0 0 2) 4 (vadd (vec [1, 1, 1, 0]) (vec [1, 0, 0, 1]))) :=
  cocycle_vadd_repair_rowUpdate diamondD0 4 3 0 (by decide) (unit 2)
    (vec [1, 1, 1, 0]) (vec [1, 0, 0, 1]) diamond_cocycle1_ok diamond_cocycle2_ok
    (by decide) (by decide)

end WitnessedDifference.IncrementalF2Repair

#print axioms WitnessedDifference.IncrementalF2Repair.syndrome_vadd
#print axioms WitnessedDifference.IncrementalF2Repair.flat_after_repair_iff
#print axioms WitnessedDifference.IncrementalF2Repair.exact_iff_pairings_zero
#print axioms WitnessedDifference.IncrementalF2Repair.dualBasis_step_invariant
#print axioms WitnessedDifference.IncrementalF2Repair.runSteps_maintains
#print axioms WitnessedDifference.IncrementalF2Repair.applyT_rowUpdate
#print axioms WitnessedDifference.IncrementalF2Repair.toggleEntry_breaks_cocycle
#print axioms WitnessedDifference.IncrementalF2Repair.cocycle_vadd_repair_rowUpdate
#print axioms WitnessedDifference.IncrementalF2Repair.matMulRow_rowUpdate
#print axioms WitnessedDifference.IncrementalF2Repair.rowAdd_preserves_mul
#print axioms WitnessedDifference.IncrementalF2Repair.tri_toggle_breaks_static_cocycle
