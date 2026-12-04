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

Lean 4 core only (`propext`, `Quot.sound` ceiling; zero `Classical.choice`, no proof placeholder).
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

/-! ### Part 6: Coupled `(D0, D1)` Chain-Law Preservation and Transport

Notice that Parts 1-3 above operate on unbounded `Mat := Nat → Nat → Bool` with `4 × 3`
`diamondD0 : Mat`. For finite coupled 2-complexes `(D1 : F2Mat nC nE, D0 : F2Mat nE nV)`,
this section defines dimension-indexed `F2Mat`, `F2Vec`, `zeroMat`, `zeroVec`, `matMul`,
`matVec`, `rowAdd`, `colAdd`, `vecAddBit`, and `ChainLaw`, keeping Part 3 declarations
unchanged.

Parameter convention for `rowAdd`, `colAdd`, and `vecAddBit`:
- `rowAdd M dst src`: overwrites row `dst` with `(row dst) xor (row src)` (adds `src` into `dst`).
- `colAdd M target addend`: overwrites column `target` with `(col target) xor (col addend)`
  (adds `addend` into `target`). Thus the adjoint companion of `rowAdd D0 dst src` is
  `colAdd D1 src dst`, which adds column `dst` of `D1` into column `src` of `D1`.
- `vecAddBit v dst src`: overwrites entry `dst` with `(v dst) xor (v src)` (adds bit `src` into `dst`).
-/
namespace WitnessedDifference.IncrementalF2Repair.CoupledChain

abbrev F2Vec (n : Nat) : Type := Fin n → Bool
abbrev F2Mat (R C : Nat) : Type := Fin R → Fin C → Bool

def zeroVec {n : Nat} : F2Vec n := fun _ => false
def zeroMat {R C : Nat} : F2Mat R C := fun _ _ => false

private def xorFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (f 0) (xorFin (fun i => f i.succ))

private theorem xor_false_r (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem false_xor_l (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem xor_self_f (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem xor_comm_f (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_assoc_f (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem and_xor_left_f (a b c : Bool) : ((xor a b) && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem and_xor_right_f (a b c : Bool) : (a && (xor b c)) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xorFin_add {n : Nat} (f g : Fin n → Bool) :
    xorFin (fun i => xor (f i) (g i)) = xor (xorFin f) (xorFin g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorFin]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    rw [xor_assoc_f, xor_assoc_f]
    congr 1
    rw [← xor_assoc_f, ← xor_assoc_f, xor_comm_f (g 0) (xorFin (fun i => f i.succ))]

private theorem xorFin_zero (n : Nat) : xorFin (n := n) (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    simp only [xorFin]
    rw [ihm]
    rfl

private theorem xorFin_single {n : Nat} (j : Fin n) (w : Bool) :
    xorFin (fun i => if i = j then w else false) = w := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [xorFin]
    cases j using Fin.cases with
    | zero =>
      have hsucc : (fun i : Fin k => if i.succ = (0 : Fin (k + 1)) then w else false) =
          fun _ => false := by
        funext i
        rw [if_neg (Fin.succ_ne_zero i)]
      rw [if_pos rfl, hsucc, xorFin_zero k, xor_false_r]
    | succ j0 =>
      have hne0 : (0 : Fin (k + 1)) ≠ j0.succ := (Fin.succ_ne_zero j0).symm
      have hsub : (fun i : Fin k => if i.succ = j0.succ then w else false) =
          (fun i : Fin k => if i = j0 then w else false) := by
        funext i
        by_cases h : i = j0
        · rw [if_pos (congrArg Fin.succ h), if_pos h]
        · rw [if_neg (fun h' => h (Fin.succ_inj.mp h')), if_neg h]
      rw [if_neg hne0, hsub, ih j0, false_xor_l]

private def decForallFin : {n : Nat} → (P : Fin n → Prop) → [DecidablePred P] → Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | _ + 1, P, h =>
    match h 0, decForallFin (fun i => P i.succ) with
    | isTrue h0, isTrue ht => isTrue (Fin.cases h0 ht)
    | isFalse h0, _ => isFalse (fun hall => h0 (hall 0))
    | _, isFalse ht => isFalse (fun hall => ht (fun i => hall i.succ))

instance instDecidableEqFinFun {n : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun f g =>
    match decForallFin (fun i => f i = g i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun hfg => h (fun i => congrFun hfg i))

def matVec {R C : Nat} (M : F2Mat R C) (x : F2Vec C) : F2Vec R :=
  fun r => xorFin (fun c => M r c && x c)

def matMul {A B C : Nat} (M : F2Mat A B) (N : F2Mat B C) : F2Mat A C :=
  fun a c => xorFin (fun b => M a b && N b c)

def rowAdd {R C : Nat} (M : F2Mat R C) (dst src : Fin R) : F2Mat R C :=
  fun r c => if r = dst then xor (M dst c) (M src c) else M r c

def colAdd {R C : Nat} (M : F2Mat R C) (dst src : Fin C) : F2Mat R C :=
  fun r c => if c = dst then xor (M r dst) (M r src) else M r c

def vecAddBit {n : Nat} (v : F2Vec n) (dst src : Fin n) : F2Vec n :=
  fun i => if i = dst then xor (v dst) (v src) else v i

def ChainLaw {nC nE nV : Nat} (D1 : F2Mat nC nE) (D0 : F2Mat nE nV) : Prop :=
  matMul D1 D0 = zeroMat

instance {nC nE nV : Nat} (D1 : F2Mat nC nE) (D0 : F2Mat nE nV) : Decidable (ChainLaw D1 D0) :=
  inferInstanceAs (Decidable (matMul D1 D0 = zeroMat))

theorem colAdd_self_cancel {R C : Nat} (M : F2Mat R C) (dst src : Fin C) (hne : dst ≠ src) :
    colAdd (colAdd M dst src) dst src = M := by
  funext r c
  dsimp only [colAdd]
  by_cases hcd : c = dst
  · rw [if_pos hcd, if_pos rfl, if_neg hne.symm, hcd, xor_assoc_f, xor_self_f, xor_false_r]
  · rw [if_neg hcd, if_neg hcd]

theorem vecAddBit_self_cancel {n : Nat} (v : F2Vec n) (dst src : Fin n) (hne : dst ≠ src) :
    vecAddBit (vecAddBit v dst src) dst src = v := by
  funext i
  dsimp only [vecAddBit]
  by_cases hid : i = dst
  · rw [if_pos hid, if_pos rfl, if_neg hne.symm, hid, xor_assoc_f, xor_self_f, xor_false_r]
  · rw [if_neg hid, if_neg hid]

theorem rowAdd_self_cancel {R C : Nat} (M : F2Mat R C) (dst src : Fin R) (hne : dst ≠ src) :
    rowAdd (rowAdd M dst src) dst src = M := by
  funext r c
  dsimp only [rowAdd]
  by_cases hrd : r = dst
  · rw [if_pos hrd, if_pos rfl, if_neg hne.symm, hrd, xor_assoc_f, xor_self_f, xor_false_r]
  · rw [if_neg hrd, if_neg hrd]

private theorem coupled_entry_decomp {nE : Nat}
    (a b : Fin nE → Bool) (dst src : Fin nE) (hne : dst ≠ src) :
    xorFin (fun e => (if e = src then xor (a src) (a dst) else a e) &&
        (if e = dst then xor (b dst) (b src) else b e)) =
      xorFin (fun e => a e && b e) := by
  let K : Bool := a dst && b src
  have hpoint :
      (fun e : Fin nE =>
          (if e = src then xor (a src) (a dst) else a e) &&
          (if e = dst then xor (b dst) (b src) else b e)) =
      (fun e : Fin nE =>
          xor (a e && b e)
            (xor (if e = src then K else false) (if e = dst then K else false))) := by
    funext e
    by_cases hes : e = src
    · subst hes
      rw [if_pos rfl, if_neg hne.symm, if_pos rfl, if_neg hne.symm]
      rw [and_xor_left_f, xor_false_r]
    · by_cases hed : e = dst
      · subst hed
        rw [if_neg hne, if_pos rfl, if_neg hne, if_pos rfl]
        rw [and_xor_right_f, false_xor_l]
      · rw [if_neg hes, if_neg hed, if_neg hes, if_neg hed, xor_self_f, xor_false_r]
  rw [hpoint, xorFin_add, xorFin_add, xorFin_single src K, xorFin_single dst K, xor_self_f,
    xor_false_r]

/-- Coupled `(D1, D0)` shear preserves `matMul`: adding row `src` into row `dst` (`dst ≠ src`)
of `D0` via `rowAdd D0 dst src`, paired with adding column `dst` into column `src` of `D1` via
`colAdd D1 src dst`, leaves `matMul D1 D0` unchanged. -/
theorem coupled_colAdd_rowAdd_mul {nC nE nV : Nat}
    (D1 : F2Mat nC nE) (D0 : F2Mat nE nV) (dst src : Fin nE) (hne : dst ≠ src) :
    matMul (colAdd D1 src dst) (rowAdd D0 dst src) = matMul D1 D0 := by
  funext f v
  exact coupled_entry_decomp (fun e => D1 f e) (fun e => D0 e v) dst src hne

theorem coupled_preserves_chainLaw {nC nE nV : Nat}
    (D1 : F2Mat nC nE) (D0 : F2Mat nE nV) (dst src : Fin nE) (hne : dst ≠ src)
    (hchain : ChainLaw D1 D0) :
    ChainLaw (colAdd D1 src dst) (rowAdd D0 dst src) := by
  unfold ChainLaw at hchain ⊢
  rw [coupled_colAdd_rowAdd_mul D1 D0 dst src hne, hchain]

theorem coupled_chainLaw_iff {nC nE nV : Nat}
    (D1 : F2Mat nC nE) (D0 : F2Mat nE nV) (dst src : Fin nE) (hne : dst ≠ src) :
    ChainLaw (colAdd D1 src dst) (rowAdd D0 dst src) ↔ ChainLaw D1 D0 := by
  unfold ChainLaw
  rw [coupled_colAdd_rowAdd_mul D1 D0 dst src hne]

/-- Cocycle/boundary transport under the coupled adjoint shear: modifying column `src` of `D1`
by column `dst` (`colAdd D1 src dst`) pairs with modifying bit `dst` of `z` by bit `src`
(`vecAddBit z dst src`) so `matVec (colAdd D1 src dst) (vecAddBit z dst src) = matVec D1 z`. -/
theorem coupled_cocycle_transport {nC nE : Nat}
    (D1 : F2Mat nC nE) (z : F2Vec nE) (dst src : Fin nE) (hne : dst ≠ src) :
    matVec (colAdd D1 src dst) (vecAddBit z dst src) = matVec D1 z := by
  funext f
  exact coupled_entry_decomp (fun e => D1 f e) z dst src hne

/-- Flat coboundary transport under row addition on `D0`: adding row `src` into row `dst` of `D0`
transforms `matVec D0 x` by `vecAddBit (matVec D0 x) dst src`. -/
theorem coupled_flat_transport {nE nV : Nat}
    (D0 : F2Mat nE nV) (x : F2Vec nV) (dst src : Fin nE) :
    matVec (rowAdd D0 dst src) x = vecAddBit (matVec D0 x) dst src := by
  funext e
  dsimp only [matVec, rowAdd, vecAddBit]
  by_cases hed : e = dst
  · rw [if_pos hed]
    have hfun : (fun c => (if e = dst then xor (D0 dst c) (D0 src c) else D0 e c) && x c) =
        fun c => xor (D0 dst c && x c) (D0 src c && x c) := by
      funext c
      rw [if_pos hed, and_xor_left_f]
    rw [hfun, xorFin_add]
  · rw [if_neg hed]
    have hfun : (fun c => (if e = dst then xor (D0 dst c) (D0 src c) else D0 e c) && x c) =
        fun c => D0 e c && x c := by
      funext c
      rw [if_neg hed]
    rw [hfun]

private def listToVec {n : Nat} (xs : List Bool) : F2Vec n :=
  fun i => xs.getD i.val false

private def listsToMat {R C : Nat} (rows : List (List Bool)) : F2Mat R C :=
  fun r c => (rows.getD r.val []).getD c.val false

/-- Concrete 4-vertex, 5-edge diamond graph incidence `D0 : F2Mat 5 4` (`K_4` minus one edge):
`e0=(0,1)`, `e1=(1,2)`, `e2=(0,2)`, `e3=(0,3)`, `e4=(2,3)`. -/
def diamondD0 : F2Mat 5 4 :=
  listsToMat
    [ [true, true, false, false]
    , [false, true, true, false]
    , [true, false, true, false]
    , [true, false, false, true]
    , [false, false, true, true]
    ]

/-- Two triangular 2-cells closing `diamondD0`: `t0=(e0,e1,e2)` and `t1=(e2,e3,e4)`. -/
def diamondD1 : F2Mat 2 5 :=
  listsToMat
    [ [true, true, true, false, false]
    , [false, false, true, true, true]
    ]

theorem diamond_chainLaw : ChainLaw diamondD1 diamondD0 := by decide

theorem uncoupled_diamond_breaks_chainLaw :
    ¬ ChainLaw diamondD1 (rowAdd diamondD0 0 3) := by decide

theorem coupled_diamond_preserves_chainLaw :
    ChainLaw (colAdd diamondD1 3 0) (rowAdd diamondD0 0 3) := by decide

/-! ### Part 7: Multi-Step Coupled `(D0, D1, a)` Trace Induction and Non-Commuting Shears -/

private theorem and_assoc_f (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem and_false_f (a : Bool) : (a && false) = false := by
  cases a <;> rfl

private theorem false_and_f (a : Bool) : (false && a) = false := by
  cases a <;> rfl

private theorem fin_bne_ne {n : Nat} {a b : Fin n} (h : (a != b) = true) : a ≠ b := by
  intro heq
  subst heq
  simp at h

def vaddVec {n : Nat} (u v : F2Vec n) : F2Vec n :=
  fun i => xor (u i) (v i)

theorem vaddVec_zeroVec_left {n : Nat} (v : F2Vec n) : vaddVec zeroVec v = v := by
  funext i
  exact false_xor_l (v i)

theorem matVec_zeroVec {R C : Nat} (M : F2Mat R C) : matVec M zeroVec = zeroVec := by
  funext r
  dsimp only [matVec, zeroVec]
  have hpoint : (fun c : Fin C => M r c && false) = fun _ => false := by
    funext c
    exact and_false_f (M r c)
  rw [hpoint, xorFin_zero C]

theorem matVec_zeroMat {R C : Nat} (x : F2Vec C) : matVec (zeroMat : F2Mat R C) x = zeroVec := by
  funext r
  dsimp only [matVec, zeroMat, zeroVec]
  have hpoint : (fun c : Fin C => false && x c) = fun _ => false := by
    funext c
    exact false_and_f (x c)
  rw [hpoint, xorFin_zero C]

theorem matVec_vaddVec {R C : Nat} (M : F2Mat R C) (u v : F2Vec C) :
    matVec M (vaddVec u v) = vaddVec (matVec M u) (matVec M v) := by
  funext r
  dsimp only [matVec, vaddVec]
  have hpoint :
      (fun c : Fin C => M r c && xor (u c) (v c)) =
      fun c : Fin C => xor (M r c && u c) (M r c && v c) := by
    funext c
    exact and_xor_right_f (M r c) (u c) (v c)
  rw [hpoint, xorFin_add]

private theorem bool_and_xorFin {n : Nat} (p : Bool) (f : Fin n → Bool) :
    (p && xorFin f) = xorFin (fun i => p && f i) := by
  induction n with
  | zero => exact and_false_f p
  | succ _ ih =>
    simp only [xorFin]
    rw [and_xor_right_f, ih]

private theorem xorFin_and_bool {n : Nat} (f : Fin n → Bool) (q : Bool) :
    (xorFin f && q) = xorFin (fun i => f i && q) := by
  induction n with
  | zero => exact false_and_f q
  | succ _ ih =>
    simp only [xorFin]
    rw [and_xor_left_f, ih]

private theorem xorFin_comm_double {m n : Nat} (f : Fin m → Fin n → Bool) :
    xorFin (fun i => xorFin (fun j => f i j)) = xorFin (fun j => xorFin (fun i => f i j)) := by
  induction m with
  | zero =>
    change false = xorFin (fun _ : Fin n => false)
    exact (xorFin_zero n).symm
  | succ _ ih =>
    simp only [xorFin]
    rw [ih (fun i j => f i.succ j), ← xorFin_add]

theorem matVec_matMul {A B C : Nat} (M : F2Mat A B) (N : F2Mat B C) (x : F2Vec C) :
    matVec M (matVec N x) = matVec (matMul M N) x := by
  funext a
  dsimp only [matVec, matMul]
  have hlhs :
      (fun b : Fin B => M a b && xorFin (fun c => N b c && x c)) =
      fun b : Fin B => xorFin (fun c => M a b && (N b c && x c)) := by
    funext b
    exact bool_and_xorFin (M a b) (fun c => N b c && x c)
  have hrhs :
      (fun c : Fin C => xorFin (fun b => M a b && N b c) && x c) =
      fun c : Fin C => xorFin (fun b => M a b && (N b c && x c)) := by
    funext c
    rw [xorFin_and_bool]
    congr 1
    funext b
    exact and_assoc_f (M a b) (N b c) (x c)
  rw [hlhs, hrhs, xorFin_comm_double]

def isZeroVec : {n : Nat} → F2Vec n → Bool
  | 0, _ => true
  | _ + 1, v => !(v 0) && isZeroVec (fun i => v i.succ)

theorem isZeroVec_eq_true_iff {n : Nat} (v : F2Vec n) :
    isZeroVec v = true ↔ v = zeroVec := by
  induction n with
  | zero =>
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    constructor
    · intro h
      simp only [isZeroVec, Bool.and_eq_true, Bool.not_eq_true'] at h
      funext i
      cases i using Fin.cases with
      | zero => exact h.1
      | succ j => exact congrFun ((ih (fun t => v t.succ)).mp h.2) j
    · intro h
      simp only [isZeroVec, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨congrFun h 0, (ih (fun t => v t.succ)).mpr (funext fun j => congrFun h j.succ)⟩

theorem coupled_mul_shear {nC nE nV : Nat}
    (D1 : F2Mat nC nE) (D0 : F2Mat nE nV) (dst src : Fin nE) (hne : dst ≠ src) :
    matMul (colAdd D1 src dst) (rowAdd D0 dst src) = matMul D1 D0 := by
  funext c v
  dsimp only [matMul, colAdd, rowAdd]
  exact coupled_entry_decomp (fun e => D1 c e) (fun e => D0 e v) dst src hne

theorem coupled_matVec_shear {nC nE : Nat}
    (D1 : F2Mat nC nE) (a : F2Vec nE) (dst src : Fin nE) (hne : dst ≠ src) :
    matVec (colAdd D1 src dst) (vecAddBit a dst src) = matVec D1 a := by
  funext c
  dsimp only [matVec, colAdd, vecAddBit]
  exact coupled_entry_decomp (fun e => D1 c e) a dst src hne

structure CoupledState (nC nE nV : Nat) where
  D1 : F2Mat nC nE
  D0 : F2Mat nE nV
  a : F2Vec nE

def ValidCoupledState {nC nE nV : Nat} (st : CoupledState nC nE nV) : Prop :=
  ChainLaw st.D1 st.D0 ∧ matVec st.D1 st.a = zeroVec

inductive CoupledEdit (nC nE nV : Nat) where
  | shear (dst src : Fin nE)
  | gaugeShift (x : F2Vec nV)
  | checkedCochainDelta (delta : F2Vec nE)

def stepCoupledEdit {nC nE nV : Nat}
    (st : CoupledState nC nE nV) (ed : CoupledEdit nC nE nV) :
    CoupledState nC nE nV :=
  match ed with
  | .shear dst src =>
      if dst != src then
        { D1 := colAdd st.D1 src dst
        , D0 := rowAdd st.D0 dst src
        , a := vecAddBit st.a dst src }
      else st
  | .gaugeShift x =>
      { st with a := vaddVec st.a (matVec st.D0 x) }
  | .checkedCochainDelta delta =>
      if isZeroVec (matVec st.D1 delta) then
        { st with a := vaddVec st.a delta }
      else st

def runCoupledTrace {nC nE nV : Nat}
    (st : CoupledState nC nE nV) (trace : List (CoupledEdit nC nE nV)) :
    CoupledState nC nE nV :=
  trace.foldl stepCoupledEdit st

theorem shear_preserves_valid {nC nE nV : Nat}
    (st : CoupledState nC nE nV) (hval : ValidCoupledState st)
    (dst src : Fin nE) (hne : dst ≠ src) :
    ValidCoupledState
      { D1 := colAdd st.D1 src dst
      , D0 := rowAdd st.D0 dst src
      , a := vecAddBit st.a dst src } := by
  refine ⟨?_, ?_⟩
  · show ChainLaw (colAdd st.D1 src dst) (rowAdd st.D0 dst src)
    rw [ChainLaw, coupled_mul_shear st.D1 st.D0 dst src hne]
    exact hval.1
  · show matVec (colAdd st.D1 src dst) (vecAddBit st.a dst src) = zeroVec
    rw [coupled_matVec_shear st.D1 st.a dst src hne]
    exact hval.2

theorem gaugeShift_preserves_valid {nC nE nV : Nat}
    (st : CoupledState nC nE nV) (hval : ValidCoupledState st) (x : F2Vec nV) :
    ValidCoupledState (stepCoupledEdit st (.gaugeShift x)) := by
  refine ⟨hval.1, ?_⟩
  dsimp only [stepCoupledEdit]
  rw [matVec_vaddVec, hval.2, matVec_matMul, hval.1, matVec_zeroMat, vaddVec_zeroVec_left]

theorem checkedCochainDelta_preserves_valid {nC nE nV : Nat}
    (st : CoupledState nC nE nV) (hval : ValidCoupledState st) (delta : F2Vec nE) :
    ValidCoupledState (stepCoupledEdit st (.checkedCochainDelta delta)) := by
  dsimp only [stepCoupledEdit]
  by_cases hzero : isZeroVec (matVec st.D1 delta) = true
  · rw [if_pos hzero]
    refine ⟨hval.1, ?_⟩
    have hker : matVec st.D1 delta = zeroVec := (isZeroVec_eq_true_iff _).mp hzero
    rw [matVec_vaddVec, hval.2, hker, vaddVec_zeroVec_left]
  · rw [if_neg hzero]
    exact hval

theorem stepCoupledEdit_preserves_valid {nC nE nV : Nat}
    (st : CoupledState nC nE nV) (hval : ValidCoupledState st) (ed : CoupledEdit nC nE nV) :
    ValidCoupledState (stepCoupledEdit st ed) := by
  cases ed with
  | shear dst src =>
    dsimp only [stepCoupledEdit]
    by_cases hne : (dst != src) = true
    · rw [if_pos hne]
      exact shear_preserves_valid st hval dst src (fin_bne_ne hne)
    · rw [if_neg hne]
      exact hval
  | gaugeShift x => exact gaugeShift_preserves_valid st hval x
  | checkedCochainDelta delta => exact checkedCochainDelta_preserves_valid st hval delta

theorem runCoupledTrace_preserves_valid {nC nE nV : Nat}
    (trace : List (CoupledEdit nC nE nV)) :
    ∀ st : CoupledState nC nE nV, ValidCoupledState st →
      ValidCoupledState (runCoupledTrace st trace) := by
  induction trace with
  | nil =>
    intro st hval
    exact hval
  | cons ed rest ih =>
    intro st hval
    exact ih (stepCoupledEdit st ed) (stepCoupledEdit_preserves_valid st hval ed)

def diamondInitState : CoupledState 2 5 4 :=
  { D1 := diamondD1, D0 := diamondD0, a := zeroVec }

theorem diamondInitState_valid : ValidCoupledState diamondInitState :=
  ⟨diamond_chainLaw, matVec_zeroVec diamondD1⟩

theorem diamond_shears_noncommuting :
    let s1 : CoupledEdit 2 5 4 := .shear 0 3
    let s2 : CoupledEdit 2 5 4 := .shear 3 2
    ValidCoupledState (runCoupledTrace diamondInitState [s1, s2]) ∧
      ValidCoupledState (runCoupledTrace diamondInitState [s2, s1]) ∧
      (runCoupledTrace diamondInitState [s1, s2]).D0 ≠
        (runCoupledTrace diamondInitState [s2, s1]).D0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact runCoupledTrace_preserves_valid [.shear 0 3, .shear 3 2]
      diamondInitState diamondInitState_valid
  · exact runCoupledTrace_preserves_valid [.shear 3 2, .shear 0 3]
      diamondInitState diamondInitState_valid
  · decide

end WitnessedDifference.IncrementalF2Repair.CoupledChain

#print axioms WitnessedDifference.IncrementalF2Repair.tri_toggle_breaks_static_cocycle
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.colAdd_self_cancel
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.vecAddBit_self_cancel
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.coupled_colAdd_rowAdd_mul
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.coupled_preserves_chainLaw
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.coupled_chainLaw_iff
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.coupled_cocycle_transport
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.coupled_flat_transport
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.diamond_chainLaw
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.uncoupled_diamond_breaks_chainLaw
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.coupled_diamond_preserves_chainLaw
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.matVec_vaddVec
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.matVec_matMul
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.isZeroVec_eq_true_iff
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.shear_preserves_valid
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.gaugeShift_preserves_valid
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.checkedCochainDelta_preserves_valid
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.stepCoupledEdit_preserves_valid
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.runCoupledTrace_preserves_valid
#print axioms WitnessedDifference.IncrementalF2Repair.CoupledChain.diamond_shears_noncommuting
