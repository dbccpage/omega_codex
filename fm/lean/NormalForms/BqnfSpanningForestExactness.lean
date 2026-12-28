import SnfRetirement.BqnfSlice
import CochainHodgeAndFsp

/-!
# BqnfSpanningForestExactness — Finite-Graph Integer BQNF (ANA-057 v0.8.0, slice 2)

AuthorityEffect: None. `certified_implies_authorized: false`.

Scope (Bucket C, stated openly): finite directed multigraphs presented by a
vertex type `V`, an edge type `E`, source/target maps, and a supplied spanning
forest witness `SpanningForest` (parent edge, depth, component label, with
incidence, descent, edge-component and unique-root fields). The forest is a
witness, not the output of a search. Infinite complexes and general exact
solvers are out of scope.

Obligations addressed:
- `bqnf.obligation.boundary_exactness` (10): `exact_iff_fundamental_cycles_zero`.
- `bqnf.obligation.boundary_repair_soundness` (11): `tree_potential_repairs`,
  `potential_unique_up_to_component_constant`,
  `aggregate_insert_agrees_with_recompute`,
  `nonzero_fundamental_circulation_rules_out_repair`.
- `obl.mssn.bqnf.exactness_solvability` (12): the pinned `K0` graph
  specialization `k0_exact_iff_fundamental_cycles_zero`.
- `obl.mssn.bqnf.nilpotence` (13): `mssn_bqnf_nilpotence_bridge`, binding
  `SnfRetirement.BqnfSlice.d1_d0_of_declared_face` and
  `NormalForms.CochainHodgeAndFsp.mssn_k0_nilpotence` to the declared
  triangle face of section 13.3 of `nf.mssn.bqnf`.
- `obl.mssn.bqnf.receipt_unverified_firewall` (14): `unverified_fails_closed`,
  `receipt_gate_never_authorizes`.

The spanning-forest pattern (parent / depth / component, fuel recursion on
depth) is the integer lift of the F2 pattern in `SwitchingNormalForm.lean`;
the forest potential here is a signed integer sum along parent edges instead
of a parity. Lean core only: no Mathlib, no `sorry`, no `admit`, no custom
`axiom`, no `native_decide`, no `Classical.choice`.
-/

set_option autoImplicit false

namespace NormalForms.BqnfSpanningForestExactness

open NormalForms.CochainHodgeAndFsp

/-! ## Directed multigraphs and integer cochains -/

/-- A directed multigraph on vertex type `V` and edge type `E`. -/
structure DirGraph (V E : Type) where
  src : E → V
  tgt : E → V

variable {V E : Type} [DecidableEq V] {G : DirGraph V E}

/-- The integer coboundary `d0 α` evaluated on an edge: `α tgt - α src`. -/
def coboundary (G : DirGraph V E) (α : V → Int) (e : E) : Int :=
  α (G.tgt e) - α (G.src e)

/-- The repair residual of a candidate potential `α` against a defect `ω`. -/
def residual (G : DirGraph V E) (α : V → Int) (ω : E → Int) (e : E) : Int :=
  ω e - coboundary G α e

/-- The endpoint of `e` other than `v` (for a loop at `v`, `v` itself). -/
def DirGraph.other (G : DirGraph V E) (v : V) (e : E) : V :=
  if G.src e = v then G.tgt e else G.src e

/-- `v` is an endpoint of `e`. -/
def DirGraph.Incident (G : DirGraph V E) (v : V) (e : E) : Prop :=
  G.src e = v ∨ G.tgt e = v

/-! ## Spanning forests as witnesses -/

/-- A spanning forest of `G`, supplied as a witness. Each non-root vertex
names its parent edge; depth strictly decreases along parent edges; the
component label is constant on every edge and each label has one root. -/
structure SpanningForest (G : DirGraph V E) where
  parent : V → Option E
  depth : V → Nat
  comp : V → Nat
  incident : ∀ v e, parent v = some e → G.Incident v e
  descends : ∀ v e, parent v = some e → depth (G.other v e) < depth v
  edgeComp : ∀ e, comp (G.src e) = comp (G.tgt e)
  rootUnique : ∀ u v, parent u = none → parent v = none → comp u = comp v → u = v

variable {T : SpanningForest G}

/-- Induction along parent edges, by strong induction on depth. -/
theorem SpanningForest.induction (T : SpanningForest G) (P : V → Prop)
    (hroot : ∀ v, T.parent v = none → P v)
    (hstep : ∀ v e, T.parent v = some e → P (G.other v e) → P v) :
    ∀ v, P v := by
  have key : ∀ k v, T.depth v ≤ k → P v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      cases h : T.parent v with
      | none => exact hroot v h
      | some e =>
        have hd := T.descends v e h
        exact absurd (Nat.lt_of_lt_of_le hd hv) (Nat.not_lt_zero _)
    | succ k ih =>
      intro v hv
      cases h : T.parent v with
      | none => exact hroot v h
      | some e =>
        have hd := T.descends v e h
        exact hstep v e h (ih _ (by omega))
  intro v
  exact key (T.depth v) v (Nat.le_refl _)

theorem other_of_src {v : V} {e : E} (h : G.src e = v) : G.other v e = G.tgt e := by
  simp [DirGraph.other, h]

theorem other_of_not_src {v : V} {e : E} (h : ¬ G.src e = v) : G.other v e = G.src e := by
  simp [DirGraph.other, h]

theorem SpanningForest.comp_other (T : SpanningForest G) {v : V} {e : E}
    (h : T.parent v = some e) : T.comp (G.other v e) = T.comp v := by
  have hi := T.incident v e h
  have hc := T.edgeComp e
  rcases hi with hi | hi
  · rw [other_of_src hi, ← hc, hi]
  · by_cases h1 : G.src e = v
    · rw [other_of_src h1, hi]
    · rw [other_of_not_src h1, hc, hi]

/-! ## Roots -/

def rootAux (T : SpanningForest G) : Nat → V → V
  | 0, v => v
  | k + 1, v =>
    match T.parent v with
    | none => v
    | some e => rootAux T k (G.other v e)

/-- The root of the component of `v`, reached by following parent edges. -/
def root (T : SpanningForest G) (v : V) : V :=
  rootAux T (T.depth v) v

theorem rootAux_fuel (T : SpanningForest G) :
    ∀ k₁ k₂ v, T.depth v ≤ k₁ → T.depth v ≤ k₂ → rootAux T k₁ v = rootAux T k₂ v := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ v h1 _
    cases k₂ with
    | zero => rfl
    | succ k₂ =>
      simp only [rootAux]
      cases h : T.parent v with
      | none => rfl
      | some e =>
        have hd := T.descends v e h
        omega
  | succ k₁ ih =>
    intro k₂ v h1 h2
    cases k₂ with
    | zero =>
      simp only [rootAux]
      cases h : T.parent v with
      | none => rfl
      | some e =>
        have hd := T.descends v e h
        omega
    | succ k₂ =>
      simp only [rootAux]
      cases h : T.parent v with
      | none => rfl
      | some e =>
        have hd := T.descends v e h
        dsimp only
        rw [ih k₂ (G.other v e) (by omega) (by omega)]

theorem root_of_none (T : SpanningForest G) {v : V} (h : T.parent v = none) :
    root T v = v := by
  unfold root
  rw [rootAux_fuel T (T.depth v) (T.depth v + 1) v (Nat.le_refl _) (Nat.le_succ _)]
  simp only [rootAux, h]

theorem root_step (T : SpanningForest G) {v : V} {e : E} (h : T.parent v = some e) :
    root T v = root T (G.other v e) := by
  unfold root
  rw [rootAux_fuel T (T.depth v) (T.depth v + 1) v (Nat.le_refl _) (Nat.le_succ _)]
  simp only [rootAux, h]
  have hd := T.descends v e h
  rw [rootAux_fuel T (T.depth v) (T.depth (G.other v e)) (G.other v e) (by omega)
    (Nat.le_refl _)]

theorem root_isRoot (T : SpanningForest G) (v : V) : T.parent (root T v) = none := by
  refine T.induction (fun v => T.parent (root T v) = none) ?_ ?_ v
  · intro v h
    rw [root_of_none T h]
    exact h
  · intro v e h ih
    rw [root_step T h]
    exact ih

theorem comp_root (T : SpanningForest G) (v : V) : T.comp (root T v) = T.comp v := by
  refine T.induction (fun v => T.comp (root T v) = T.comp v) ?_ ?_ v
  · intro v h
    rw [root_of_none T h]
  · intro v e h ih
    rw [root_step T h, ih, T.comp_other h]

theorem root_eq_of_comp (T : SpanningForest G) {u v : V} (h : T.comp u = T.comp v) :
    root T u = root T v := by
  apply T.rootUnique _ _ (root_isRoot T u) (root_isRoot T v)
  rw [comp_root, comp_root, h]

theorem root_edge (T : SpanningForest G) (e : E) :
    root T (G.src e) = root T (G.tgt e) :=
  root_eq_of_comp T (T.edgeComp e)

/-! ## The tree potential -/

/-- The signed contribution of the parent edge `e` of `v` to the tree
potential: stepping from `v` to the other endpoint contributes `-ω e` when
`v` is the source of `e` and `+ω e` when `v` is the target. With this sign,
the potential difference across a parent edge recovers `ω e`. -/
def stepVal (G : DirGraph V E) (ω : E → Int) (v : V) (e : E) : Int :=
  if G.src e = v then - ω e else ω e

theorem stepVal_of_src {ω : E → Int} {v : V} {e : E} (h : G.src e = v) :
    stepVal G ω v e = - ω e := by
  simp [stepVal, h]

theorem stepVal_of_not_src {ω : E → Int} {v : V} {e : E} (h : ¬ G.src e = v) :
    stepVal G ω v e = ω e := by
  simp [stepVal, h]

def potAux (T : SpanningForest G) (ω : E → Int) : Nat → V → Int
  | 0, _ => 0
  | k + 1, v =>
    match T.parent v with
    | none => 0
    | some e => stepVal G ω v e + potAux T ω k (G.other v e)

/-- The tree potential of `ω` along the forest `T`: the signed sum of `ω`
over the forest path from `v` up to its root, with root value `0`. -/
def treePot (T : SpanningForest G) (ω : E → Int) (v : V) : Int :=
  potAux T ω (T.depth v) v

theorem potAux_fuel (T : SpanningForest G) (ω : E → Int) :
    ∀ k₁ k₂ v, T.depth v ≤ k₁ → T.depth v ≤ k₂ → potAux T ω k₁ v = potAux T ω k₂ v := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ v h1 _
    cases k₂ with
    | zero => rfl
    | succ k₂ =>
      simp only [potAux]
      cases h : T.parent v with
      | none => rfl
      | some e =>
        have hd := T.descends v e h
        omega
  | succ k₁ ih =>
    intro k₂ v h1 h2
    cases k₂ with
    | zero =>
      simp only [potAux]
      cases h : T.parent v with
      | none => rfl
      | some e =>
        have hd := T.descends v e h
        omega
    | succ k₂ =>
      simp only [potAux]
      cases h : T.parent v with
      | none => rfl
      | some e =>
        have hd := T.descends v e h
        dsimp only
        rw [ih k₂ (G.other v e) (by omega) (by omega)]

theorem treePot_root (T : SpanningForest G) (ω : E → Int) {v : V}
    (h : T.parent v = none) : treePot T ω v = 0 := by
  unfold treePot
  rw [potAux_fuel T ω (T.depth v) (T.depth v + 1) v (Nat.le_refl _) (Nat.le_succ _)]
  simp only [potAux, h]

theorem treePot_step (T : SpanningForest G) (ω : E → Int) {v : V} {e : E}
    (h : T.parent v = some e) :
    treePot T ω v = stepVal G ω v e + treePot T ω (G.other v e) := by
  unfold treePot
  rw [potAux_fuel T ω (T.depth v) (T.depth v + 1) v (Nat.le_refl _) (Nat.le_succ _)]
  simp only [potAux, h]
  have hd := T.descends v e h
  rw [potAux_fuel T ω (T.depth v) (T.depth (G.other v e)) (G.other v e) (by omega)
    (Nat.le_refl _)]

/-- On a parent edge, the tree potential recovers the defect value. -/
theorem treePot_parent_edge (T : SpanningForest G) (ω : E → Int) {v : V} {e : E}
    (h : T.parent v = some e) : coboundary G (treePot T ω) e = ω e := by
  have hi := T.incident v e h
  have hstep := treePot_step T ω h
  have hd := T.descends v e h
  rcases hi with hi | hi
  · rw [stepVal_of_src hi, other_of_src hi] at hstep
    unfold coboundary
    rw [hi]
    omega
  · by_cases h1 : G.src e = v
    · -- A loop parent edge contradicts descent.
      rw [other_of_src h1, hi] at hd
      exact absurd hd (Nat.lt_irrefl _)
    · rw [stepVal_of_not_src h1, other_of_not_src h1] at hstep
      unfold coboundary
      rw [hi]
      omega

/-- A forest edge is one that some vertex names as its parent edge. -/
def IsForestEdge (T : SpanningForest G) (e : E) : Prop :=
  ∃ v, T.parent v = some e

/-- The signed circulation of `ω` around the fundamental cycle of a
non-forest edge `e`: `ω e` plus the signed tree-path sums from the target of
`e` up to the root and back down to the source. By the definition of
`treePot`, this equals `ω e - (treePot (tgt e) - treePot (src e))`, the
residual of the tree potential on `e`. -/
def fundCirc (T : SpanningForest G) (ω : E → Int) (e : E) : Int :=
  ω e - (treePot T ω (G.tgt e) - treePot T ω (G.src e))

theorem fundCirc_eq_residual (T : SpanningForest G) (ω : E → Int) (e : E) :
    fundCirc T ω e = residual G (treePot T ω) ω e :=
  rfl

/-- On a forest edge the fundamental circulation is zero with no
hypothesis: the tree potential recovers `ω` there. -/
theorem fundCirc_of_forest_edge (T : SpanningForest G) (ω : E → Int) {e : E}
    (hfe : IsForestEdge T e) : fundCirc T ω e = 0 := by
  obtain ⟨v, hv⟩ := hfe
  have h := treePot_parent_edge T ω hv
  unfold fundCirc coboundary at *
  omega

/-- The chord hypothesis extends to every edge. The case split is on the
decidable integer equation `fundCirc T ω e = 0`, not on the forest-edge
proposition, so the argument stays free of `Classical.choice`: a nonzero
circulation would give `¬ IsForestEdge T e` (a forest edge has zero
circulation), and then the chord hypothesis applies. -/
theorem fundCirc_zero_of_chords (T : SpanningForest G) (ω : E → Int)
    (hcirc : ∀ e, ¬ IsForestEdge T e → fundCirc T ω e = 0) (e : E) :
    fundCirc T ω e = 0 := by
  by_cases h0 : fundCirc T ω e = 0
  · exact h0
  · exfalso
    exact h0 (hcirc e (fun hfe => h0 (fundCirc_of_forest_edge T ω hfe)))

/-- The step value of a coboundary is a potential difference. -/
theorem stepVal_of_coboundary (G : DirGraph V E) (β : V → Int) {v : V} {e : E}
    (hi : G.Incident v e) :
    stepVal G (coboundary G β) v e = β v - β (G.other v e) := by
  rcases hi with hi | hi
  · rw [stepVal_of_src hi, other_of_src hi]
    unfold coboundary
    rw [hi]
    omega
  · by_cases h1 : G.src e = v
    · rw [stepVal_of_src h1, other_of_src h1]
      unfold coboundary
      rw [h1, hi]
      omega
    · rw [stepVal_of_not_src h1, other_of_not_src h1]
      unfold coboundary
      rw [hi]

/-- The tree potential of a coboundary is the potential minus its root value. -/
theorem treePot_coboundary (T : SpanningForest G) (β : V → Int) (v : V) :
    treePot T (coboundary G β) v = β v - β (root T v) := by
  refine T.induction (fun v => treePot T (coboundary G β) v = β v - β (root T v)) ?_ ?_ v
  · intro v h
    rw [treePot_root T _ h, root_of_none T h]
    omega
  · intro v e h ih
    rw [treePot_step T _ h, stepVal_of_coboundary G β (T.incident v e h), ih,
      root_step T h]
    omega

/-! ## Obligation 10: boundary exactness on a finite graph with a forest -/

/-- `bqnf.obligation.boundary_exactness`, scoped to finite directed
multigraphs with a supplied spanning forest witness: an integer 1-cochain
`ω` is a coboundary `d0 α` for some potential `α` if and only if every
fundamental cycle of the forest (one per non-forest edge) has zero signed
circulation. Forest edges need no hypothesis: the tree potential recovers
`ω` on them by `treePot_parent_edge`. -/
theorem exact_iff_fundamental_cycles_zero (T : SpanningForest G) (ω : E → Int) :
    (∃ α : V → Int, ∀ e, coboundary G α e = ω e) ↔
      ∀ e, ¬ IsForestEdge T e → fundCirc T ω e = 0 := by
  constructor
  · intro hex e _
    obtain ⟨β, hβ⟩ := hex
    have hω : ω = coboundary G β := funext (fun e => (hβ e).symm)
    have hpot : ∀ v, treePot T ω v = β v - β (root T v) := by
      intro v
      rw [hω]
      exact treePot_coboundary T β v
    unfold fundCirc
    rw [hpot, hpot, root_edge T e]
    have hbe := hβ e
    unfold coboundary at hbe
    omega
  · intro hcirc
    refine ⟨treePot T ω, fun e => ?_⟩
    have hc := fundCirc_zero_of_chords T ω hcirc e
    unfold fundCirc coboundary at *
    omega

/-! ## Obligation 11: boundary repair soundness -/

/-- `bqnf.obligation.boundary_repair_soundness`, first part: under the
fundamental-cycle hypothesis of `exact_iff_fundamental_cycles_zero`, the
tree potential cancels the defect on every edge. -/
theorem tree_potential_repairs (T : SpanningForest G) (ω : E → Int)
    (hcirc : ∀ e, ¬ IsForestEdge T e → fundCirc T ω e = 0) (e : E) :
    residual G (treePot T ω) ω e = 0 := by
  rw [← fundCirc_eq_residual]
  exact fundCirc_zero_of_chords T ω hcirc e

/-- Two exact potentials for the same defect differ by a constant on each
forest component: their difference at a vertex equals their difference at
the component root. -/
theorem potential_difference_eq_root_difference (T : SpanningForest G)
    {α β : V → Int} {ω : E → Int}
    (hα : ∀ e, coboundary G α e = ω e) (hβ : ∀ e, coboundary G β e = ω e) (v : V) :
    α v - β v = α (root T v) - β (root T v) := by
  refine T.induction
    (fun v => α v - β v = α (root T v) - β (root T v)) ?_ ?_ v
  · intro v h
    rw [root_of_none T h]
  · intro v e h ih
    have hi := T.incident v e h
    have hstep : α v - β v = α (G.other v e) - β (G.other v e) := by
      have hαe := hα e
      have hβe := hβ e
      unfold coboundary at hαe hβe
      rcases hi with hi | hi
      · rw [other_of_src hi]
        rw [hi] at hαe hβe
        omega
      · by_cases h1 : G.src e = v
        · have hd := T.descends v e h
          rw [other_of_src h1, hi] at hd
          exact absurd hd (Nat.lt_irrefl _)
        · rw [other_of_not_src h1]
          rw [hi] at hαe hβe
          omega
    rw [root_step T h, ← ih, hstep]

/-- Uniqueness up to a constant per connected component (component in the
forest sense): exact potentials for one defect have the same difference at
any two vertices of one component. -/
theorem potential_unique_up_to_component_constant (T : SpanningForest G)
    {α β : V → Int} {ω : E → Int}
    (hα : ∀ e, coboundary G α e = ω e) (hβ : ∀ e, coboundary G β e = ω e)
    {u v : V} (hcomp : T.comp u = T.comp v) :
    α u - β u = α v - β v := by
  rw [potential_difference_eq_root_difference T hα hβ u,
    potential_difference_eq_root_difference T hα hβ v,
    root_eq_of_comp T hcomp]

/-- Quotient-respecting aggregate consistency: appending one integer
(region, amount) row to a grouped integer sum agrees with recomputing the
group sum from the full list. This is the aggregate half of the repair
statement in the retired BQNF slice, applied here unchanged. -/
theorem aggregate_insert_agrees_with_recompute
    (rows : List SnfRetirement.BqnfSlice.Row) (region : String) (amount : Int) :
    SnfRetirement.BqnfSlice.groupSum (rows ++ [(region, amount)]) region =
      SnfRetirement.BqnfSlice.groupSum rows region + amount :=
  SnfRetirement.BqnfSlice.insert_agrees_with_recomputed_group_sum rows region amount

/-- A nonzero signed circulation on one fundamental cycle rules out every
exact repair potential. -/
theorem nonzero_fundamental_circulation_rules_out_repair
    (T : SpanningForest G) (ω : E → Int) {e : E}
    (hfe : ¬ IsForestEdge T e) (hcirc : fundCirc T ω e ≠ 0) :
    ¬ ∃ α : V → Int, ∀ e, coboundary G α e = ω e := by
  intro hex
  exact hcirc (((exact_iff_fundamental_cycles_zero T ω).mp hex) e hfe)

/-! ## Obligation 12: the pinned K0 graph specialization -/

/-- Vertices of the pinned K0 complex of `nf.mssn.bqnf`: 4 vertices. -/
inductive K0V where
  | v0 | v1 | v2 | v3
  deriving DecidableEq, Repr

/-- Edges of the pinned K0 complex: 5 edges. Edge endpoints are read off the
declared incidence `d1_K0` in `CochainHodgeAndFsp`: `e0 : v0 → v1`,
`e1 : v1 → v2`, `e2 : v0 → v2`, `e3 : v0 → v3`, `e4 : v1 → v3`. -/
inductive K0E where
  | e0 | e1 | e2 | e3 | e4
  deriving DecidableEq, Repr

/-- The pinned K0 graph: 4 vertices, 5 edges, 1 face. -/
def k0Graph : DirGraph K0V K0E where
  src
    | .e0 => .v0
    | .e1 => .v1
    | .e2 => .v0
    | .e3 => .v0
    | .e4 => .v1
  tgt
    | .e0 => .v1
    | .e1 => .v2
    | .e2 => .v2
    | .e3 => .v3
    | .e4 => .v3

/-- A spanning forest of the pinned K0 graph: root `v0`, parent edges
`e0` (for `v1`), `e2` (for `v2`), `e3` (for `v3`); one component. -/
def k0Forest : SpanningForest k0Graph where
  parent
    | .v0 => none
    | .v1 => some .e0
    | .v2 => some .e2
    | .v3 => some .e3
  depth
    | .v0 => 0
    | _ => 1
  comp := fun _ => 0
  incident := by
    intro v e h
    cases v <;> cases e <;> simp [k0Graph, DirGraph.Incident] at h ⊢
  descends := by
    intro v e h
    cases v <;> cases e <;> simp [k0Graph, DirGraph.other] at h ⊢
  edgeComp := by
    intro e
    rfl
  rootUnique := by
    intro u v hu hv _
    cases u <;> cases v <;> simp at hu hv ⊢

/-- `obl.mssn.bqnf.exactness_solvability`, finite-graph specialization:
exactness on the pinned K0 graph is the fundamental-cycle condition for the
supplied forest `k0Forest`. Infinite-complex solvers are out of scope. -/
theorem k0_exact_iff_fundamental_cycles_zero (ω : K0E → Int) :
    (∃ α : K0V → Int, ∀ e, coboundary k0Graph α e = ω e) ↔
      ∀ e, ¬ IsForestEdge k0Forest e → fundCirc k0Forest ω e = 0 :=
  exact_iff_fundamental_cycles_zero k0Forest ω

/-- Every coboundary on the pinned K0 graph is exact, with the potential
itself as the witness. -/
theorem k0_coboundary_is_exact (α : K0V → Int) :
    ∃ β : K0V → Int, ∀ e, coboundary k0Graph β e = coboundary k0Graph α e :=
  ⟨α, fun _ => rfl⟩

/-! ## Obligation 13: nilpotence bridge to the declared triangle face -/

/-- The declared triangle face of section 13.3 of `nf.mssn.bqnf`, as a
`SnfRetirement.BqnfSlice.Tri` on K0 vertices: arrows `v0 → v1`, `v1 → v2`, `v2 → v0`.
These are the K0 edges `e0`, `e1` and the reverse of `e2`, matching the
face preimage `d2_K0 c = (c, c, -c, 0, 0)`. -/
def k0DeclaredFace : SnfRetirement.BqnfSlice.Tri K0V :=
  ⟨⟨.v0, .v1⟩, ⟨.v1, .v2⟩, ⟨.v2, .v0⟩⟩

theorem k0_declared_face_edges :
    k0Graph.src K0E.e0 = K0V.v0 ∧ k0Graph.tgt K0E.e0 = K0V.v1 ∧
    k0Graph.src K0E.e1 = K0V.v1 ∧ k0Graph.tgt K0E.e1 = K0V.v2 ∧
    k0Graph.src K0E.e2 = K0V.v0 ∧ k0Graph.tgt K0E.e2 = K0V.v2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `obl.mssn.bqnf.nilpotence` bridge: the statement references the declared
triangle face data `k0DeclaredFace`. On that face, `d1 (d0 α) = 0` by the
retired-slice theorem `SnfRetirement.BqnfSlice.d1_d0_of_declared_face` (the three arrows
chain head to tail by `rfl`), and the pinned K0 incidence satisfies
`d1_K0 (d2_K0 c) = 0` by `mssn_k0_nilpotence`. -/
theorem mssn_bqnf_nilpotence_bridge (α : K0V → Int) (c : Int) :
    SnfRetirement.BqnfSlice.d1 (SnfRetirement.BqnfSlice.d0 α) k0DeclaredFace = 0 ∧
      ∀ v : Fin 4, d1_K0 (d2_K0 c) v = 0 :=
  ⟨SnfRetirement.BqnfSlice.d1_d0_of_declared_face α k0DeclaredFace rfl rfl rfl,
   fun v => mssn_k0_nilpotence c v⟩

/-! ## Obligation 14: receipt firewall -/

/-- Receipt status at the wire boundary of `nf.mssn.bqnf`: a submitted
exactness assertion starts unverified; solver replay either verifies or
refuses it. -/
inductive ReceiptStatus where
  | unverified
  | verified
  | refused
  deriving DecidableEq, Repr

/-- Outcomes the receipt gate can produce. The `authorized` outcome exists
in the type so that its unreachability is a stated theorem, not an omission. -/
inductive GateOutcome where
  | blocked
  | certified
  | authorized
  deriving DecidableEq, Repr

/-- The receipt gate: unverified and refused receipts fail closed
(`blocked`); a verified receipt reaches `certified`. No status maps to
`authorized`. -/
def receiptGate : ReceiptStatus → GateOutcome
  | .unverified => .blocked
  | .verified => .certified
  | .refused => .blocked

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

/-- The authority effect attached to every receipt status is `none`. -/
def receiptAuthorityEffect : ReceiptStatus → AuthorityEffect
  | _ => .none

/-- `obl.mssn.bqnf.receipt_unverified_firewall`: an unverified receipt
fails closed; it reaches neither `certified` nor `authorized`. -/
theorem unverified_fails_closed :
    receiptGate ReceiptStatus.unverified = GateOutcome.blocked ∧
    receiptGate ReceiptStatus.unverified ≠ GateOutcome.certified ∧
    receiptGate ReceiptStatus.unverified ≠ GateOutcome.authorized :=
  ⟨rfl, by decide, by decide⟩

/-- No receipt status reaches `authorized` through the gate:
`certified_implies_authorized` is false at this gate. -/
theorem receipt_gate_never_authorizes (s : ReceiptStatus) :
    receiptGate s ≠ GateOutcome.authorized := by
  cases s <;> decide

/-- Certification at this gate does not produce authorization, and the
authority effect of every status is `none`. -/
theorem certified_does_not_authorize (s : ReceiptStatus)
    (_h : receiptGate s = GateOutcome.certified) :
    receiptGate s ≠ GateOutcome.authorized ∧
    receiptAuthorityEffect s = AuthorityEffect.none :=
  ⟨receipt_gate_never_authorizes s, rfl⟩

#print axioms exact_iff_fundamental_cycles_zero
#print axioms tree_potential_repairs
#print axioms potential_difference_eq_root_difference
#print axioms potential_unique_up_to_component_constant
#print axioms aggregate_insert_agrees_with_recompute
#print axioms nonzero_fundamental_circulation_rules_out_repair
#print axioms k0_exact_iff_fundamental_cycles_zero
#print axioms k0_coboundary_is_exact
#print axioms k0_declared_face_edges
#print axioms mssn_bqnf_nilpotence_bridge
#print axioms unverified_fails_closed
#print axioms receipt_gate_never_authorizes
#print axioms certified_does_not_authorize
#print axioms SpanningForest.induction
#print axioms other_of_src
#print axioms other_of_not_src
#print axioms SpanningForest.comp_other
#print axioms rootAux_fuel
#print axioms root_of_none
#print axioms root_step
#print axioms root_isRoot
#print axioms comp_root
#print axioms root_eq_of_comp
#print axioms root_edge
#print axioms stepVal_of_src
#print axioms stepVal_of_not_src
#print axioms potAux_fuel
#print axioms treePot_root
#print axioms treePot_step
#print axioms treePot_parent_edge
#print axioms fundCirc_eq_residual
#print axioms fundCirc_of_forest_edge
#print axioms fundCirc_zero_of_chords
#print axioms stepVal_of_coboundary
#print axioms treePot_coboundary

end NormalForms.BqnfSpanningForestExactness
