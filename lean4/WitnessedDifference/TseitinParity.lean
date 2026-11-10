import WitnessedDifference.ContextParityCertificates

/-!
# Tseitin handshake parity: odd total charge is infeasible on any edge list

Source: PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`, path
`workflows/tasks/certified_challenges/c042_sat_with_drat_certificates/judge_packet/cases/c042_base_25.json`
through `c042_base_32.json` (fields `family = tseitin`, `vertices`, `edges`, `charges`,
`expected_kind`; the cases are read with `git show` from the pinned revision, only
`c042_base_26.json` is in the sparse checkout). This module is a Lean 4.33 core-only
reconstruction, not a copy. The legacy side checks the eight instances (cycles C3, C4, the
complete graph K4 and C5, each with an even and an odd total charge) by SAT solving with
DRAT certificates. The legacy states the general claim as the family specification:
`workflows/tasks/certified_challenges/c042_sat_with_drat_certificates/CHALLENGE.md`
(section 3 item 4: Tseitin parity formulas on connected graphs, at most 60 vertices, degree
at most 4; odd total charge is unsatisfiable, even charge satisfiable) and
`participant_packet/TASK.md` (odd total charge is unconditionally unsatisfiable). This module
carries the odd-charge direction as a theorem, without connectivity, degree or size limits.

Layer: structural obstruction. An odd total charge cannot be met by edge variables, because
each edge variable is counted at two endpoints. It is not a SAT solver, not a DRAT checker,
not an operational specification and not a performed witnessing.

Content. The incidence of a graph is built from an edge list (`incAux`, `incidence`): the
context of a vertex lists the indices of the edges meeting it, a self-loop listed twice.
`incidence_allEven` states that every edge index has even degree in the incidence when all
endpoints are below `n`; its proof is the handshake count. `handshake_total_even` uses
`WitnessedDifference.ContextParityCertificates.total_even` to show that, for any Bool
assignment to the edges, the sum over vertices of the incident edge values is even.
`handshake_xor` restates it as: the xor over vertices of the incident-edge parities is
false. `tseitin_odd_unsat` states that if the total charge is odd, no assignment meets every
vertex constraint. Decided instances: `tseitin_c3_even_sat`, `tseitin_c4_even_sat`,
`tseitin_k4_even_sat`, `tseitin_c5_even_sat` give explicit satisfying assignments for cases
25, 27, 29, 31; `tseitin_c3_odd_unsat`, `tseitin_c4_odd_unsat`, `tseitin_k4_odd_unsat`,
`tseitin_c5_odd_unsat` follow from `tseitin_odd_unsat` (not by enumeration) for cases 26,
28, 30, 32.

Admissions: `S0_lean_core_host`; the chosen carrier (vertices are `Nat` below `n`, edges are
pairs of `Nat`, edge assignments are `Nat -> Bool`); well-formedness (every endpoint below
`n`); charges are `Bool` (the field F2); `DecidableEq` on `Nat`; the readout of a vertex
constraint as the parity of the sum of the 0/1 values of its incident edges.

Restated: (1) the legacy claim is "UNSAT iff odd charge" on connected graphs; only the direction "odd charge
implies UNSAT" is carried as a theorem, the other direction is not derived (see Left out).
(2) The legacy checks by SAT/DRAT; here the unsatisfiable instances follow from
the general theorem, and the satisfiable ones from explicit witnesses decided by `decide`. (3) The legacy limits (connected graphs, degree at most 4, at most 60 vertices) are dropped for
the forward direction: it needs none of them; multi-edges and self-loops are allowed. (4) Well-formedness of endpoints is an explicit hypothesis;
`out_of_range_edge_sat` shows it cannot be dropped.

Left out: the converse (an even total charge on a connected graph is satisfiable) is only a
legacy specification (connected graphs only); it is not derived here and connectivity is not encoded. So
"UNSAT iff odd charge" is carried in one direction plus eight decided instances.
`disconnected_even_unsat` shows that on a disconnected graph an even total charge can still
be unsatisfiable, so connectivity would be needed for the converse. The DRAT certificates
are not reproduced. The overlap with `WdpBatch6.toric_star_syndrome_sum_zero` (the same
handshake on a fixed lattice) is cited, not imported.

Negative fixtures: `out_of_range_edge_sat` (an edge with an endpoint outside `0..n-1` makes an
odd total charge satisfiable, so well-formedness is needed); `disconnected_even_unsat` (even
total charge, unsatisfiable, so the converse needs connectivity);
`self_loop_odd_unsat` and `multi_edge_odd_unsat` check that self-loops and doubled edges
are covered by the general theorem.

No minimum or bound is claimed.
-/

namespace WitnessedDifference.TseitinParity

open WitnessedDifference.ContextParityCertificates

/-- Edge indices of the edge list `es` (numbered from `k`) incident to vertex `v`. An edge
`(a, b)` contributes its index once for each endpoint equal to `v`, so a self-loop `(v, v)`
contributes twice. -/
def incAux (v : Nat) : Nat → List (Nat × Nat) → List Nat
  | _, [] => []
  | k, (a, b) :: es =>
      (if a = v then [k] else []) ++ (if b = v then [k] else []) ++ incAux v (k + 1) es

/-- Incidence contexts of a graph on vertices `0..n-1`: one context per vertex. -/
def incidence (n : Nat) (es : List (Nat × Nat)) : List (List Nat) :=
  (List.range n).map (fun v => incAux v 0 es)

/-- Numeric value (0 or 1) of an edge assignment at an edge index. -/
def val (x : Nat → Bool) (k : Nat) : Nat := if x k then 1 else 0

/-- Every endpoint of every edge is a vertex below `n`. -/
def WF (n : Nat) (es : List (Nat × Nat)) : Prop := ∀ p ∈ es, p.1 < n ∧ p.2 < n

instance (n : Nat) (es : List (Nat × Nat)) : Decidable (WF n es) := by
  unfold WF; infer_instance

/-- Vertex `v` has charge `ch v` (a parity): the 0/1 values of its incident edges sum to a
number of that parity. -/
def VertexOK (es : List (Nat × Nat)) (ch : Nat → Bool) (x : Nat → Bool)
    (v : Nat) : Prop :=
  ctxSum (val x) (incAux v 0 es) % 2 = (if ch v then 1 else 0)

instance (es : List (Nat × Nat)) (ch : Nat → Bool) (x : Nat → Bool) (v : Nat) :
    Decidable (VertexOK es ch x v) := by
  unfold VertexOK; infer_instance

/-- The Tseitin system with charges `ch` on the graph `(n, es)` is satisfiable. -/
def Sat (n : Nat) (es : List (Nat × Nat)) (ch : Nat → Bool) : Prop :=
  ∃ x : Nat → Bool, ∀ v, v < n → VertexOK es ch x v

theorem val_le (x : Nat → Bool) (k : Nat) : val x k ≤ 1 := by
  unfold val; cases x k <;> simp

/-- Total charge over vertices `0..n-1`, as a natural number. -/
def chargeSum (n : Nat) (ch : Nat → Bool) : Nat :=
  ((List.range n).map (fun v => if ch v then 1 else 0)).sum

/-! ### Part A: the handshake count -/

theorem sum_map_add (L : List Nat) (f g : Nat → Nat) :
    (L.map (fun v => f v + g v)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_zero (L : List Nat) : (L.map (fun _ => 0)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Exactly one vertex below `n` equals `a`, when `a < n`. -/
theorem sum_indicator (a n : Nat) (h : a < n) :
    ((List.range n).map (fun v => if a = v then 1 else 0)).sum = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rcases Nat.lt_or_ge a m with h1 | h1
    · rw [ih h1]
      have : ¬ a = m := by omega
      simp [this]
    · have h2 : a = m := by omega
      subst h2
      have : ((List.range a).map (fun v => if a = v then 1 else 0)).sum = 0 := by
        have hz : (List.range a).map (fun v => if a = v then 1 else 0)
            = (List.range a).map (fun _ => 0) := by
          apply List.map_congr_left
          intro v hv
          have : v < a := List.mem_range.mp hv
          have : ¬ a = v := by omega
          simp [this]
        rw [hz]; exact sum_map_zero _
      rw [this]; simp

/-- One edge `(a, b)` numbered `k`: summed over the vertices below `n`, the number of
occurrences of `j` in the contribution of this edge is 2 when `k = j` and 0 otherwise. -/
theorem head_count (j k a b n : Nat) (ha : a < n) (hb : b < n) :
    ((List.range n).map (fun v =>
      ((if a = v then [k] else []) ++ (if b = v then [k] else [])).count j)).sum
      = if k = j then 2 else 0 := by
  have hpt : ∀ v, ((if a = v then [k] else []) ++ (if b = v then [k] else [])).count j
      = (if k = j then 1 else 0) * (if a = v then 1 else 0)
        + (if k = j then 1 else 0) * (if b = v then 1 else 0) := by
    intro v
    rw [List.count_append]
    by_cases h1 : a = v <;> by_cases h2 : b = v <;> by_cases h3 : k = j <;>
      simp [h1, h2, h3]
  have hs : ((List.range n).map (fun v =>
      ((if a = v then [k] else []) ++ (if b = v then [k] else [])).count j)).sum
      = ((List.range n).map (fun v =>
          (if k = j then 1 else 0) * (if a = v then 1 else 0)
          + (if k = j then 1 else 0) * (if b = v then 1 else 0))).sum := by
    congr 1
    apply List.map_congr_left
    intro v _
    exact hpt v
  rw [hs, sum_map_add]
  have hm : ∀ (c : Nat) (p : Nat), ((List.range n).map (fun v =>
      c * (if p = v then 1 else 0))).sum = c * ((List.range n).map
        (fun v => if p = v then 1 else 0)).sum := by
    intro c p
    induction (List.range n) with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, Nat.mul_add]
  rw [hm, hm, sum_indicator a n ha, sum_indicator b n hb]
  by_cases h3 : k = j <;> simp [h3]

/-- Handshake count: for any edge list whose endpoints are below `n`, any start index `k`
and any `j`, the occurrences of `j` over all vertex contexts add up to an even number. -/
theorem count_even (n j : Nat) (es : List (Nat × Nat)) (hw : WF n es) :
    ∀ k, ((List.range n).map (fun v => (incAux v k es).count j)).sum % 2 = 0 := by
  induction es with
  | nil =>
    intro k
    have : (List.range n).map (fun v => (incAux v k []).count j)
        = (List.range n).map (fun _ => 0) := by
      apply List.map_congr_left
      intro v _
      simp [incAux]
    rw [this, sum_map_zero]
  | cons e es ih =>
    intro k
    obtain ⟨a, b⟩ := e
    have hab := hw (a, b) List.mem_cons_self
    have hrest : WF n es := fun p hp => hw p (List.mem_cons_of_mem _ hp)
    have h1 : ∀ v, (incAux v k ((a, b) :: es)).count j
        = ((if a = v then [k] else []) ++ (if b = v then [k] else [])).count j
          + (incAux v (k + 1) es).count j := by
      intro v
      simp only [incAux]
      rw [List.count_append]
    have h2 : ((List.range n).map (fun v => (incAux v k ((a, b) :: es)).count j)).sum
        = ((List.range n).map (fun v =>
            ((if a = v then [k] else []) ++ (if b = v then [k] else [])).count j)).sum
          + ((List.range n).map (fun v => (incAux v (k + 1) es).count j)).sum := by
      rw [← sum_map_add]
      congr 1
      apply List.map_congr_left
      intro v _
      exact h1 v
    rw [h2, head_count j k a b n hab.1 hab.2]
    have := ih hrest (k + 1)
    rcases Nat.decEq k j with h3 | h3
    · rw [if_neg h3]; omega
    · rw [if_pos h3]; omega

theorem incidence_allEven (n : Nat) (es : List (Nat × Nat)) (hw : WF n es) :
    AllEven (incidence n es) := by
  intro r
  unfold degree incidence
  rw [List.count_flatten, List.map_map]
  exact count_even n r es hw 0

/-- The sum over vertices of the sum of incident edge values is even, for every edge
assignment. This is `total_even` applied to the incidence. -/
theorem handshake_total_even (n : Nat) (es : List (Nat × Nat)) (hw : WF n es)
    (x : Nat → Bool) :
    ((List.range n).map (fun v => ctxSum (val x) (incAux v 0 es))).sum % 2 = 0 := by
  have h := total_even (val x) (incidence n es) (incidence_allEven n es hw)
  unfold total incidence at h
  rw [List.map_map] at h
  exact h

theorem xor_step (b : Bool) (p q : Nat) :
    xor (xor b (p % 2 == 1)) (q % 2 == 1) = xor b ((p + q) % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
    rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  all_goals
    have h : (p + q) % 2 = (p % 2 + q % 2) % 2 := Nat.add_mod _ _ _
    rw [h, hp, hq]
    cases b <;> decide

theorem xor_eq_sum_mod (L : List Nat) (f : Nat → Nat) :
    (L.foldl (fun acc v => xor acc (f v % 2 == 1)) false) = ((L.map f).sum % 2 == 1) := by
  have gen : ∀ (b : Bool), (L.foldl (fun acc v => xor acc (f v % 2 == 1)) b)
      = (xor b ((L.map f).sum % 2 == 1)) := by
    induction L with
    | nil => intro b; simp
    | cons a as ih =>
      intro b
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      exact xor_step b (f a) (as.map f).sum
  have := gen false
  simpa using this

/-- Handshake in xor form: for any edge list with endpoints below `n` and any Bool
assignment to the edges, the xor over all vertices of the parity of the incident edge
values is false. -/
theorem handshake_xor (n : Nat) (es : List (Nat × Nat)) (hw : WF n es) (x : Nat → Bool) :
    (List.range n).foldl
      (fun acc v => xor acc (ctxSum (val x) (incAux v 0 es) % 2 == 1)) false = false := by
  rw [xor_eq_sum_mod]
  have h := handshake_total_even n es hw x
  rw [h]; rfl

/-! ### Part B: odd total charge is infeasible -/

theorem sum_mod_congr (L : List Nat) (f g : Nat → Nat)
    (h : ∀ v ∈ L, f v % 2 = g v % 2) : (L.map f).sum % 2 = (L.map g).sum % 2 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- If the total charge is odd, no assignment of the edges meets every vertex constraint.
General in the graph: any edge list (multi-edges and self-loops allowed) with endpoints
below `n`. -/
theorem tseitin_odd_unsat (n : Nat) (es : List (Nat × Nat)) (ch : Nat → Bool)
    (hw : WF n es) (ho : chargeSum n ch % 2 = 1) : ¬ Sat n es ch := by
  rintro ⟨x, hx⟩
  have h1 := handshake_total_even n es hw x
  have h2 := sum_mod_congr (List.range n) (fun v => ctxSum (val x) (incAux v 0 es))
    (fun v => if ch v then 1 else 0) (fun v hv => by
      have h := hx v (List.mem_range.mp hv)
      simp only [VertexOK] at h
      rw [h]; cases ch v <;> rfl)
  unfold chargeSum at ho
  omega

/-! ### Part C: the eight decided cases (c042 cases 25-32) -/

/-- Charges given as a list of 0/1 literals, read as parities; out of range is false. -/
def chargeOf (l : List Nat) (v : Nat) : Bool := l.getD v 0 == 1

def c3 : List (Nat × Nat) := [(0, 1), (1, 2), (2, 0)]
def c4 : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 0)]
def k4 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def c5 : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

theorem tseitin_c3_even_sat : Sat 3 c3 (chargeOf [0, 0, 0]) :=
  ⟨fun _ => false, by decide⟩

theorem tseitin_c3_odd_unsat : ¬ Sat 3 c3 (chargeOf [1, 0, 0]) :=
  tseitin_odd_unsat 3 c3 _ (by decide) (by decide)

theorem tseitin_c4_even_sat : Sat 4 c4 (chargeOf [1, 1, 0, 0]) :=
  ⟨fun k => k == 0, by decide⟩

theorem tseitin_c4_odd_unsat : ¬ Sat 4 c4 (chargeOf [1, 0, 0, 0]) :=
  tseitin_odd_unsat 4 c4 _ (by decide) (by decide)

theorem tseitin_k4_even_sat : Sat 4 k4 (chargeOf [0, 0, 0, 0]) :=
  ⟨fun _ => false, by decide⟩

theorem tseitin_k4_odd_unsat : ¬ Sat 4 k4 (chargeOf [1, 1, 1, 0]) :=
  tseitin_odd_unsat 4 k4 _ (by decide) (by decide)

theorem tseitin_c5_even_sat : Sat 5 c5 (chargeOf [1, 0, 1, 0, 0]) :=
  ⟨fun k => k == 0 || k == 1, by decide⟩

theorem tseitin_c5_odd_unsat : ¬ Sat 5 c5 (chargeOf [1, 1, 1, 0, 0]) :=
  tseitin_odd_unsat 5 c5 _ (by decide) (by decide)

/-! ### Negative fixtures -/

/-- Without well-formedness the obstruction fails: the edge `(0, 5)` has an endpoint outside
`0..1`, the total charge on vertices 0, 1 is odd, and the system is still satisfiable. -/
theorem out_of_range_edge_sat :
    ¬ WF 2 [(0, 5)] ∧ chargeSum 2 (chargeOf [1, 0]) % 2 = 1 ∧
      Sat 2 [(0, 5)] (chargeOf [1, 0]) :=
  ⟨by decide, by decide, ⟨fun _ => true, by decide⟩⟩

/-- Two disjoint triangles with charge 1 at vertex 0 and at vertex 3: the total charge is
even, yet the system is unsatisfiable (each component has odd charge). So an even total
charge alone does not give satisfiability; connectivity would be needed for the converse. -/
theorem disconnected_even_unsat :
    chargeSum 6 (chargeOf [1, 0, 0, 1, 0, 0]) % 2 = 0 ∧
      ¬ Sat 6 [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]
        (chargeOf [1, 0, 0, 1, 0, 0]) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x, hx⟩
  have h0 := hx 0 (by decide)
  have h1 := hx 1 (by decide)
  have h2 := hx 2 (by decide)
  have h0' : (val x 0 + val x 2) % 2 = 1 := h0
  have h1' : (val x 0 + val x 1) % 2 = 0 := h1
  have h2' : (val x 1 + val x 2) % 2 = 0 := h2
  have l0 := val_le x 0
  have l1 := val_le x 1
  have l2 := val_le x 2
  omega

/-- A self-loop is counted twice at its vertex: one vertex, one loop, charge 1. -/
theorem self_loop_odd_unsat : ¬ Sat 1 [(0, 0)] (chargeOf [1]) :=
  tseitin_odd_unsat 1 _ _ (by decide) (by decide)

/-- A doubled edge: two vertices joined twice, charge 1 at vertex 0 only. -/
theorem multi_edge_odd_unsat : ¬ Sat 2 [(0, 1), (0, 1)] (chargeOf [1, 0]) :=
  tseitin_odd_unsat 2 _ _ (by decide) (by decide)

end WitnessedDifference.TseitinParity
