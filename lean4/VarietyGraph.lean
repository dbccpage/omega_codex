import WitnessedDifference.LeibnizianGraph

/-!
# The graph model of Barbour and Smolin: indiscernibility and automorphisms

AuthorityEffect: None.

Adapted from TFQM f80d98a507de34edfb3e77527ffd59ffc73ae73b.
Marked neighbourhoods are compared with the DER-332 representation to reuse
its finite decision procedure for the first radius of distinction.

Source: J. Barbour and L. Smolin, "Extremal variety as the foundation of a cosmological quantum
theory", arXiv:hep-th/9203041v1 (1992), Sec. 4 (graph model, variety V' = sum_i 1/R_i, eq. 5), as
recorded in dag/derivations/20_continuum_interface/tfq_2639 and tfq_2640. The definitions follow
checks/independent/var-graph-leibniz-iff-asymmetric.py: the m-th neighbourhood of a point i is the
graph induced on the points within m steps of i, with i marked; K_ij is the least m at which the
marked neighbourhoods of i and j are not isomorphic; R_i = max over j != i of K_ij.

Supplied: the definitions above. Derived (kernel-checked here, core only, no Mathlib):

* Tier A: every pair is indiscernible at radius 0 (so K_ij >= 1 and R_i >= 1), and an
  automorphism sending i to j gives indiscernibility at every radius.
* Tier B: on a connected graph, indiscernibility at every radius gives an automorphism sending i
  to j; hence a connected graph is Leibnizian iff every automorphism is the identity.
* Tier C: a Boolean search over all graphs on n points, proved sound, and decided for n = 2, 3, 4:
  no connected graph on 2, 3 or 4 points is Leibnizian.

* Witnesses: K_01 = 1 on a path; on one asymmetric six-point graph (mask 694), Leibnizian from the
  definitions (a complete Boolean search over marked maps), K_02 = 2, K_13 = 1, R_0 = 2, R_0 != 1.

Not proved here: the variety V' = sum 1/R_i as a rational sum (only R_i >= 1 is proved), the
bound K_ij <= n - 1, the case n = 5, n = 6 counts, and the maximum V' = 6.
-/

namespace VarietyGraph

/-- A graph on `Fin n`: symmetric, irreflexive, Bool-valued adjacency
(Barbour and Smolin 1992, Sec. 4, graph model). -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  irrefl : ∀ i, adj i i = false

variable {n : Nat}

/-- Adjacency as a proposition. -/
def Adj (g : Graph n) (u v : Fin n) : Prop := g.adj u v = true

instance (g : Graph n) (u v : Fin n) : Decidable (Adj g u v) :=
  inferInstanceAs (Decidable (g.adj u v = true))

/-- `Within g m i v`: `v` is reachable from `i` in at most `m` steps
(Barbour and Smolin 1992, Sec. 4; the points of the m-th neighbourhood of `i`). -/
def Within (g : Graph n) : Nat → Fin n → Fin n → Prop
  | 0, i, v => v = i
  | m + 1, i, v => Within g m i v ∨ ∃ u, Within g m i u ∧ Adj g u v

/-- `Indiff g m i j`: the m-th neighbourhoods of `i` and `j`, marked at `i` and `j`, are
isomorphic: maps `f`, `h` with `f i = j`, `f` taking the neighbourhood of `i` to that of `j`,
`h` its inverse on those sets, and adjacency preserved both ways
(Barbour and Smolin 1992, Sec. 4; the check script's `rooted_iso` on the induced graphs). -/
def Indiff (g : Graph n) (m : Nat) (i j : Fin n) : Prop :=
  ∃ f h : Fin n → Fin n,
    f i = j ∧
    (∀ v, Within g m i v → Within g m j (f v)) ∧
    (∀ w, Within g m j w → Within g m i (h w)) ∧
    (∀ v, Within g m i v → h (f v) = v) ∧
    (∀ w, Within g m j w → f (h w) = w) ∧
    (∀ u v, Within g m i u → Within g m i v → (Adj g (f u) (f v) ↔ Adj g u v)) ∧
    (∀ u v, Within g m j u → Within g m j v → (Adj g (h u) (h v) ↔ Adj g u v))

/-- `KLeast g i j k`: `k` is the least radius at which `i` and `j` are told apart
(the relative indifference K_ij, Barbour and Smolin 1992, Sec. 4). -/
def KLeast (g : Graph n) (i j : Fin n) (k : Nat) : Prop :=
  ¬ Indiff g k i j ∧ ∀ m, m < k → Indiff g m i j

/-- `RLeast g i r`: `r = R_i = max_{j ≠ i} K_ij` (Barbour and Smolin 1992, Sec. 4). As in the
source, `R_i` exists only when every `K_ij` with `j ≠ i` is defined: the first clause requires
it, so `RLeast` is never satisfied on a point that is indiscernible from another. -/
def RLeast (g : Graph n) (i : Fin n) (r : Nat) : Prop :=
  (∀ j, j ≠ i → ∃ k, KLeast g i j k) ∧
  (∃ j, j ≠ i ∧ KLeast g i j r) ∧ ∀ j k, j ≠ i → KLeast g i j k → k ≤ r

/-- Leibnizian: every pair of distinct points is told apart at some radius
(every K_ij is finite; tfq_2640). -/
def Leibnizian (g : Graph n) : Prop := ∀ i j, i ≠ j → ∃ m, ¬ Indiff g m i j

/-- Connected: every point is reachable from every other in some number of steps. -/
def Connected (g : Graph n) : Prop := ∀ i v, ∃ m, Within g m i v

/-- An automorphism with its inverse: bijection of the points preserving adjacency both ways. -/
def IsAut (g : Graph n) (σ τ : Fin n → Fin n) : Prop :=
  (∀ v, τ (σ v) = v) ∧ (∀ v, σ (τ v) = v) ∧ ∀ u v, Adj g (σ u) (σ v) ↔ Adj g u v

/-- DER-332's graph representation uses the same adjacency table. -/
def toCodexGraph (g : Graph n) : WitnessedDifference.LeibnizianGraph.Graph n :=
  ⟨g.adj, g.symm, g.irrefl⟩

theorem within_iff_codex (g : Graph n) : ∀ m i v,
    Within g m i v ↔ WitnessedDifference.LeibnizianGraph.Within (toCodexGraph g) m i v := by
  intro m
  induction m with
  | zero => intro i v; rfl
  | succ m ih =>
    intro i v
    simp only [Within, WitnessedDifference.LeibnizianGraph.Within, Adj, toCodexGraph, ih]

/-- Both marked-isomorphism definitions agree. The forward adjacency law
also keeps adjacency under the inverse on the target neighbourhood. -/
theorem indiff_iff_codex (g : Graph n) (m : Nat) (i j : Fin n) :
    Indiff g m i j ↔ WitnessedDifference.LeibnizianGraph.NbhdIso (toCodexGraph g) m i j := by
  constructor
  · rintro ⟨f, h, mark, maps, back, left, right, adj, _⟩
    refine ⟨f, h, mark, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [← within_iff_codex] using maps
    · simpa only [← within_iff_codex] using back
    · simpa only [← within_iff_codex] using left
    · simpa only [← within_iff_codex] using right
    · intro u v hu hv
      have keeps := adj u v ((within_iff_codex g m i u).2 hu) ((within_iff_codex g m i v).2 hv)
      change (g.adj (f u) (f v) = true ↔ g.adj u v = true) at keeps
      change g.adj (f u) (f v) = g.adj u v
      exact Bool.eq_iff_iff.mpr keeps
  · rintro ⟨f, h, mark, maps, back, left, right, adj⟩
    simp only [← within_iff_codex] at maps back left right adj
    simp only [toCodexGraph] at adj
    refine ⟨f, h, mark, maps, back, left, right, ?_, ?_⟩
    · intro u v hu hv
      unfold Adj
      rw [adj u v hu hv]
    · intro u v hu hv
      have eq := adj (h u) (h v) (back u hu) (back v hv)
      rw [right u hu, right v hv] at eq
      unfold Adj
      rw [← eq]

instance (g : Graph n) (m : Nat) (i j : Fin n) : Decidable (Indiff g m i j) :=
  decidable_of_iff _ (indiff_iff_codex g m i j).symm

/-! ## Tier A -/

theorem within_zero (g : Graph n) (i v : Fin n) : Within g 0 i v ↔ v = i := Iff.rfl

theorem adj_irrefl (g : Graph n) (i : Fin n) : ¬ Adj g i i := by
  unfold Adj; rw [g.irrefl]; intro h; cases h

/-- Every pair is indiscernible at radius 0, so K_ij >= 1. -/
theorem indiff_zero (g : Graph n) (i j : Fin n) : Indiff g 0 i j := by
  refine ⟨fun _ => j, fun _ => i, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _; exact rfl
  · intro w _; exact rfl
  · intro v hv; exact hv.symm
  · intro w hw; exact hw.symm
  · intro u v _ _
    exact ⟨fun h => absurd h (adj_irrefl g j), fun h => by
      rw [(show u = i from ‹Within g 0 i u›), (show v = i from ‹Within g 0 i v›)] at h
      exact absurd h (adj_irrefl g i)⟩
  · intro u v _ _
    exact ⟨fun h => absurd h (adj_irrefl g i), fun h => by
      rw [(show u = j from ‹Within g 0 j u›), (show v = j from ‹Within g 0 j v›)] at h
      exact absurd h (adj_irrefl g j)⟩

/-- K_ij >= 1. -/
theorem k_ge_one {g : Graph n} {i j : Fin n} {k : Nat} (h : KLeast g i j k) : 1 ≤ k := by
  cases k with
  | zero => exact absurd (indiff_zero g i j) h.1
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

/-- R_i >= 1, which is what V' = sum 1/R_i <= N needs (V' itself as a rational sum is not
formed here: NARROWED). -/
theorem r_ge_one {g : Graph n} {i : Fin n} {r : Nat} (h : RLeast g i r) : 1 ≤ r := by
  obtain ⟨j, _, hj⟩ := h.2.1
  exact k_ge_one hj

theorem isAut_symm {g : Graph n} {σ τ : Fin n → Fin n} (h : IsAut g σ τ) : IsAut g τ σ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, fun u v => ?_⟩
  have := h3 (τ u) (τ v)
  rw [h2, h2] at this
  exact this.symm

theorem within_map {g : Graph n} {σ τ : Fin n → Fin n} (h : IsAut g σ τ) (m : Nat) :
    ∀ i v, Within g m i v → Within g m (σ i) (σ v) := by
  induction m with
  | zero => intro i v hv; exact congrArg σ hv
  | succ m ih =>
    intro i v hv
    rcases hv with hv | ⟨u, hu, hadj⟩
    · exact Or.inl (ih i v hv)
    · exact Or.inr ⟨σ u, ih i u hu, (h.2.2 u v).2 hadj⟩

/-- An automorphism sending `i` to `j` gives `Indiff m i j` for every `m`. -/
theorem automorphism_indiff {g : Graph n} {σ τ : Fin n → Fin n} (h : IsAut g σ τ)
    {i j : Fin n} (hij : σ i = j) (m : Nat) : Indiff g m i j := by
  have hτ := isAut_symm h
  have hj : τ j = i := by rw [← hij, h.1]
  refine ⟨σ, τ, hij, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; rw [← hij]; exact within_map h m i v hv
  · intro w hw; rw [← hj]; exact within_map hτ m j w hw
  · intro v _; exact h.1 v
  · intro w _; exact h.2.1 w
  · intro u v _ _; exact h.2.2 u v
  · intro u v _ _; exact hτ.2.2 u v

/-! ## Tier B -/

theorem within_mono (g : Graph n) {m m' : Nat} (h : m ≤ m') {i v : Fin n} :
    Within g m i v → Within g m' i v := by
  induction h with
  | refl => exact id
  | step _ ih => intro hv; exact Or.inl (ih hv)

theorem fin_sup (P : Nat → Fin n → Prop) (mono : ∀ m m' v, m ≤ m' → P m v → P m' v)
    (h : ∀ v, ∃ m, P m v) : ∃ M, ∀ v, P M v := by
  have key : ∀ k, ∃ M, ∀ v : Fin n, v.val < k → P M v := by
    intro k
    induction k with
    | zero => exact ⟨0, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨M, hM⟩ := ih
      by_cases hk : k < n
      · obtain ⟨m, hm⟩ := h ⟨k, hk⟩
        refine ⟨max M m, fun v hv => ?_⟩
        by_cases hvk : v.val < k
        · exact mono _ _ _ (Nat.le_max_left _ _) (hM v hvk)
        · have hv' : v = ⟨k, hk⟩ := Fin.ext (by have := v.isLt; simp at hv ⊢; omega)
          subst hv'
          exact mono _ _ _ (Nat.le_max_right _ _) hm
      · exact ⟨M, fun v hv => hM v (by have := v.isLt; omega)⟩
  obtain ⟨M, hM⟩ := key n
  exact ⟨M, fun v => hM v v.isLt⟩

theorem exists_all_within {g : Graph n} (hc : Connected g) (i : Fin n) :
    ∃ M, ∀ v, Within g M i v :=
  fin_sup (fun m v => Within g m i v) (fun _ _ _ hle hv => within_mono g hle hv) (hc i)

/-- An isomorphism at a radius covering the graph from both roots is a graph automorphism. -/
theorem aut_of_indiff_at_cover {g : Graph n} {m : Nat} {i j : Fin n}
    (hi : ∀ v, Within g m i v) (hj : ∀ v, Within g m j v)
    (h : Indiff g m i j) : ∃ σ τ, IsAut g σ τ ∧ σ i = j := by
  obtain ⟨f, k, hfi, _, _, hkf, hfk, hadj, _⟩ := h
  exact ⟨f, k, ⟨fun v => hkf v (hi v), fun v => hfk v (hj v), fun u v => hadj u v (hi u) (hi v)⟩,
    hfi⟩

/-- On a connected graph, indiscernibility at every radius gives an automorphism sending
`i` to `j`. -/
theorem aut_of_indiff_all {g : Graph n} (hc : Connected g) (i j : Fin n)
    (h : ∀ m, Indiff g m i j) : ∃ σ τ, IsAut g σ τ ∧ σ i = j := by
  obtain ⟨M1, h1⟩ := exists_all_within hc i
  obtain ⟨M2, h2⟩ := exists_all_within hc j
  exact aut_of_indiff_at_cover
    (fun v => within_mono g (Nat.le_max_left _ _) (h1 v))
    (fun v => within_mono g (Nat.le_max_right _ _) (h2 v)) (h (max M1 M2))

/-- A connected graph is Leibnizian iff its automorphism group is trivial
(tfq_2640, for every n). -/
theorem leibnizian_iff_trivial_automorphisms (g : Graph n) (hc : Connected g) :
    Leibnizian g ↔ ∀ σ τ, IsAut g σ τ → ∀ v, σ v = v := by
  constructor
  · intro hl σ τ hσ v
    by_cases hv : σ v = v
    · exact hv
    · exfalso
      obtain ⟨m, hm⟩ := hl v (σ v) (fun h => hv h.symm)
      exact hm (automorphism_indiff hσ rfl m)
  · intro ht i j hij
    obtain ⟨M1, h1⟩ := exists_all_within hc i
    obtain ⟨M2, h2⟩ := exists_all_within hc j
    refine ⟨max M1 M2, fun h => ?_⟩
    obtain ⟨σ, τ, hσ, hi⟩ := aut_of_indiff_at_cover
      (fun v => within_mono g (Nat.le_max_left _ _) (h1 v))
      (fun v => within_mono g (Nat.le_max_right _ _) (h2 v)) h
    exact hij ((ht σ τ hσ i).symm.trans hi)

/-! ## Radius-one neighbourhoods: K_ij = 1 occurs -/

theorem within_one (g : Graph n) (i v : Fin n) : Within g 1 i v ↔ v = i ∨ Adj g i v := by
  constructor
  · rintro (h | ⟨u, hu, ha⟩)
    · exact Or.inl h
    · exact Or.inr (by rw [show u = i from hu] at ha; exact ha)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨i, rfl, h⟩

/-- The path 0 - 1 - 2. -/
def path3 : Graph 3 where
  adj i j := (i.val + 1 == j.val) || (j.val + 1 == i.val)
  symm := by decide
  irrefl := by decide

/-- On the path 0 - 1 - 2 the points 0 and 1 are told apart at radius 1 (K_01 = 1). -/
theorem path3_not_indiff_one : ¬ Indiff path3 1 0 1 := by
  rintro ⟨f, h, hf0, hmapf, hmaph, hhf, hfh, _, _⟩
  have w1 : ∀ a : Fin 3, Within path3 1 0 a → a = 0 ∨ a = 1 := by
    intro a ha
    rw [within_one] at ha
    revert ha a
    decide
  have w2 : ∀ a : Fin 3, Within path3 1 1 a := by
    intro a
    rw [within_one]
    revert a
    decide
  have h2 := hfh 2 (w2 2)
  have h0 := hfh 0 (w2 0)
  have a2 := w1 _ (hmaph 2 (w2 2))
  have a0 := w1 _ (hmaph 0 (w2 0))
  have hh0 : h (f 0) = 0 := hhf 0 (Or.inl rfl)
  rw [hf0] at hh0
  have hh1 : h (f 1) = 1 := hhf 1 ((within_one path3 0 1).2 (Or.inr (by decide)))
  rcases a2 with a2 | a2
  · rw [a2, hf0] at h2; exact absurd h2 (by decide)
  · rw [a2] at h2
    rcases a0 with a0 | a0
    · rw [a0, hf0] at h0; exact absurd h0 (by decide)
    · rw [a0, h2] at h0; exact absurd h0 (by decide)

/-! ## Tier C: Boolean search over all graphs on n points -/

/-- Prepend a value to a table. -/
def consF {β : Type} {k : Nat} (b : β) (f : Fin k → β) : Fin (k + 1) → β
  | ⟨0, _⟩ => b
  | ⟨i + 1, h⟩ => f ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- All functions `Fin k → β` with values in the list `bs`. -/
def allFns (β : Type) : (k : Nat) → List β → List (Fin k → β)
  | 0, _ => [fun x => x.elim0]
  | k + 1, bs => bs.flatMap fun b => (allFns β k bs).map fun f => consF b f

theorem mem_allFns {β : Type} (bs : List β) :
    ∀ (k : Nat) (f : Fin k → β), (∀ i, f i ∈ bs) → f ∈ allFns β k bs := by
  intro k
  induction k with
  | zero =>
    intro f _
    have : f = fun x => x.elim0 := funext fun x => x.elim0
    simp [allFns, this]
  | succ k ih =>
    intro f hf
    simp only [allFns, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, hf 0, fun i => f i.succ, ih _ (fun i => hf i.succ), ?_⟩
    funext ⟨i, hi⟩
    cases i <;> rfl

/-- Symmetric and irreflexive adjacency tables. -/
def symmB (a : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => a i j == a j i

def irreflB (a : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun i => !(a i i)

/-- Cut test: every nonempty proper set of points has an edge leaving it. -/
def cutOK (a : Fin n → Fin n → Bool) : Bool :=
  (allFns Bool n [true, false]).all fun S =>
    !((List.finRange n).any S && (List.finRange n).any fun v => !(S v)) ||
      (List.finRange n).any fun u => (List.finRange n).any fun v => S u && !(S v) && a u v

/-- A permutation table and a candidate inverse preserve adjacency, are mutually inverse and
move some point. -/
def autCheck (a : Fin n → Fin n → Bool) (σ τ : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun v => τ (σ v) == v) &&
  (List.finRange n).all (fun v => σ (τ v) == v) &&
  (List.finRange n).all (fun u => (List.finRange n).all fun v => a (σ u) (σ v) == a u v) &&
  (List.finRange n).any (fun v => σ v != v)

/-- Inverse of a table, found by search. -/
def invOf (σ : Fin n → Fin n) (w : Fin n) : Fin n :=
  ((List.finRange n).find? fun v => σ v == w).getD w

def hasNontrivAut (a : Fin n → Fin n → Bool) : Bool :=
  (allFns (Fin n) n (List.finRange n)).any fun σ => autCheck a σ (invOf σ)

/-- Add a first vertex with its incident edges. The diagonal entry is false and
each incident edge is used in both directions. -/
def addFirstVertex (incident : Fin n → Bool) (rest : Fin n → Fin n → Bool) :
    Fin (n + 1) → Fin (n + 1) → Bool :=
  Fin.cases (Fin.cases false incident) fun i => Fin.cases (incident i) (rest i)

/-- Enumerate Boolean adjacency tables by choosing only the unordered edges. -/
def simpleAdjacencies : (n : Nat) → List (Fin n → Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 => (allFns Bool n [true, false]).flatMap fun incident =>
      (simpleAdjacencies n).map (addFirstVertex incident)

theorem mem_simpleAdjacencies : ∀ n (g : Graph n), g.adj ∈ simpleAdjacencies n := by
  intro n
  induction n with
  | zero =>
    intro g
    have h : g.adj = fun i => i.elim0 := funext fun i => i.elim0
    simp [simpleAdjacencies, h]
  | succ n ih =>
    intro g
    let incident : Fin n → Bool := fun j => g.adj 0 j.succ
    let rest : Graph n :=
      ⟨fun i j => g.adj i.succ j.succ, fun i j => g.symm i.succ j.succ, fun i => g.irrefl i.succ⟩
    simp only [simpleAdjacencies, List.mem_flatMap, List.mem_map]
    refine ⟨incident, mem_allFns _ n incident ?_, rest.adj, ih rest, ?_⟩
    · intro j
      change g.adj 0 j.succ ∈ [true, false]
      cases g.adj 0 j.succ <;> simp
    · funext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [addFirstVertex, incident, rest, g.irrefl, g.symm]

/-- Check that every enumerated simple graph passing the cut test has a
nontrivial automorphism. -/
def checkAll (n : Nat) : Bool :=
  (simpleAdjacencies n).all fun a =>
    !(symmB a && irreflB a && cutOK a) || hasNontrivAut a

theorem connected_cutOK {g : Graph n} (hc : Connected g) : cutOK g.adj = true := by
  have key : ∀ (S : Fin n → Bool) m i v, Within g m i v → S i = true → S v = false →
      ∃ u w, S u = true ∧ S w = false ∧ Adj g u w := by
    intro S m
    induction m with
    | zero =>
      intro i v hv hi hv'
      rw [show v = i from hv] at hv'
      rw [hi] at hv'; cases hv'
    | succ m ih =>
      intro i v hv hi hv'
      rcases hv with hv | ⟨u, hu, hadj⟩
      · exact ih i v hv hi hv'
      · cases hSu : S u
        · exact ih i u hu hi hSu
        · exact ⟨u, v, hSu, hv', hadj⟩
  unfold cutOK
  rw [List.all_eq_true]
  intro S _
  have hA : ((List.finRange n).any S = true) ↔ ∃ x, S x = true := by
    simp [List.any_eq_true]
  have hB : (((List.finRange n).any fun v => !(S v)) = true) ↔ ∃ y, S y = false := by
    simp [List.any_eq_true]
  by_cases hex : (∃ x, S x = true) ∧ (∃ y, S y = false)
  · obtain ⟨⟨i, hi⟩, ⟨v, hv⟩⟩ := hex
    obtain ⟨m, hm⟩ := hc i v
    obtain ⟨u, w, hu, hw, ha⟩ := key S m i v hm hi hv
    have hC : ((List.finRange n).any fun u => (List.finRange n).any fun v =>
        S u && !(S v) && g.adj u v) = true := by
      rw [List.any_eq_true]
      refine ⟨u, List.mem_finRange u, ?_⟩
      rw [List.any_eq_true]
      exact ⟨w, List.mem_finRange w, by simp [hu, hw, show g.adj u w = true from ha]⟩
    rw [hC]; simp
  · have hAB : ((List.finRange n).any S && (List.finRange n).any fun v => !(S v)) = false := by
      cases h : ((List.finRange n).any S && (List.finRange n).any fun v => !(S v))
      · rfl
      · exfalso; apply hex
        rw [Bool.and_eq_true] at h
        exact ⟨hA.1 h.1, hB.1 h.2⟩
    rw [hAB]; simp

theorem autCheck_sound {a : Fin n → Fin n → Bool} {σ τ : Fin n → Fin n}
    (h : autCheck a σ τ = true) {g : Graph n} (hg : a = g.adj) :
    IsAut g σ τ ∧ ∃ v, σ v ≠ v := by
  subst hg
  simp only [autCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq, bne_iff_ne, ne_eq, true_and] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, v, hv⟩ := h
  exact ⟨⟨h1, h2, fun u v => by
    have := h3 u v
    unfold Adj
    rw [this]⟩, v, hv⟩

/-- Soundness of the search: if `checkAll n` holds, every connected graph on `n` points has a
nontrivial automorphism. -/
theorem checkAll_sound (h : checkAll n = true) (g : Graph n) (hc : Connected g) :
    ∃ σ τ, IsAut g σ τ ∧ ∃ v, σ v ≠ v := by
  unfold checkAll at h
  rw [List.all_eq_true] at h
  have h1 := h g.adj (mem_simpleAdjacencies n g)
  have hs : symmB g.adj = true := by
    simp only [symmB, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    exact fun i j => g.symm i j
  have hi : irreflB g.adj = true := by
    simp only [irreflB, List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true']
    exact fun i => g.irrefl i
  rw [hs, hi, connected_cutOK hc] at h1
  simp only [Bool.and_self, Bool.not_true, Bool.false_or] at h1
  unfold hasNontrivAut at h1
  rw [List.any_eq_true] at h1
  obtain ⟨σ, _, hσ⟩ := h1
  exact ⟨σ, invOf σ, autCheck_sound hσ rfl⟩

theorem no_leibnizian_of_check (h : checkAll n = true) (g : Graph n) (hc : Connected g) :
    ¬ Leibnizian g := by
  intro hl
  obtain ⟨σ, τ, hσ, v, hv⟩ := checkAll_sound h g hc
  obtain ⟨m, hm⟩ := hl v (σ v) (fun e => hv e.symm)
  exact hm (automorphism_indiff hσ rfl m)

theorem check_two : checkAll 2 = true := by decide +kernel
theorem check_three : checkAll 3 = true := by decide +kernel
theorem check_four : checkAll 4 = true := by decide +kernel

/-- No connected graph on 2 points is Leibnizian. -/
theorem no_connected_leibnizian_2 (g : Graph 2) (hc : Connected g) : ¬ Leibnizian g :=
  no_leibnizian_of_check check_two g hc

/-- No connected graph on 3 points is Leibnizian. -/
theorem no_connected_leibnizian_3 (g : Graph 3) (hc : Connected g) : ¬ Leibnizian g :=
  no_leibnizian_of_check check_three g hc

/-- No connected graph on 4 points is Leibnizian. -/
theorem no_connected_leibnizian_4 (g : Graph 4) (hc : Connected g) : ¬ Leibnizian g :=
  no_leibnizian_of_check check_four g hc

/-! ## Witnesses: the definitions are satisfiable and not vacuous

Concrete graphs on which `KLeast`, `RLeast`, `Connected` and `Leibnizian` hold and fail, proved
from the definitions. The asymmetric six-point graph `gk2` is mask 694 of the check script: edges
02 03 05 12 14 23, every K_ij = 1 except K_02 = K_45 = 2, so R = [2,1,2,1,2,2] and V' = 4 there
(the values of R other than R_0 are the check script's; R_0 = 2 is proved below). -/

/-- Bool reachability in at most `m` steps, the counterpart of `Within`. -/
def reachB (g : Graph n) : Nat → Fin n → Fin n → Bool
  | 0, i, v => v == i
  | m + 1, i, v => reachB g m i v || (List.finRange n).any fun u => reachB g m i u && g.adj u v

theorem within_iff (g : Graph n) : ∀ m i v, Within g m i v ↔ reachB g m i v = true := by
  intro m
  induction m with
  | zero => intro i v; simp [Within, reachB]
  | succ m ih =>
    intro i v
    simp only [Within, reachB, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, ih, Adj]

theorem within_self (g : Graph n) (m : Nat) (i : Fin n) : Within g m i i :=
  within_mono g (Nat.zero_le m) rfl

/-- Adjacency from an edge list. -/
def edgeAdj {k : Nat} (es : List (Nat × Nat)) (i j : Fin k) : Bool :=
  es.any fun e => (e.1 == i.val && e.2 == j.val) || (e.2 == i.val && e.1 == j.val)

/-- The asymmetric six-point graph with edges 02 03 05 12 14 23 (mask 694). -/
def gk2 : Graph 6 where
  adj := edgeAdj [(0, 2), (0, 3), (0, 5), (1, 2), (1, 4), (2, 3)]
  symm := by decide
  irrefl := by decide

theorem connected_of_reach (g : Graph n) (M : Nat)
    (h : (List.finRange n).all (fun i => (List.finRange n).all fun v => reachB g M i v) = true) :
    Connected g := by
  intro i v
  refine ⟨M, (within_iff g M i v).2 ?_⟩
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  exact h i v

theorem path3_connected : Connected path3 := connected_of_reach path3 2 (by decide +kernel)
theorem gk2_connected : Connected gk2 := connected_of_reach gk2 5 (by decide +kernel)

/-- K_01 = 1 on the path 0 - 1 - 2. -/
theorem path3_K01 : KLeast path3 0 1 1 := by
  refine ⟨path3_not_indiff_one, fun m hm => ?_⟩
  match m, hm with
  | 0, _ => exact indiff_zero path3 0 1

/-- Complete Boolean search over marked maps: a decision procedure for `Indiff`. -/
def allFnsDep {β : Type} : (k : Nat) → (Fin k → List β) → List (Fin k → β)
  | 0, _ => [fun x => x.elim0]
  | k + 1, bs => (bs 0).flatMap fun b => (allFnsDep k (fun i => bs i.succ)).map fun f => consF b f

theorem mem_allFnsDep {β : Type} :
    ∀ (k : Nat) (bs : Fin k → List β) (f : Fin k → β), (∀ i, f i ∈ bs i) → f ∈ allFnsDep k bs := by
  intro k
  induction k with
  | zero =>
    intro bs f _
    have : f = fun x => x.elim0 := funext fun x => x.elim0
    simp [allFnsDep, this]
  | succ k ih =>
    intro bs f hf
    simp only [allFnsDep, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, hf 0, fun i => f i.succ, ih _ _ (fun i => hf i.succ), ?_⟩
    funext ⟨i, hi⟩
    cases i <;> rfl

/-- Fix the root image and keep the correct adjacency to it. Other points in
the neighbourhood of `i` go to points of the neighbourhood of `j`. -/
def cand (g : Graph n) (m : Nat) (i j : Fin n) (v : Fin n) : List (Fin n) :=
  if v = i then [j]
  else if reachB g m i v then
    (List.finRange n).filter fun w => reachB g m j w && (g.adj j w == g.adj i v)
  else [v]

/-- Boolean test for `Indiff g m i j`: some marked map is a bijection of the two neighbourhoods
preserving adjacency both ways. -/
def indiffB (g : Graph n) (m : Nat) (i j : Fin n) : Bool :=
  (allFnsDep n (cand g m i j)).any fun f =>
    (f i == j) &&
    (List.finRange n).all (fun w => !reachB g m j w ||
      (List.finRange n).any fun v => reachB g m i v && f v == w) &&
    (List.finRange n).all (fun u => (List.finRange n).all fun v =>
      !(reachB g m i u && reachB g m i v) || (g.adj (f u) (f v) == g.adj u v)) &&
    (List.finRange n).all (fun u => (List.finRange n).all fun v =>
      !(reachB g m i u && reachB g m i v && f u == f v) || u == v)

/-- Completeness: `Indiff` implies the Boolean test succeeds. So a failed test refutes `Indiff`. -/
theorem indiffB_complete {g : Graph n} {m : Nat} {i j : Fin n} (hI : Indiff g m i j) :
    indiffB g m i j = true := by
  obtain ⟨f, h, hfi, hmap, hmaph, hhf, hfh, hadj, _⟩ := hI
  let f' : Fin n → Fin n := fun v => if reachB g m i v then f v else v
  have hf' : ∀ v, reachB g m i v = true → f' v = f v := by
    intro v hv; simp [f', hv]
  have hii : reachB g m i i = true := (within_iff g m i i).1 (within_self g m i)
  unfold indiffB
  rw [List.any_eq_true]
  refine ⟨f', mem_allFnsDep n _ f' ?_, ?_⟩
  · intro v
    unfold cand
    by_cases mark : v = i
    · subst v
      simp [hf' i hii, hfi]
    · rw [if_neg mark]
      by_cases hv : reachB g m i v = true
      · simp only [hv, ↓reduceIte, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, beq_iff_eq]
        rw [hf' v hv]
        have near := (within_iff g m i v).2 hv
        refine ⟨(within_iff g m j (f v)).1 (hmap v near), ?_⟩
        have keeps := hadj i v (within_self g m i) near
        change (g.adj (f i) (f v) = true ↔ g.adj i v = true) at keeps
        rw [hfi] at keeps
        exact Bool.eq_iff_iff.mpr keeps
      · have hv' : reachB g m i v = false := by simpa using hv
        simp [f', hv']
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      List.any_eq_true, true_and, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨by rw [hf' i hii, hfi], ?_⟩, ?_⟩, ?_⟩
    · intro w
      cases hw : reachB g m j w
      · exact Or.inl rfl
      · refine Or.inr ⟨h w, ?_, ?_⟩
        · exact (within_iff g m i (h w)).1 (hmaph w ((within_iff g m j w).2 hw))
        · rw [hf' _ ((within_iff g m i (h w)).1 (hmaph w ((within_iff g m j w).2 hw)))]
          exact hfh w ((within_iff g m j w).2 hw)
    · intro u v
      cases hu : reachB g m i u <;> cases hv : reachB g m i v <;> simp only [Bool.and_false,
        Bool.and_true, true_or, Bool.true_eq_false, false_or,
        Bool.and_self]
      · rw [hf' u hu, hf' v hv]
        have := hadj u v ((within_iff g m i u).2 hu) ((within_iff g m i v).2 hv)
        unfold Adj at this
        cases h1 : g.adj (f u) (f v) <;> cases h2 : g.adj u v <;> simp_all
    · intro u v
      cases hu : reachB g m i u <;> cases hv : reachB g m i v <;> simp only [Bool.and_false,
        Bool.and_true, true_or, Bool.false_and, Bool.true_and]
      · rw [hf' u hu, hf' v hv]
        cases he : (f u == f v)
        · exact Or.inl rfl
        · refine Or.inr ?_
          have e : f u = f v := by simpa using he
          rw [← hhf u ((within_iff g m i u).2 hu), ← hhf v ((within_iff g m i v).2 hv), e]

theorem not_indiff_of_B {g : Graph n} {m : Nat} {i j : Fin n} (h : indiffB g m i j = false) :
    ¬ Indiff g m i j := fun hI => by rw [indiffB_complete hI] at h; cases h

/-- Explicit marked isomorphisms of the radius-one neighbourhoods of `gk2`. -/
def sw02 : Fin 6 → Fin 6 := fun v => [2, 5, 0, 3, 4, 1].getD v.val v
def sw45 : Fin 6 → Fin 6 := fun v => [1, 0, 2, 3, 5, 4].getD v.val v

theorem gk2_indiff1_02 : Indiff gk2 1 0 2 := by
  refine ⟨sw02, sw02, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [within_iff] <;> decide

theorem gk2_indiff1_45 : Indiff gk2 1 4 5 := by
  refine ⟨sw45, sw45, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [within_iff] <;> decide

def isK2 (i j : Fin 6) : Bool :=
  (i.val == 0 && j.val == 2) || (i.val == 2 && j.val == 0) ||
  (i.val == 4 && j.val == 5) || (i.val == 5 && j.val == 4)

theorem gk2_r1 : ((List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    (i == j) || isK2 i j || !indiffB gk2 1 i j) = true := by decide +kernel

theorem gk2_r2 : ((List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    !isK2 i j || !indiffB gk2 2 i j) = true := by decide +kernel

theorem gk2_not_indiff2_02 : ¬ Indiff gk2 2 0 2 := not_indiff_of_B (by decide +kernel)
theorem gk2_not_indiff1_13 : ¬ Indiff gk2 1 1 3 := not_indiff_of_B (by decide +kernel)

/-- K_02 = 2 on `gk2`. -/
theorem gk2_K02 : KLeast gk2 0 2 2 := by
  refine ⟨gk2_not_indiff2_02, fun m hm => ?_⟩
  match m, hm with
  | 0, _ => exact indiff_zero gk2 0 2
  | 1, _ => exact gk2_indiff1_02

/-- K_13 = 1 on `gk2`. -/
theorem gk2_K13 : KLeast gk2 1 3 1 := by
  refine ⟨gk2_not_indiff1_13, fun m hm => ?_⟩
  match m, hm with
  | 0, _ => exact indiff_zero gk2 1 3

/-- `gk2` is Leibnizian, directly from the definitions. -/
theorem gk2_leibnizian : Leibnizian gk2 := by
  intro i j hij
  have h1 := gk2_r1
  have h2 := gk2_r2
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h1 h2
  rcases h1 i j with (e | hk) | hb
  · exact absurd e hij
  · rcases h2 i j with hn | hb2
    · rw [hn] at hk; cases hk
    · exact ⟨2, not_indiff_of_B hb2⟩
  · exact ⟨1, not_indiff_of_B hb⟩

/-- A Leibnizian graph is not vertex-transitive: no automorphism of `gk2` moves a point. -/
theorem gk2_not_vertex_transitive :
    ¬ ∀ i j : Fin 6, ∃ σ τ, IsAut gk2 σ τ ∧ σ i = j := by
  intro h
  obtain ⟨σ, τ, hσ, h01⟩ := h 0 1
  have := (leibnizian_iff_trivial_automorphisms gk2 gk2_connected).1 gk2_leibnizian σ τ hσ 0
  rw [h01] at this
  exact absurd this (by decide)

theorem kleast_exists {g : Graph n} {i j : Fin n} (h : ∃ m, ¬ Indiff g m i j) :
    ∃ k, KLeast g i j k := by
  obtain ⟨m, hm⟩ := h
  rcases WitnessedDifference.LeibnizianGraph.least_failure (fun k => Indiff g k i j) (m + 1)
    with all | ⟨k, _, hk, earlier⟩
  · exact False.elim (hm (all m (Nat.lt_succ_self m)))
  · exact ⟨k, hk, earlier⟩

theorem kleast_le {g : Graph n} {i j : Fin n} {k m : Nat} (hk : KLeast g i j k)
    (hm : ¬ Indiff g m i j) : k ≤ m :=
  Nat.le_of_not_gt fun hlt => hm (hk.2 m hlt)

theorem rleast_of_bound {g : Graph n} {i : Fin n} {r : Nat}
    (hd : ∀ j, j ≠ i → ∃ m, m ≤ r ∧ ¬ Indiff g m i j)
    (hex : ∃ j, j ≠ i ∧ KLeast g i j r) : RLeast g i r :=
  ⟨fun j hj => let ⟨m, _, hm⟩ := hd j hj; kleast_exists ⟨m, hm⟩, hex,
    fun j _ hj hk => let ⟨_, hmr, hm⟩ := hd j hj; Nat.le_trans (kleast_le hk hm) hmr⟩

/-- R_0 = 2 on `gk2`. -/
theorem gk2_R0 : RLeast gk2 0 2 := by
  refine rleast_of_bound (fun j hj => ?_) ⟨2, by decide, gk2_K02⟩
  have h1 := gk2_r1
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h1
  rcases h1 0 j with (e | hk) | hb
  · exact absurd e.symm hj
  · have : j = 2 := by revert hk j; decide
    subst this; exact ⟨2, Nat.le_refl _, gk2_not_indiff2_02⟩
  · exact ⟨1, by decide, not_indiff_of_B hb⟩

/-- R_0 is not 1 on `gk2`, since K_02 = 2. -/
theorem gk2_not_R0_one : ¬ RLeast gk2 0 1 := fun h => by
  have := h.2.2 2 2 (by decide) gk2_K02
  exact absurd this (by decide)

end VarietyGraph
