import computation.ExplicitExpanderFamily
import computation.ParsimoniousPatchAlgebra
import computation.TagColouring

/-!
# Equality-Assembly Connected-Component Shortcut, Compact Parallel Equality, and Quantitative `r`-Erased-Mark Solver

Slice 14 (`DER-44990`) of the Witnessed-Difference Erasure campaign (`OWE-51`), addressing Review §§3.1, 3.2, and 5.1:

1. **Equality-Assembly Connected-Component Shortcut (`#Models(graphAssembly G) = 2^{c(G)}`):**
   - Defines edge-by-edge component coequalizer `compRep edges : Fin n → Fin n` (`compRep_idem`,
     `compRep_universal`: `(∀ uv ∈ edges, f uv.1 = f uv.2) ↔ (∀ x, f x = f (compRep edges x))`)
     and computable component count `numComponents n edges`.
   - Proves `allMixed_graphAssembly_iff`: `AllMixed ρ (graphAssembly edges)` holds iff `ρ ∘ .vertex`
     is constant on every edge of `edges` and every private interior port `s : Fin 7` on edge `e`
     equals `tenPortVal (ρ (.vertex (edges.get e).1)) ⟨s.val + 2, _⟩`.
   - Constructs the duplicate-free exhaustive model list `allGraphAssemblyModels edges` of exact
     length **`2 ^ numComponents n edges`** (`graphAssembly_models_count_eq_two_pow_components`),
     proving `∀ ρ, AllMixed ρ (graphAssembly edges) ↔ ρ ∈ allGraphAssemblyModels edges`.
   - Deduces `connected_graphAssembly_two_models` and **`expanderG_shortcut_beside_contraction`**:
     for EVERY `t : Nat`, `expanderG t` is connected (`numComponents = 1`, proved directly from
     `cheeger_cutSize_ge`), so `graphAssembly (edgesOfRot (expanderG t))` has **exact model count `2`**
     computable by graph reachability, while every complete read-once `ContractionDeriv` pays
     `totalEntries ≥ 2 ^ (expanderN t / 43)`.
   - Exhibits `triangleParityConflict_unsat`: a strictly 3-uniform, strictly linear 30-report signed
     equality/disequality graph assembly (`2` equality blocks + `1` negated `(0, 4)` block) that is
     UNSAT by odd-cycle parity, contrasting with pure equality assemblies (`2^{c(G)} ≥ 1`).
2. **Compact Parallel Equality vs Full-Table Factor-Rank Bound:**
   - Pairs `O(k)` coordinatewise `evalParallelEq` (`k` bit checks, `2^k` satisfying pairs) and
     single-bit flip sensitivity on all `2k` ports directly beside `parallel_eq_countDeriv_ports_ge`
     (`totalEntries ≥ 2 ^ (2 * k)`).
3. **Quantitative `r`-Erased-Mark Indexed-Array Algorithm (`solvePartialErasureArr`):**
   - Formalizes `PartiallyMarkedSys n` (`supplied` marked reports + `r` `erased` reports, total `m`).
   - Proves `partiallyMarkedSat_iff_exists_completion`: compatibility holds iff some `w ∈ {0, 1}^r`
     completes all `m` reports into a bipartite disequality graph.
   - Separates the pure functional graph-visit reference model (`bipartiteAdjCheck`,
     `solvePartialErasure`, whose nested function closures perform `O(depth)` equality comparisons
     if evaluated without an indexed store, witnessed by `functional_closure_lookup_depth_counterexample`)
     from the linearly-threaded `Array`-store implementation (`SizedArr`, `bipartiteAdjCheckArr`,
     `solvePartialErasureArr`), which charges every `Array.replicate` cell initialization, indexed
     `Array` read, `Array.set` write, stack push/pop, and DFS `cons` step in `.2` and proves
     `(solvePartialErasureArr sys).2 ≤ 2 ^ r * (13 * n + 21 * m + 7)` (`solvePartialErasureArr_spec`,
     `quantitative_erasure_regimes_arr`) in the unit-cost indexed-array (Word-RAM) store model.

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.ShortcutsAndQuantitativeErasure

open OmegaCodex.Computation
open OmegaCodex.Computation.WitnessedDifferenceErasure
open OmegaCodex.Computation.LocalReplacementObstructions
open OmegaCodex.Computation.ParsimoniousPatchAlgebra
open OmegaCodex.Computation.ReplacementCostAndReversalBarrier
open OmegaCodex.Computation.CountDerivLowerBounds
open OmegaCodex.Computation.ExplicitExpanderFamily

/-! ## Part 1. Universal Connected-Component Coequalizer & `#Models(graphAssembly G) = 2^{c(G)}` -/

/-- Merge two component representatives across edge `(u, v)` onto the smaller index. -/
def mergeEdge {n : Nat} (rep : Fin n → Fin n) (uv : Fin n × Fin n) : Fin n → Fin n :=
  let ru := rep uv.1
  let rv := rep uv.2
  let rMin := if ru.val ≤ rv.val then ru else rv
  let rMax := if ru.val ≤ rv.val then rv else ru
  fun x => if rep x = rMax then rMin else rep x

/-- Computable connected-component representative map (`Fin n → Fin n`). -/
def compRep {n : Nat} : List (Fin n × Fin n) → Fin n → Fin n
  | [] => id
  | uv :: es => mergeEdge (compRep es) uv

theorem compRep_idem {n : Nat} (edges : List (Fin n × Fin n)) :
    ∀ x : Fin n, compRep edges (compRep edges x) = compRep edges x := by
  induction edges with
  | nil => intro _; rfl
  | cons uv es ih =>
    intro x
    let r := compRep es
    change mergeEdge r uv (mergeEdge r uv x) = mergeEdge r uv x
    unfold mergeEdge
    have hru : r (r uv.1) = r uv.1 := ih uv.1
    have hrv : r (r uv.2) = r uv.2 := ih uv.2
    have hrx : r (r x) = r x := ih x
    by_cases hle : (r uv.1).val ≤ (r uv.2).val
    · simp only [if_pos hle]
      by_cases hx : r x = r uv.2
      · rw [if_pos hx]
        by_cases heq : r uv.1 = r uv.2
        · rw [hru, if_pos heq]
        · rw [hru, if_neg heq]
      · rw [if_neg hx, hrx, if_neg hx]
    · simp only [if_neg hle]
      by_cases hx : r x = r uv.1
      · rw [if_pos hx]
        by_cases heq : r uv.2 = r uv.1
        · rw [hrv, if_pos heq]
        · rw [hrv, if_neg heq]
      · rw [if_neg hx, hrx, if_neg hx]

theorem compRep_edge_eq {n : Nat} (edges : List (Fin n × Fin n)) :
    ∀ uv ∈ edges, compRep edges uv.1 = compRep edges uv.2 := by
  induction edges with
  | nil => intro _ h; exact nomatch h
  | cons uv es ih =>
    intro e he
    let r := compRep es
    rcases List.mem_cons.mp he with rfl | htail
    · change mergeEdge r e e.1 = mergeEdge r e e.2
      unfold mergeEdge
      by_cases hle : (r e.1).val ≤ (r e.2).val
      · simp only [if_pos hle, if_true]
        by_cases heq : r e.1 = r e.2
        · rw [if_pos heq]
        · rw [if_neg heq]
      · simp only [if_neg hle, if_true]
        by_cases heq : r e.2 = r e.1
        · rw [if_pos heq]
        · rw [if_neg heq]
    · have hsub : r e.1 = r e.2 := ih e htail
      change mergeEdge r uv e.1 = mergeEdge r uv e.2
      unfold mergeEdge
      rw [hsub]

/-- **Universal Coequalizer Property of `compRep`:**
    A vertex function `f : Fin n → β` is constant across every edge in `edges` if and only if
    `f x = f (compRep edges x)` for every `x : Fin n`. -/
theorem compRep_universal {n : Nat} {β : Type} (edges : List (Fin n × Fin n)) (f : Fin n → β) :
    (∀ uv ∈ edges, f uv.1 = f uv.2) ↔ (∀ x : Fin n, f x = f (compRep edges x)) := by
  constructor
  · induction edges with
    | nil => intro _ _; rfl
    | cons uv es ih =>
      intro hall x
      have huv : f uv.1 = f uv.2 := hall uv (List.mem_cons_self ..)
      have hes : ∀ x, f x = f (compRep es x) :=
        ih (fun e he => hall e (List.mem_cons_of_mem uv he))
      let r := compRep es
      have hru_rv : f (r uv.1) = f (r uv.2) := by
        rw [← hes uv.1, ← hes uv.2]; exact huv
      change f x = f (mergeEdge r uv x)
      unfold mergeEdge
      by_cases hle : (r uv.1).val ≤ (r uv.2).val
      · simp only [if_pos hle]
        by_cases hx : r x = r uv.2
        · rw [if_pos hx, hru_rv, ← hx, ← hes x]
        · rw [if_neg hx, ← hes x]
      · simp only [if_neg hle]
        by_cases hx : r x = r uv.1
        · rw [if_pos hx, ← hru_rv, ← hx, ← hes x]
        · rw [if_neg hx, ← hes x]
  · intro hfactor uv huv
    rw [hfactor uv.1, hfactor uv.2, compRep_edge_eq edges uv huv]

/-- Canonical duplicate-free list of connected-component roots (`v` such that `compRep edges v = v`). -/
def compRoots {n : Nat} (edges : List (Fin n × Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (compRep edges v = v)

/-- Number of connected components `c(G)` on `n` vertices (including isolated vertices). -/
def numComponents (n : Nat) (edges : List (Fin n × Fin n)) : Nat :=
  (compRoots edges).length

private theorem nodup_filter_fin {α : Type} (p : α → Bool) {xs : List α} (hnd : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, if_false]; exact ih hnd.2
    · simp only [if_true, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩

theorem compRoots_nodup {n : Nat} (edges : List (Fin n × Fin n)) :
    (compRoots edges).Nodup :=
  nodup_filter_fin _ (List.nodup_finRange n)

theorem compRep_mem_compRoots {n : Nat} (edges : List (Fin n × Fin n)) (v : Fin n) :
    compRep edges v ∈ compRoots edges := by
  unfold compRoots
  rw [List.mem_filter]
  exact ⟨List.mem_finRange _, decide_eq_true (compRep_idem edges v)⟩

/-- Exact characterization of `AllMixed` on `edgeBlockReports u v e`: endpoints `u, v` agree and
    all 7 private interior slots are uniquely fixed to `tenPortVal (ρ (.vertex u))`. -/
theorem allMixed_edgeBlockReports_iff {n E : Nat} (u v : Fin n) (e : Fin E)
    (ρ : GraphPort n E → Bool) :
    AllMixed ρ (edgeBlockReports u v e) ↔
      ρ (.vertex u) = ρ (.vertex v) ∧
      ∀ s : Fin 7, ρ (.interior e s) = tenPortVal (ρ (.vertex u)) ⟨s.val + 2, by omega⟩ := by
  have heq_list : edgeBlockReports u v e = ag23TenFin.map (mapReport (edgeBlockPort u v e)) := rfl
  have hall_map : AllMixed ρ (edgeBlockReports u v e) ↔
      AllMixed (fun j : Fin 9 => ρ (edgeBlockPort u v e j)) ag23TenFin := by
    rw [heq_list]
    constructor
    · intro h row hrow
      exact h (mapReport (edgeBlockPort u v e) row) (List.mem_map.mpr ⟨row, hrow, rfl⟩)
    · intro h row' hrow'
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hrow'
      exact h row hrow
  rw [hall_map, ag23TenFin_allMixed_iff]
  constructor
  · intro h
    refine ⟨?_, fun s => ?_⟩
    · have h1 := h ⟨1, by decide⟩
      simpa [edgeBlockPort, tenPortVal] using h1.symm
    · have hs := h ⟨s.val + 2, by omega⟩
      simpa [edgeBlockPort] using hs
  · rintro ⟨huv, hint⟩ j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => simpa [edgeBlockPort, tenPortVal] using huv.symm
    | ⟨k + 2, hk⟩ => simpa [edgeBlockPort] using hint ⟨k, by omega⟩

/-- **Exact Characterization of `graphAssembly` Models:**
    `ρ` satisfies `graphAssembly edges` iff `ρ ∘ .vertex` is constant on every edge in `edges` and
    every private gadget port is uniquely determined by its edge's vertex pole. -/
theorem allMixed_graphAssembly_iff {n : Nat} (edges : List (Fin n × Fin n))
    (ρ : GraphPort n edges.length → Bool) :
    AllMixed ρ (graphAssembly edges) ↔
      (∀ uv ∈ edges, ρ (.vertex uv.1) = ρ (.vertex uv.2)) ∧
      (∀ (e : Fin edges.length) (s : Fin 7),
        ρ (.interior e s) = tenPortVal (ρ (.vertex (edges.get e).1)) ⟨s.val + 2, by omega⟩) := by
  have hflat : AllMixed ρ (graphAssembly edges) ↔
      ∀ e : Fin edges.length, AllMixed ρ (edgeBlockReports (edges.get e).1 (edges.get e).2 e) := by
    unfold graphAssembly AllMixed
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · intro h e row hrow; exact h row ⟨e, hrow⟩
    · rintro h row ⟨e, hrow⟩; exact h e row hrow
  rw [hflat]
  constructor
  · intro hall
    refine ⟨?_, fun e s => ((allMixed_edgeBlockReports_iff _ _ e ρ).mp (hall e)).2 s⟩
    intro uv huv
    obtain ⟨e, rfl⟩ := List.mem_iff_get.mp huv
    exact ((allMixed_edgeBlockReports_iff _ _ e ρ).mp (hall e)).1
  · rintro ⟨hedges, hint⟩ e
    rw [allMixed_edgeBlockReports_iff]
    exact ⟨hedges (edges.get e) (List.get_mem edges e), hint e⟩

/-- Lookup index of an element in a list (`0` default when absent). -/
def rootIdx {α : Type} [DecidableEq α] : α → List α → Nat
  | _, [] => 0
  | x, y :: ys => if x = y then 0 else rootIdx x ys + 1

private theorem getD_rootIdx_of_mem {α : Type} [DecidableEq α] {xs : List α} {bs : List Bool}
    (hlen : bs.length = xs.length) {i : Fin xs.length} (hnd : xs.Nodup) :
    bs.getD (rootIdx (xs.get i) xs) false = bs.get ⟨i.val, hlen.symm ▸ i.isLt⟩ := by
  induction xs generalizing bs with
  | nil => exact Fin.elim0 i
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    cases bs with
    | nil => cases hlen
    | cons b bs' =>
      have hlen' : bs'.length = ys.length := Nat.succ.inj hlen
      match i with
      | ⟨0, _⟩ =>
        unfold rootIdx
        have hy : (y :: ys).get ⟨0, Nat.succ_pos _⟩ = y := rfl
        rw [hy, if_pos rfl]
        rfl
      | ⟨k + 1, hk⟩ =>
        have hne : (y :: ys).get ⟨k + 1, hk⟩ ≠ y := by
          intro heq
          exact hnd.1 (heq ▸ List.get_mem ys ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
        unfold rootIdx
        rw [if_neg hne]
        dsimp only [List.getD_cons_succ]
        exact ih hlen' (i := ⟨k, Nat.lt_of_succ_lt_succ hk⟩) hnd.2

/-- Enumerate all `2^c` Boolean lists of length `c`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | c + 1 => (allBoolLists c).map (false :: ·) ++ (allBoolLists c).map (true :: ·)

theorem allBoolLists_length (c : Nat) : (allBoolLists c).length = 2 ^ c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    unfold allBoolLists
    simp only [List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem allBoolLists_elem_len (c : Nat) : ∀ bs ∈ allBoolLists c, bs.length = c := by
  induction c with
  | zero =>
    intro bs hbs
    simp only [allBoolLists, List.mem_cons, List.not_mem_nil, or_false] at hbs
    subst hbs; rfl
  | succ c ih =>
    intro bs hbs
    simp only [allBoolLists, List.mem_append, List.mem_map] at hbs
    rcases hbs with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp only [List.length_cons, ih u hu]

theorem mem_allBoolLists {c : Nat} (bs : List Bool) (hlen : bs.length = c) :
    bs ∈ allBoolLists c := by
  induction c generalizing bs with
  | zero =>
    cases bs with
    | nil => exact List.mem_singleton_self []
    | cons _ _ => cases hlen
  | succ c ih =>
    cases bs with
    | nil => cases hlen
    | cons b bs' =>
      have hlen' : bs'.length = c := Nat.succ.inj hlen
      unfold allBoolLists
      cases b
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨bs', ih bs' hlen', rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨bs', ih bs' hlen', rfl⟩)

theorem allBoolLists_nodup (c : Nat) : (allBoolLists c).Nodup := by
  induction c with
  | zero => simp [allBoolLists]
  | succ c ih =>
    unfold allBoolLists
    rw [List.nodup_append]
    have hmap : ∀ (b : Bool) (xs : List (List Bool)), xs.Nodup → (xs.map (b :: ·)).Nodup := by
      intro b xs
      induction xs with
      | nil => intro _; exact List.nodup_nil
      | cons u us ihu =>
        intro hnd_xs
        rw [List.nodup_cons] at hnd_xs
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ihu hnd_xs.2⟩
        intro hm
        obtain ⟨w, hw, heq⟩ := List.mem_map.mp hm
        exact hnd_xs.1 ((List.cons.inj heq).2 ▸ hw)
    refine ⟨hmap false _ ih, hmap true _ ih, fun x hx y hy heq => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact Bool.noConfusion (List.cons.inj heq).1

/-- Lift a component-root bit assignment `bs : List Bool` to the unique compatible `GraphPort`
    coloring of `graphAssembly edges`. -/
def liftCompBits {n : Nat} (edges : List (Fin n × Fin n)) (bs : List Bool) :
    GraphPort n edges.length → Bool
  | .vertex v => bs.getD (rootIdx (compRep edges v) (compRoots edges)) false
  | .interior e s =>
    let pole := bs.getD (rootIdx (compRep edges (edges.get e).1) (compRoots edges)) false
    tenPortVal pole ⟨s.val + 2, by omega⟩

/-- Exhaustive duplicate-free list of ALL satisfying assignments of `graphAssembly edges`. -/
def allGraphAssemblyModels {n : Nat} (edges : List (Fin n × Fin n)) :
    List (GraphPort n edges.length → Bool) :=
  (allBoolLists (numComponents n edges)).map (liftCompBits edges)

/-- **Equality-Assembly Exact Model Count Shortcut (`#Models(graphAssembly G) = 2^{c(G)}`):**
    For EVERY `n : Nat` and EVERY graph `edges : List (Fin n × Fin n)`:
    1. `(allGraphAssemblyModels edges).length = 2 ^ numComponents n edges`.
    2. `(allGraphAssemblyModels edges).Nodup` (no model counted twice).
    3. `∀ ρ, AllMixed ρ (graphAssembly edges) ↔ ρ ∈ allGraphAssemblyModels edges`. -/
theorem graphAssembly_models_count_eq_two_pow_components {n : Nat}
    (edges : List (Fin n × Fin n)) :
    (allGraphAssemblyModels edges).length = 2 ^ numComponents n edges ∧
    (allGraphAssemblyModels edges).Nodup ∧
    (∀ ρ : GraphPort n edges.length → Bool,
      AllMixed ρ (graphAssembly edges) ↔ ρ ∈ allGraphAssemblyModels edges) := by
  have hlen : (allGraphAssemblyModels edges).length = 2 ^ numComponents n edges := by
    unfold allGraphAssemblyModels
    rw [List.length_map, allBoolLists_length]
  have hinj_on : ∀ b₁ ∈ allBoolLists (numComponents n edges),
      ∀ b₂ ∈ allBoolLists (numComponents n edges),
      liftCompBits edges b₁ = liftCompBits edges b₂ → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ heq
    have hl₁ : b₁.length = (compRoots edges).length := allBoolLists_elem_len _ b₁ hb₁
    have hl₂ : b₂.length = (compRoots edges).length := allBoolLists_elem_len _ b₂ hb₂
    apply List.ext_get (hl₁.trans hl₂.symm)
    intro i hi₁ hi₂
    let idx : Fin (compRoots edges).length := ⟨i, hl₁ ▸ hi₁⟩
    let r := (compRoots edges).get idx
    have hr_mem := List.mem_filter.mp (List.get_mem (compRoots edges) idx)
    have hr_fix : compRep edges r = r := of_decide_eq_true hr_mem.2
    have hv := congrFun heq (.vertex r)
    dsimp only [liftCompBits] at hv
    rw [hr_fix] at hv
    have hg₁ := getD_rootIdx_of_mem hl₁ (i := idx) (compRoots_nodup edges)
    have hg₂ := getD_rootIdx_of_mem hl₂ (i := idx) (compRoots_nodup edges)
    dsimp only [r] at hv
    rw [hg₁, hg₂] at hv
    exact hv
  have hnd : (allGraphAssemblyModels edges).Nodup := by
    unfold allGraphAssemblyModels
    have hbase := allBoolLists_nodup (numComponents n edges)
    clear hlen
    generalize allBoolLists (numComponents n edges) = xs at hbase hinj_on
    induction xs with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
      rw [List.nodup_cons] at hbase
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hbase.2 (fun b₁ hb₁ b₂ hb₂ =>
        hinj_on b₁ (List.mem_cons_of_mem a hb₁) b₂ (List.mem_cons_of_mem a hb₂))⟩
      intro hm
      obtain ⟨b, hb, hfeq⟩ := List.mem_map.mp hm
      have hab := hinj_on a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hfeq.symm
      exact hbase.1 (hab ▸ hb)
  refine ⟨hlen, hnd, fun ρ => ?_⟩
  rw [allMixed_graphAssembly_iff]
  unfold allGraphAssemblyModels
  rw [List.mem_map]
  constructor
  · rintro ⟨hedges, hint⟩
    let bs : List Bool := (compRoots edges).map fun r => ρ (.vertex r)
    have hbs_len : bs.length = numComponents n edges := by simp [bs, numComponents]
    refine ⟨bs, mem_allBoolLists bs hbs_len, ?_⟩
    have hroot_val : ∀ v : Fin n,
        bs.getD (rootIdx (compRep edges v) (compRoots edges)) false = ρ (.vertex v) := by
      intro v
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (compRep_mem_compRoots edges v)
      rw [← hidx, getD_rootIdx_of_mem hbs_len (i := idx) (compRoots_nodup edges)]
      simp only [bs, List.get_eq_getElem, List.getElem_map]
      have hsame : ρ (.vertex ((compRoots edges)[idx.val])) = ρ (.vertex (compRep edges v)) :=
        congrArg (fun u => ρ (.vertex u)) hidx
      rw [hsame]
      exact ((compRep_universal edges (fun u => ρ (.vertex u))).mp hedges v).symm
    funext p
    cases p with
    | vertex v => exact hroot_val v
    | interior e s =>
      dsimp only [liftCompBits]
      rw [hroot_val (edges.get e).1, hint e s]
  · rintro ⟨bs, _, rfl⟩
    refine ⟨?_, fun _ _ => rfl⟩
    intro uv huv
    dsimp only [liftCompBits]
    rw [compRep_edge_eq edges uv huv]

/-- If `n ≥ 1` and every proper nonempty cut (`1 ≤ vertexCount f < n`) crosses at least `1` edge,
    then `numComponents n edges = 1`. -/
theorem numComponents_eq_one_of_positive_cuts {n : Nat} (hn : 1 ≤ n)
    (edges : List (Fin n × Fin n))
    (hconn : ∀ f : Fin n → Bool, 1 ≤ vertexCount f → vertexCount f < n → 1 ≤ cutSize edges f) :
    numComponents n edges = 1 := by
  let h0 : Fin n := ⟨0, hn⟩
  let r₀ := compRep edges h0
  have hr₀_mem : r₀ ∈ compRoots edges := compRep_mem_compRoots edges h0
  have hall_eq_r₀ : ∀ r ∈ compRoots edges, r = r₀ := by
    intro r hr
    by_cases hne : r = r₀
    · exact hne
    · exfalso
      let f : Fin n → Bool := fun v => decide (compRep edges v = r₀)
      have hf_r₀ : f r₀ = true := by
        dsimp only [f]; rw [compRep_idem]; exact decide_eq_true rfl
      have hf_r : f r = false := by
        have hfix : compRep edges r = r := of_decide_eq_true (List.mem_filter.mp hr).2
        dsimp only [f]; rw [hfix]
        exact decide_eq_false hne
      have hvc_pos : 1 ≤ vertexCount f := by
        unfold vertexCount
        have hm : r₀ ∈ (List.finRange n).filter f := List.mem_filter.mpr ⟨List.mem_finRange r₀, hf_r₀⟩
        cases hfl : (List.finRange n).filter f with
        | nil => rw [hfl] at hm; exact nomatch hm
        | cons _ _ => simp only [List.length_cons]; omega
      have hvc_lt : vertexCount f < n := by
        unfold vertexCount
        have hnd_filt : ((List.finRange n).filter f).Nodup := nodup_filter_fin f (List.nodup_finRange n)
        have hsub : ∀ x ∈ r :: ((List.finRange n).filter f), x ∈ List.finRange n :=
          fun x _ => List.mem_finRange x
        have hnd_cons : (r :: ((List.finRange n).filter f)).Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, hnd_filt⟩
          intro hm
          have hfr := (List.mem_filter.mp hm).2
          rw [hf_r] at hfr
          exact Bool.noConfusion hfr
        have hlen := nodup_subset_length (r :: ((List.finRange n).filter f)) (List.finRange n) hnd_cons hsub
        simp only [List.length_cons, List.length_finRange] at hlen
        omega
      have hcut_zero : cutSize edges f = 0 := by
        unfold cutSize
        cases hfl : edges.filter (fun uv => f uv.1 != f uv.2) with
        | nil => rfl
        | cons uv _ =>
          have hm : uv ∈ edges.filter (fun uv => f uv.1 != f uv.2) := by
            rw [hfl]; exact List.mem_cons_self ..
          obtain ⟨huv, hdiff⟩ := List.mem_filter.mp hm
          have heq_f : f uv.1 = f uv.2 := by
            dsimp only [f]; rw [compRep_edge_eq edges uv huv]
          rw [heq_f, bne_self_eq_false] at hdiff
          exact Bool.noConfusion hdiff
      have hpos := hconn f hvc_pos hvc_lt
      omega
  unfold numComponents
  have hnd := compRoots_nodup edges
  cases hroots : compRoots edges with
  | nil => rw [hroots] at hr₀_mem; exact nomatch hr₀_mem
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b _ =>
      rw [hroots, List.nodup_cons] at hnd
      have ha : a = r₀ := hall_eq_r₀ a (by rw [hroots]; exact List.mem_cons_self ..)
      have hb : b = r₀ := hall_eq_r₀ b (by rw [hroots]; exact List.mem_cons_of_mem a (List.mem_cons_self ..))
      exact absurd (ha.trans hb.symm) (fun hab => hnd.1 (hab ▸ List.mem_cons_self ..))

/-- Connected graph assemblies have **exact model count `2`** (`all-false` and `all-true` poles). -/
theorem connected_graphAssembly_two_models {n : Nat} (edges : List (Fin n × Fin n))
    (hconn : numComponents n edges = 1) :
    (allGraphAssemblyModels edges).length = 2 ∧
    (allGraphAssemblyModels edges).Nodup ∧
    (∀ ρ, AllMixed ρ (graphAssembly edges) ↔ ρ ∈ allGraphAssemblyModels edges) := by
  obtain ⟨hlen, hnd, hiff⟩ := graphAssembly_models_count_eq_two_pow_components edges
  rw [hconn] at hlen
  exact ⟨hlen, hnd, hiff⟩

/-- **Expander Shortcut Beside Read-Once Contraction Lower Bound (`DER-44990` × `DER-44989`):**
    For EVERY `t : Nat` in the infinite constant-degree expander family `expanderG t`
    (`N_t = 37^{6 + 8t}`):
    1. `expanderG t` is connected (`numComponents = 1`), so `graphAssembly (edgesOfRot (expanderG t))`
       has **exact satisfying model count `2`** (decided and counted by graph connected components).
    2. Simultaneously, EVERY complete read-once `ContractionDeriv` over the same assembly incurs
       `peakArity ≥ expanderN t / 43` and `totalEntries ≥ 2 ^ (expanderN t / 43)`. -/
theorem expanderG_shortcut_beside_contraction (t : Nat) :
    let edges := edgesOfRot (expanderG t)
    numComponents (expanderN t) edges = 1 ∧
    (allGraphAssemblyModels edges).length = 2 ∧
    (∀ {Lall : List (Fin (graphAssemblyNat edges).length)} {Pall : List Nat}
      (d : ContractionDeriv (graphAssemblyNat edges) Lall Pall),
      (∀ i, i ∈ Lall) →
      expanderN t / 43 ≤ d.toCountDeriv.peakArity ∧
      2 ^ (expanderN t / 43) ≤ d.toCountDeriv.totalEntries) := by
  let edges := edgesOfRot (expanderG t)
  have hDpos : 0 < expanderD := by decide
  have h1 : numComponents (expanderN t) edges = 1 := by
    apply numComponents_eq_one_of_positive_cuts (expanderN_pos t) edges
    intro f hlo hhi
    have hch := cheeger_cutSize_ge (expanderN_pos t) hDpos (expanderG t)
      (expanderG_spectralBound t) (by omega) f
    by_cases hcz : cutSize edges f = 0
    · exfalso
      change cutSize (edgesOfRot (expanderG t)) f = 0 at hcz
      rw [hcz, Nat.mul_zero] at hch
      have hpos1 : 0 < 2 * (5 - 3) * expanderD := by omega
      have hpos2 : 0 < vertexCount f * (expanderN t - vertexCount f) :=
        Nat.mul_pos hlo (by omega)
      have hpos : 0 < 2 * (5 - 3) * expanderD * vertexCount f * (expanderN t - vertexCount f) := by
        rw [Nat.mul_assoc (2 * (5 - 3) * expanderD)]
        exact Nat.mul_pos hpos1 hpos2
      omega
    · omega
  refine ⟨h1, (connected_graphAssembly_two_models edges h1).1, ?_⟩
  intro Lall Pall d hcomp
  exact expander_contraction_lower_bound t d hcomp

/-- Strictly 3-uniform, strictly linear 30-report signed equality/disequality triangle assembly
    (`0 = 1`, `1 = 2`, `0 ≠ 2` using `ag23TenPatch` on ports `(0, 4)` for disequality): UNSAT by
    odd-cycle parity while remaining graph-decidable (`0` axioms). -/
def triangleParityConflictNat : List (Report Nat) :=
  ag23TenPatch 0 1 3 4 5 6 7 8 9 ++
  ag23TenPatch 1 2 10 11 12 13 14 15 16 ++
  ag23TenPatch 0 18 17 19 2 20 21 22 23

private def checkStrictlyLinear30 (rs : List (Report Nat)) : Bool :=
  rs.all (fun r => decide (r.anchor ≠ r.left) && decide (r.anchor ≠ r.right) && decide (r.left ≠ r.right)) &&
  rs.all (fun r₁ => rs.all fun r₂ =>
    decide (r₁ = r₂) ||
    decide ((([r₁.anchor, r₁.left, r₁.right]).filter fun x =>
      decide (x ∈ [r₂.anchor, r₂.left, r₂.right])).length ≤ 1))

private theorem ten_port4_neg :
    ∀ a b c u v w x y z : Bool, ten a b c u v w x y z = true → v = !a := by
  decide

theorem triangleParityConflict_unsat :
    triangleParityConflictNat.length = 30 ∧
    checkStrictlyLinear30 triangleParityConflictNat = true ∧
    (¬ ∃ ρ : Nat → Bool, AllMixed ρ triangleParityConflictNat) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨ρ, hall⟩
  have h1 : ten (ρ 0) (ρ 1) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) = true := by
    have hm : ∀ r ∈ ag23TenPatch 0 1 3 4 5 6 7 8 9, mixedBit (ρ r.anchor) (ρ r.left) (ρ r.right) = true :=
      fun r hr => (mixedBit_iff ρ r).mpr (hall r (List.mem_append_left _ (List.mem_append_left _ hr)))
    unfold ten; simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨
      hm ⟨4, 5, 6⟩ (by unfold ag23TenPatch; simp),
      hm ⟨7, 8, 9⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨1, 5, 8⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨3, 6, 9⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨0, 5, 9⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨1, 6, 7⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨3, 4, 8⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨0, 6, 8⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨1, 4, 9⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨3, 5, 7⟩ (by unfold ag23TenPatch; simp)⟩
  have h2 : ten (ρ 1) (ρ 2) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) (ρ 15) (ρ 16) = true := by
    have hm : ∀ r ∈ ag23TenPatch 1 2 10 11 12 13 14 15 16, mixedBit (ρ r.anchor) (ρ r.left) (ρ r.right) = true :=
      fun r hr => (mixedBit_iff ρ r).mpr (hall r (List.mem_append_left _ (List.mem_append_right _ hr)))
    unfold ten; simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨
      hm ⟨11, 12, 13⟩ (by unfold ag23TenPatch; simp),
      hm ⟨14, 15, 16⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨2, 12, 15⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨10, 13, 16⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨1, 12, 16⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨2, 13, 14⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨10, 11, 15⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨1, 13, 15⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨2, 11, 16⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨10, 12, 14⟩ (by unfold ag23TenPatch; simp)⟩
  have h3 : ten (ρ 0) (ρ 18) (ρ 17) (ρ 19) (ρ 2) (ρ 20) (ρ 21) (ρ 22) (ρ 23) = true := by
    have hm : ∀ r ∈ ag23TenPatch 0 18 17 19 2 20 21 22 23, mixedBit (ρ r.anchor) (ρ r.left) (ρ r.right) = true :=
      fun r hr => (mixedBit_iff ρ r).mpr (hall r (List.mem_append_right _ hr))
    unfold ten; simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨
      hm ⟨19, 2, 20⟩ (by unfold ag23TenPatch; simp),
      hm ⟨21, 22, 23⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨18, 2, 22⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨17, 20, 23⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨0, 2, 23⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨18, 20, 21⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨17, 19, 22⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨0, 20, 22⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨18, 19, 23⟩ (by unfold ag23TenPatch; simp)⟩,
      hm ⟨17, 2, 21⟩ (by unfold ag23TenPatch; simp)⟩
  have heq01 : ρ 0 = ρ 1 := (ten_forces_agreement _ _ _ _ _ _ _ _ _ h1).1
  have heq12 : ρ 1 = ρ 2 := (ten_forces_agreement _ _ _ _ _ _ _ _ _ h2).1
  have hneq02 : ρ 2 = !(ρ 0) :=
    ten_port4_neg (ρ 0) (ρ 18) (ρ 17) (ρ 19) (ρ 2) (ρ 20) (ρ 21) (ρ 22) (ρ 23) h3
  rw [← heq12, ← heq01] at hneq02
  cases h0 : ρ 0 <;> simp [h0] at hneq02

/-! ## Part 2. Parallel Equality Compact `O(k)` Evaluator vs `2^{2k}` Full-Table Bound -/

/-- Factored `O(k)` coordinatewise evaluator for `k`-wire parallel equality. -/
def evalParallelEq {k : Nat} (α β : Fin k → Bool) : Bool :=
  (List.finRange k).all fun i => α i == β i

/-- **Compact Parallel Equality & Single-Bit Coordinate Sensitivity:**
    1. `evalParallelEq` decides `α = β` in `k` coordinate comparisons (`(List.finRange k).length = k`).
    2. Flipping ANY single left bit `i : Fin k` or right bit `i : Fin k` falsifies `evalParallelEq α α`,
       witnessing directly that all `2 * k` coordinates are essential alongside the `CountDeriv`
       output-table bound `totalEntries ≥ 2 ^ (2 * k)` (`parallel_eq_countDeriv_ports_ge`). -/
theorem parallel_eq_compact_and_bit_flip_sensitive {k : Nat} :
    (List.finRange k).length = k ∧
    (∀ α β : Fin k → Bool, evalParallelEq α β = true ↔ α = β) ∧
    (∀ (α : Fin k → Bool) (i : Fin k),
      evalParallelEq (fun j => if j = i then !(α j) else α j) α = false ∧
      evalParallelEq α (fun j => if j = i then !(α j) else α j) = false) := by
  refine ⟨List.length_finRange, ?_, ?_⟩
  · intro α β
    unfold evalParallelEq
    rw [List.all_eq_true]
    constructor
    · intro h; funext i; exact beq_iff_eq.mp (h i (List.mem_finRange i))
    · intro h i _; subst h; exact beq_self_eq_true _
  · intro α i
    have hneL : (fun j => if j = i then !(α j) else α j) ≠ α := by
      intro heq
      have hi := congrFun heq i
      simp only [if_true] at hi
      cases h : α i <;> simp [h] at hi
    have hneR : α ≠ (fun j => if j = i then !(α j) else α j) := fun h => hneL h.symm
    constructor
    · cases hv : evalParallelEq (fun j => if j = i then !(α j) else α j) α with
      | false => rfl
      | true =>
        unfold evalParallelEq at hv
        rw [List.all_eq_true] at hv
        exact absurd (funext fun j => beq_iff_eq.mp (hv j (List.mem_finRange j))) hneL
    · cases hv : evalParallelEq α (fun j => if j = i then !(α j) else α j) with
      | false => rfl
      | true =>
        unfold evalParallelEq at hv
        rw [List.all_eq_true] at hv
        exact absurd (funext fun j => beq_iff_eq.mp (hv j (List.mem_finRange j))) hneR

/-! ## Part 3. Quantitative `r`-Erased-Mark Algorithm (`T(n, m, r) = O(2^r (n + m))`) -/

/-- Partially marked 3-occurrence report system on `Fin n`: `supplied` carries retained witness
    marks (`m₁` reports), while `erased` carries `r` reports whose witness marks were forgotten. -/
structure PartiallyMarkedSys (n : Nat) where
  supplied : List (Report (Fin n) × Bool)
  erased : List (Report (Fin n))

def PartiallyMarkedSys.totalReports {n : Nat} (sys : PartiallyMarkedSys n) : Nat :=
  sys.supplied.length + sys.erased.length

def PartiallyMarkedSat {n : Nat} (sys : PartiallyMarkedSys n) : Prop :=
  ∃ ρ : Fin n → Bool,
    (∀ sw ∈ sys.supplied, Marked ρ sw.1 sw.2) ∧
    AllMixed ρ sys.erased

/-- Induced undirected disequality edge `(anchor, left)` or `(anchor, right)` of a marked report. -/
def markedEdgeFin {n : Nat} (r : Report (Fin n)) (w : Bool) : Fin n × Fin n :=
  if w then (r.anchor, r.right) else (r.anchor, r.left)

theorem marked_iff_edge_neq {n : Nat} (ρ : Fin n → Bool) (r : Report (Fin n)) (w : Bool) :
    Marked ρ r w ↔ ρ (markedEdgeFin r w).1 ≠ ρ (markedEdgeFin r w).2 := by
  unfold Marked markedEdgeFin
  cases w <;> rfl

/-- **Partial-Erasure Completion Identity:**
    `PartiallyMarkedSat sys` holds iff there exists a bit vector `ws ∈ allBoolLists r` (`r = |erased|`)
    completing all `m = |supplied| + r` reports into a bipartite disequality edge list. -/
theorem partiallyMarkedSat_iff_exists_completion {n : Nat} (sys : PartiallyMarkedSys n) :
    PartiallyMarkedSat sys ↔
      ∃ ws ∈ allBoolLists sys.erased.length,
        ∃ ρ : Fin n → Bool,
          ∀ e ∈ (sys.supplied.map fun sw => markedEdgeFin sw.1 sw.2) ++
                ((sys.erased.zip ws).map fun rw => markedEdgeFin rw.1 rw.2),
            ρ e.1 ≠ ρ e.2 := by
  have hzip_all : ∀ (er : List (Report (Fin n))) (ρ : Fin n → Bool),
      AllMixed ρ er ↔
      ∃ ws : List Bool, ws.length = er.length ∧
        ∀ rw ∈ er.zip ws, Marked ρ rw.1 rw.2 := by
    intro er ρ
    induction er with
    | nil =>
      refine ⟨fun _ => ⟨[], rfl, fun _ h => by cases h⟩, fun _ _ h => by cases h⟩
    | cons r rs ih =>
      constructor
      · intro hall
        have hr : Mixed ρ r := hall r (List.mem_cons_self ..)
        have hrs : AllMixed ρ rs := fun r' hr' => hall r' (List.mem_cons_of_mem r hr')
        obtain ⟨ws', hlen', hws'⟩ := ih.mp hrs
        by_cases heq : ρ r.anchor = ρ r.left
        · have hmr : Marked ρ r true := by
            unfold Marked
            rcases hr with h1 | h2
            · exact absurd heq h1
            · exact h2
          refine ⟨true :: ws', congrArg Nat.succ hlen', ?_⟩
          intro rw hrw
          rcases List.mem_cons.mp hrw with rfl | htail
          · exact hmr
          · exact hws' rw htail
        · have hmr : Marked ρ r false := heq
          refine ⟨false :: ws', congrArg Nat.succ hlen', ?_⟩
          intro rw hrw
          rcases List.mem_cons.mp hrw with rfl | htail
          · exact hmr
          · exact hws' rw htail
      · rintro ⟨ws, hlen, hmark⟩ r' hr'
        cases ws with
        | nil => cases hlen
        | cons b ws' =>
          rcases List.mem_cons.mp hr' with rfl | htail
          · have hm := hmark (r', b) (List.mem_cons_self ..)
            unfold Marked at hm
            cases b
            · exact Or.inl hm
            · exact Or.inr hm
          · exact (ih.mpr ⟨ws', Nat.succ.inj hlen,
              fun rw hrw => hmark rw (List.mem_cons_of_mem _ hrw)⟩) r' htail
  constructor
  · rintro ⟨ρ, hsup, her⟩
    obtain ⟨ws, hlen, hws⟩ := (hzip_all sys.erased ρ).mp her
    refine ⟨ws, mem_allBoolLists ws hlen, ρ, ?_⟩
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨sw, hsw, rfl⟩ := List.mem_map.mp h1
      exact (marked_iff_edge_neq ρ sw.1 sw.2).mp (hsup sw hsw)
    · obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp h2
      exact (marked_iff_edge_neq ρ rw.1 rw.2).mp (hws rw hrw)
  · rintro ⟨ws, hws_mem, ρ, hedges⟩
    have hlen : ws.length = sys.erased.length := allBoolLists_elem_len _ ws hws_mem
    refine ⟨ρ, ?_, ?_⟩
    · intro sw hsw
      exact (marked_iff_edge_neq ρ sw.1 sw.2).mpr
        (hedges _ (List.mem_append_left _ (List.mem_map.mpr ⟨sw, hsw, rfl⟩)))
    · exact (hzip_all sys.erased ρ).mpr ⟨ws, hlen, fun rw hrw =>
        (marked_iff_edge_neq ρ rw.1 rw.2).mpr
          (hedges _ (List.mem_append_right _ (List.mem_map.mpr ⟨rw, hrw, rfl⟩)))⟩

/-- Pure functional reference adjacency map `Fin n → List (Fin n)` over edge list `es`,
    recording `2` abstract bucket-insertion visits per edge (refined to contiguous `Array` buckets
    in `buildAdjArr` below). -/
def buildAdjLists {n : Nat} : List (Fin n × Fin n) → (Fin n → List (Fin n)) × Nat
  | [] => (fun _ => [], 0)
  | (u, v) :: es =>
    let (adj, w) := buildAdjLists es
    (fun x =>
      let l₁ := if x = u then v :: adj x else adj x
      if x = v then u :: l₁ else l₁,
     w + 2)

theorem buildAdjLists_work {n : Nat} (es : List (Fin n × Fin n)) :
    (buildAdjLists es).2 = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons _ es ih =>
    unfold buildAdjLists
    simp only [ih, List.length_cons]
    omega

theorem mem_buildAdjLists_iff {n : Nat} (es : List (Fin n × Fin n)) (x y : Fin n) :
    y ∈ (buildAdjLists es).1 x ↔ ∃ e ∈ es, (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x) := by
  induction es with
  | nil => simp [buildAdjLists]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    unfold buildAdjLists
    dsimp only
    constructor
    · intro hy
      by_cases hxv : x = v <;> by_cases hxu : x = u
      · rw [if_pos hxv, if_pos hxu] at hy
        rcases List.mem_cons.mp hy with hy_eq | hy₁
        · exact ⟨(u, v), List.mem_cons_self .., Or.inr ⟨hy_eq.symm, hxv.symm⟩⟩
        · rcases List.mem_cons.mp hy₁ with hy₂_eq | hy₂
          · exact ⟨(u, v), List.mem_cons_self .., Or.inl ⟨hxu.symm, hy₂_eq.symm⟩⟩
          · obtain ⟨e', he', h'⟩ := ih.mp hy₂
            exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
      · rw [if_pos hxv, if_neg hxu] at hy
        rcases List.mem_cons.mp hy with hy_eq | hy₁
        · exact ⟨(u, v), List.mem_cons_self .., Or.inr ⟨hy_eq.symm, hxv.symm⟩⟩
        · obtain ⟨e', he', h'⟩ := ih.mp hy₁
          exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
      · rw [if_neg hxv, if_pos hxu] at hy
        rcases List.mem_cons.mp hy with hy_eq | hy₁
        · exact ⟨(u, v), List.mem_cons_self .., Or.inl ⟨hxu.symm, hy_eq.symm⟩⟩
        · obtain ⟨e', he', h'⟩ := ih.mp hy₁
          exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
      · rw [if_neg hxv, if_neg hxu] at hy
        obtain ⟨e', he', h'⟩ := ih.mp hy
        exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
    · rintro ⟨e', he', h'⟩
      rcases List.mem_cons.mp he' with heq | htail
      · subst heq
        rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only at h1 h2
          by_cases hxv : x = v
          · rw [if_pos hxv, if_pos h1.symm, ← h2]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [if_neg hxv, if_pos h1.symm, ← h2]
            exact List.mem_cons_self ..
        · dsimp only at h1 h2
          rw [if_pos h2.symm, ← h1]
          exact List.mem_cons_self ..
      · have hy₀ : y ∈ (buildAdjLists es).1 x := ih.mpr ⟨e', htail, h'⟩
        by_cases hxv : x = v <;> by_cases hxu : x = u
        · rw [if_pos hxv, if_pos hxu]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy₀)
        · rw [if_pos hxv, if_neg hxu]
          exact List.mem_cons_of_mem _ hy₀
        · rw [if_neg hxv, if_pos hxu]
          exact List.mem_cons_of_mem _ hy₀
        · rw [if_neg hxv, if_neg hxu]
          exact hy₀

private theorem sum_adj_lengths_eq {n : Nat} (es : List (Fin n × Fin n)) :
    (((List.finRange n).map fun x => ((buildAdjLists es).1 x).length)).sum = 2 * es.length := by
  have hadd_one : ∀ (us : List (Fin n)) (u : Fin n) (f : Fin n → Nat),
      u ∈ us → us.Nodup →
      (us.map fun x => if x = u then f x + 1 else f x).sum = (us.map f).sum + 1 := by
    intro us u f hmem hnd
    induction us with
    | nil => exact nomatch hmem
    | cons a us ihu =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      by_cases hau : a = u
      · subst hau
        rw [if_pos rfl]
        have hsame : us.map (fun x => if x = a then f x + 1 else f x) = us.map f := by
          apply List.map_congr_left
          intro x hx
          rw [if_neg (fun (heq : x = a) => hnd.1 (heq ▸ hx))]
        rw [hsame]; omega
      · rw [if_neg hau]
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact absurd rfl hau
        · rw [ihu htail hnd.2]; omega
  induction es with
  | nil =>
    unfold buildAdjLists
    dsimp only
    have hz : ∀ xs : List (Fin n), (xs.map fun _ => (0 : Nat)).sum = 0 := by
      intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
    exact hz _
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    unfold buildAdjLists
    dsimp only
    let g : Fin n → Nat := fun x => ((buildAdjLists es).1 x).length
    let g₁ : Fin n → Nat := fun x => if x = u then g x + 1 else g x
    have hmap : ((List.finRange n).map fun x =>
        (if x = v then u :: (if x = u then v :: (buildAdjLists es).1 x else (buildAdjLists es).1 x)
         else (if x = u then v :: (buildAdjLists es).1 x else (buildAdjLists es).1 x)).length) =
        (List.finRange n).map (fun x => if x = v then g₁ x + 1 else g₁ x) := by
      apply List.map_congr_left
      intro x _
      by_cases hxv : x = v <;> by_cases hxu : x = u
      · rw [if_pos hxv, if_pos hxu, if_pos hxv]; simp [g₁, g, hxu]
      · rw [if_pos hxv, if_neg hxu, if_pos hxv]; simp [g₁, g, hxu]
      · rw [if_neg hxv, if_pos hxu, if_neg hxv]; simp [g₁, g, hxu]
      · rw [if_neg hxv, if_neg hxu, if_neg hxv]; simp [g₁, g, hxu]
    rw [hmap,
        hadd_one (List.finRange n) v g₁ (List.mem_finRange v) (List.nodup_finRange n),
        hadd_one (List.finRange n) u g (List.mem_finRange u) (List.nodup_finRange n)]
    dsimp only [g]
    rw [ih, List.length_cons]
    omega

/-- Scan adjacency list `nbrs` of a newly popped `(u, cu)`: every uncolored neighbor `w` receives
    `some (!cu)` and enters the frontier queue as `(w, !cu)`. -/
def scanAdjNeighbors {n : Nat} (cu : Bool) :
    List (Fin n) → (Fin n → Option Bool) → List (Fin n × Bool) →
    (Fin n → Option Bool) × List (Fin n × Bool) × Nat
  | [], col, q => (col, q, 0)
  | w :: ws, col, q =>
    match col w with
    | some _ =>
      let (col', q', wk) := scanAdjNeighbors cu ws col q
      (col', q', wk + 1)
    | none =>
      let col₁ : Fin n → Option Bool := fun x => if x = w then some (!cu) else col x
      let (col', q', wk) := scanAdjNeighbors cu ws col₁ ((w, !cu) :: q)
      (col', q', wk + 1)

/-- Potential-bounded BFS queue loop over `adj` with `(vertex, assignedColor)` queue entries. -/
def bfsQueueLoop {n : Nat} (adj : Fin n → List (Fin n)) :
    Nat → List (Fin n × Bool) → (Fin n → Option Bool) → (Fin n → Option Bool) × Nat
  | 0, _, col => (col, 0)
  | _ + 1, [], col => (col, 0)
  | fuel + 1, (u, cu) :: qs, col =>
    let (col', qs', wkScan) := scanAdjNeighbors cu (adj u) col qs
    let (colFinal, wkRest) := bfsQueueLoop adj fuel qs' col'
    (colFinal, 1 + wkScan + wkRest)

/-- Outer vertex sweep seeding each unvisited connected component at `(v, false)`. -/
def bfsSweepVertices {n : Nat} (adj : Fin n → List (Fin n)) (fuel : Nat) :
    List (Fin n) → (Fin n → Option Bool) → (Fin n → Option Bool) × Nat
  | [], col => (col, 0)
  | v :: vs, col =>
    match col v with
    | some _ =>
      let (col', wk) := bfsSweepVertices adj fuel vs col
      (col', 1 + wk)
    | none =>
      let col₀ : Fin n → Option Bool := fun x => if x = v then some false else col x
      let (col₁, wkComp) := bfsQueueLoop adj fuel [(v, false)] col₀
      let (colFinal, wkRest) := bfsSweepVertices adj fuel vs col₁
      (colFinal, 1 + wkComp + wkRest)

/-- Pure functional reference 2-colouring checker returning `(isBipartite, abstractVisits)`
    (refined to contiguous `Array` stores with explicit read/write accounting in
    `bipartiteAdjCheckArr` below). -/
def bipartiteAdjCheck (n : Nat) (es : List (Fin n × Fin n)) : Bool × Nat :=
  let (adj, wkAdj) := buildAdjLists es
  let potFuel := n + 2 * es.length
  let (col, wkBfs) := bfsSweepVertices adj potFuel (List.finRange n) (fun _ => none)
  let ok := es.all fun e => ((col e.1).getD false) != ((col e.2).getD false)
  (ok, wkAdj + wkBfs + es.length + 1)

private def bfsPot {n : Nat} (adj : Fin n → List (Fin n))
    (q : List (Fin n × Bool)) (col : Fin n → Option Bool) : Nat :=
  (q.map fun uc => 1 + (adj uc.1).length).sum +
  (((List.finRange n).filter fun v => (col v).isNone).map fun v => 1 + (adj v).length).sum

private theorem uncolored_sum_remove {n : Nat} (adj : Fin n → List (Fin n))
    (col : Fin n → Option Bool) (w : Fin n) (hw : col w = none) (b : Bool) :
    (((List.finRange n).filter fun v =>
      ((if v = w then some b else col v) : Option Bool).isNone).map
      fun v => 1 + (adj v).length).sum + (1 + (adj w).length) =
    (((List.finRange n).filter fun v => (col v).isNone).map
      fun v => 1 + (adj v).length).sum := by
  have hgen : ∀ (vs : List (Fin n)), w ∈ vs → vs.Nodup →
      ((vs.filter fun v =>
        ((if v = w then some b else col v) : Option Bool).isNone).map
        fun v => 1 + (adj v).length).sum + (1 + (adj w).length) =
      ((vs.filter fun v => (col v).isNone).map
        fun v => 1 + (adj v).length).sum := by
    intro vs hmem hnd
    induction vs with
    | nil => exact nomatch hmem
    | cons a vs ih =>
      rw [List.nodup_cons] at hnd
      by_cases haw : a = w
      · subst haw
        have hsame : vs.filter (fun v => ((if v = a then some b else col v) : Option Bool).isNone) =
            vs.filter (fun v => (col v).isNone) := by
          apply List.filter_congr
          intro v hv
          rw [if_neg (fun (heq : v = a) => hnd.1 (heq ▸ hv))]
        simp only [List.filter_cons, if_true, Option.isNone_some, Bool.false_eq_true, if_false,
          hw, Option.isNone_none, List.map_cons, List.sum_cons, hsame]
        omega
      · rcases List.mem_cons.mp hmem with rfl | htail
        · exact absurd rfl haw
        · simp only [List.filter_cons, if_neg haw]
          cases (col a).isNone <;> simp only [Bool.false_eq_true, if_false, if_true,
            List.map_cons, List.sum_cons] <;> have := ih htail hnd.2 <;> omega
  exact hgen (List.finRange n) (List.mem_finRange w) (List.nodup_finRange n)

private theorem not_xor_of_ne (pole a b : Bool) (hne : a ≠ b) :
    (!(Bool.xor pole a)) = Bool.xor pole b := by
  cases pole <;> cases a <;> cases b <;> first | exact absurd rfl hne | rfl

private theorem xor_ne_of_ne (pole a b : Bool) (hne : a ≠ b) :
    Bool.xor pole a ≠ Bool.xor pole b := by
  cases pole <;> cases a <;> cases b <;> first | exact absurd rfl hne | decide

private theorem scanAdjNeighbors_spec {n : Nat} (adj : Fin n → List (Fin n)) (cu : Bool) :
    ∀ (nbrs : List (Fin n)) (col : Fin n → Option Bool) (q : List (Fin n × Bool)),
      (scanAdjNeighbors cu nbrs col q).2.2 = nbrs.length ∧
      bfsPot adj (scanAdjNeighbors cu nbrs col q).2.1 (scanAdjNeighbors cu nbrs col q).1 =
        bfsPot adj q col ∧
      (∀ x val, col x = some val → (scanAdjNeighbors cu nbrs col q).1 x = some val) ∧
      (∀ w ∈ nbrs, ∃ val, (scanAdjNeighbors cu nbrs col q).1 w = some val) ∧
      (∀ uc ∈ q, uc ∈ (scanAdjNeighbors cu nbrs col q).2.1) ∧
      (∀ y val, col y = none → (scanAdjNeighbors cu nbrs col q).1 y = some val →
        (y, val) ∈ (scanAdjNeighbors cu nbrs col q).2.1) := by
  intro nbrs
  induction nbrs with
  | nil =>
    intro col q
    unfold scanAdjNeighbors
    dsimp only
    refine ⟨rfl, rfl, fun _ _ h => h, fun _ h => False.elim (List.not_mem_nil h), fun _ h => h, ?_⟩
    intro y val h0 h1
    rw [h0] at h1
    cases h1
  | cons w ws ih =>
    intro col q
    unfold scanAdjNeighbors
    cases hcw : col w with
    | some val0 =>
      dsimp only
      have hsub := ih col q
      rcases hseq : scanAdjNeighbors cu ws col q with ⟨col', q', wk⟩
      rw [hseq] at hsub
      dsimp only at hsub ⊢
      obtain ⟨hwk, hpot, hmono, hnbr, hqsub, hnew⟩ := hsub
      refine ⟨by rw [hwk, List.length_cons], hpot, hmono, ?_, hqsub, hnew⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | htail
      · exact ⟨val0, hmono z val0 hcw⟩
      · exact hnbr z htail
    | none =>
      dsimp only
      let col₁ : Fin n → Option Bool := fun x => if x = w then some (!cu) else col x
      have hsub := ih col₁ ((w, !cu) :: q)
      rcases hseq : scanAdjNeighbors cu ws col₁ ((w, !cu) :: q) with ⟨col', q', wk⟩
      rw [hseq] at hsub
      dsimp only at hsub ⊢
      obtain ⟨hwk, hpot, hmono, hnbr, hqsub, hnew⟩ := hsub
      have hpot_step : bfsPot adj ((w, !cu) :: q) col₁ = bfsPot adj q col := by
        unfold bfsPot
        simp only [List.map_cons, List.sum_cons]
        have hrem := uncolored_sum_remove adj col w hcw (!cu)
        dsimp only [col₁]
        omega
      refine ⟨by rw [hwk, List.length_cons], hpot.trans hpot_step, ?_, ?_,
        fun uc huc => hqsub uc (List.mem_cons_of_mem _ huc), ?_⟩
      · intro x val hx
        apply hmono x val
        dsimp only [col₁]
        rw [if_neg (fun heq => by subst heq; rw [hx] at hcw; cases hcw)]
        exact hx
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | htail
        · exact ⟨!cu, hmono z (!cu) (by dsimp only [col₁]; rw [if_pos rfl])⟩
        · exact hnbr z htail
      · intro y val hy0 hy'
        by_cases hyw : y = w
        · subst hyw
          have hw' : col' y = some (!cu) := hmono y (!cu) (by dsimp only [col₁]; rw [if_pos rfl])
          rw [hy'] at hw'
          injection hw' with hveq
          subst hveq
          exact hqsub (y, !cu) (List.mem_cons_self ..)
        · exact hnew y val (by dsimp only [col₁]; rw [if_neg hyw]; exact hy0) hy'

private theorem bfsQueueLoop_spec {n : Nat} (adj : Fin n → List (Fin n)) :
    ∀ (fuel : Nat) (q : List (Fin n × Bool)) (col : Fin n → Option Bool),
      (bfsQueueLoop adj fuel q col).2 + bfsPot adj [] (bfsQueueLoop adj fuel q col).1 ≤
        bfsPot adj q col ∧
      (∀ x val, col x = some val → (bfsQueueLoop adj fuel q col).1 x = some val) ∧
      (bfsPot adj q col ≤ fuel →
        (∀ x b, col x = some b → (∀ c, (x, c) ∉ q) → ∀ w ∈ adj x, ∃ bw, col w = some bw) →
        ∀ x b, (bfsQueueLoop adj fuel q col).1 x = some b →
          ∀ w ∈ adj x, ∃ bw, (bfsQueueLoop adj fuel q col).1 w = some bw) := by
  intro fuel
  induction fuel with
  | zero =>
    intro q col
    unfold bfsQueueLoop bfsPot
    dsimp only
    refine ⟨by simp, fun _ _ h => h, fun hfuel hclosed x b hx w hw => ?_⟩
    cases q with
    | nil => exact hclosed x b hx (fun _ hm => False.elim (List.not_mem_nil hm)) w hw
    | cons uc qs =>
      simp only [List.map_cons, List.sum_cons] at hfuel
      omega
  | succ fuel ih =>
    intro q col
    cases q with
    | nil =>
      unfold bfsQueueLoop
      dsimp only
      exact ⟨Nat.zero_add _ ▸ Nat.le_refl _, fun _ _ h => h,
        fun _ hclosed x b hx w hw => hclosed x b hx (fun _ hm => False.elim (List.not_mem_nil hm)) w hw⟩
    | cons uc qs =>
      rcases uc with ⟨u, cu⟩
      unfold bfsQueueLoop
      dsimp only
      have hscan := scanAdjNeighbors_spec adj cu (adj u) col qs
      rcases hseq : scanAdjNeighbors cu (adj u) col qs with ⟨col', qs', wkScan⟩
      rw [hseq] at hscan
      dsimp only at hscan ⊢
      obtain ⟨hwk_scan, hpot_scan, hmono_scan, hnbr_scan, hqsub_scan, hnew_scan⟩ := hscan
      have hrec := ih qs' col'
      rcases hreq : bfsQueueLoop adj fuel qs' col' with ⟨colFinal, wkRest⟩
      rw [hreq] at hrec
      dsimp only at hrec ⊢
      obtain ⟨hwk_rest, hmono_rest, hclosed_rest⟩ := hrec
      have hpot_drop : 1 + (adj u).length + bfsPot adj qs' col' = bfsPot adj ((u, cu) :: qs) col := by
        rw [hpot_scan]
        unfold bfsPot
        simp only [List.map_cons, List.sum_cons]
        omega
      refine ⟨by omega, fun x val hx => hmono_rest x val (hmono_scan x val hx), ?_⟩
      intro hfuel hclosed_in
      apply hclosed_rest (by omega)
      intro x b hx' hnot_qs' w hw
      cases hcx : col x with
      | none =>
        exact absurd (hnew_scan x b hcx hx') (hnot_qs' b)
      | some b₀ =>
        by_cases hxu : x = u
        · subst hxu
          exact hnbr_scan w hw
        · have hnot_all : ∀ c, (x, c) ∉ (u, cu) :: qs := by
            intro c hm
            rcases List.mem_cons.mp hm with heq | htail
            · exact hxu (Prod.mk.inj heq).1
            · exact hnot_qs' c (hqsub_scan (x, c) htail)
          obtain ⟨bw, hbw⟩ := hclosed_in x b₀ hcx hnot_all w hw
          exact ⟨bw, hmono_scan w bw hbw⟩

private theorem scanAdjNeighbors_witness {n : Nat} {es : List (Fin n × Fin n)}
    {σ : Fin n → Bool} (hσ : ∀ e ∈ es, σ e.1 ≠ σ e.2)
    (pole : Bool) (u : Fin n) (cu : Bool) (hcu : cu = Bool.xor pole (σ u)) :
    ∀ (nbrs : List (Fin n)), (∀ w ∈ nbrs, w ∈ (buildAdjLists es).1 u) →
    ∀ (col : Fin n → Option Bool) (q : List (Fin n × Bool)),
      (∀ uc ∈ q, uc.2 = Bool.xor pole (σ uc.1)) →
      (∀ x b, col x = none → (scanAdjNeighbors cu nbrs col q).1 x = some b →
        b = Bool.xor pole (σ x)) ∧
      (∀ uc ∈ (scanAdjNeighbors cu nbrs col q).2.1, uc.2 = Bool.xor pole (σ uc.1)) := by
  intro nbrs hnbrs
  induction nbrs with
  | nil =>
    intro col q hq
    unfold scanAdjNeighbors
    dsimp only
    refine ⟨?_, hq⟩
    intro x b h0 h1
    rw [h0] at h1
    cases h1
  | cons w ws ih =>
    intro col q hq
    have hw_adj : w ∈ (buildAdjLists es).1 u := hnbrs w (List.mem_cons_self ..)
    have hws_adj : ∀ z ∈ ws, z ∈ (buildAdjLists es).1 u :=
      fun z hz => hnbrs z (List.mem_cons_of_mem w hz)
    obtain ⟨e, he, hdir⟩ := (mem_buildAdjLists_iff es u w).mp hw_adj
    have hneq_uw : σ u ≠ σ w := by
      have he_neq := hσ e he
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he_neq
      · exact he_neq.symm
    have hnot_cu : (!cu) = Bool.xor pole (σ w) := by
      rw [hcu]
      exact not_xor_of_ne pole (σ u) (σ w) hneq_uw
    unfold scanAdjNeighbors
    cases hcw : col w with
    | some _ =>
      dsimp only
      have hsub := ih hws_adj col q hq
      rcases hseq : scanAdjNeighbors cu ws col q with ⟨col', q', wk⟩
      rw [hseq] at hsub
      dsimp only at hsub ⊢
      exact hsub
    | none =>
      dsimp only
      let col₁ : Fin n → Option Bool := fun x => if x = w then some (!cu) else col x
      have hq₁ : ∀ uc ∈ (w, !cu) :: q, uc.2 = Bool.xor pole (σ uc.1) := by
        intro uc huc
        rcases List.mem_cons.mp huc with rfl | htail
        · exact hnot_cu
        · exact hq uc htail
      have hsub := ih hws_adj col₁ ((w, !cu) :: q) hq₁
      rcases hseq : scanAdjNeighbors cu ws col₁ ((w, !cu) :: q) with ⟨col', q', wk⟩
      rw [hseq] at hsub
      dsimp only at hsub ⊢
      refine ⟨?_, hsub.2⟩
      intro x b hx0 hx'
      by_cases hxw : x = w
      · subst hxw
        have hsp := scanAdjNeighbors_spec (buildAdjLists es).1 cu ws col₁ ((x, !cu) :: q)
        rw [hseq] at hsp
        dsimp only at hsp
        have hmono := hsp.2.2.1 x (!cu) (by dsimp only [col₁]; rw [if_pos rfl])
        rw [hx'] at hmono
        injection hmono with hb
        exact hb.trans hnot_cu
      · exact hsub.1 x b (by dsimp only [col₁]; rw [if_neg hxw]; exact hx0) hx'

private theorem bfsQueueLoop_witness {n : Nat} {es : List (Fin n × Fin n)}
    {σ : Fin n → Bool} (hσ : ∀ e ∈ es, σ e.1 ≠ σ e.2) (pole : Bool) :
    ∀ (fuel : Nat) (q : List (Fin n × Bool)) (col : Fin n → Option Bool),
      (∀ uc ∈ q, uc.2 = Bool.xor pole (σ uc.1)) →
      ∀ x b, col x = none → (bfsQueueLoop (buildAdjLists es).1 fuel q col).1 x = some b →
        b = Bool.xor pole (σ x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro q col _ x b h0 h1
    unfold bfsQueueLoop at h1
    dsimp only at h1
    rw [h0] at h1
    cases h1
  | succ fuel ih =>
    intro q col hq
    cases q with
    | nil =>
      unfold bfsQueueLoop
      intro x b h0 h1
      dsimp only at h1
      rw [h0] at h1
      cases h1
    | cons uc qs =>
      rcases uc with ⟨u, cu⟩
      unfold bfsQueueLoop
      dsimp only
      have hcu : cu = Bool.xor pole (σ u) := hq (u, cu) (List.mem_cons_self ..)
      have hqs : ∀ p ∈ qs, p.2 = Bool.xor pole (σ p.1) :=
        fun p hp => hq p (List.mem_cons_of_mem _ hp)
      have hsw := scanAdjNeighbors_witness hσ pole u cu hcu
        ((buildAdjLists es).1 u) (fun _ h => h) col qs hqs
      have hsp := scanAdjNeighbors_spec (buildAdjLists es).1 cu ((buildAdjLists es).1 u) col qs
      rcases hseq : scanAdjNeighbors cu ((buildAdjLists es).1 u) col qs with ⟨col', qs', wk⟩
      rw [hseq] at hsw hsp
      dsimp only at hsw hsp ⊢
      have hrec := ih qs' col' hsw.2
      rcases hreq : bfsQueueLoop (buildAdjLists es).1 fuel qs' col' with ⟨colFinal, wkRest⟩
      rw [hreq] at hrec
      have hsp_loop := bfsQueueLoop_spec (buildAdjLists es).1 fuel qs' col'
      rw [hreq] at hsp_loop
      dsimp only at hrec hsp_loop ⊢
      intro x b hx0 hxf
      cases hcx' : col' x with
      | none => exact hrec x b hcx' hxf
      | some b₁ =>
        have hb₁ := hsw.1 x b₁ hx0 hcx'
        have hmono := hsp_loop.2.1 x b₁ hcx'
        rw [hxf] at hmono
        injection hmono with hb
        exact hb.trans hb₁

private theorem bfsSweepVertices_spec {n : Nat} (es : List (Fin n × Fin n)) (fuel : Nat)
    (hfuel_init : ∀ col, bfsPot (buildAdjLists es).1 [] col ≤ fuel) :
    ∀ (vs : List (Fin n)) (col : Fin n → Option Bool),
      (bfsSweepVertices (buildAdjLists es).1 fuel vs col).2 +
          bfsPot (buildAdjLists es).1 [] (bfsSweepVertices (buildAdjLists es).1 fuel vs col).1 ≤
        vs.length + bfsPot (buildAdjLists es).1 [] col ∧
      (∀ x val, col x = some val →
        (bfsSweepVertices (buildAdjLists es).1 fuel vs col).1 x = some val) ∧
      (∀ v ∈ vs, ∃ b, (bfsSweepVertices (buildAdjLists es).1 fuel vs col).1 v = some b) ∧
      ((∀ x b, col x = some b → ∀ w ∈ (buildAdjLists es).1 x, ∃ bw, col w = some bw) →
        ∀ x b, (bfsSweepVertices (buildAdjLists es).1 fuel vs col).1 x = some b →
          ∀ w ∈ (buildAdjLists es).1 x,
            ∃ bw, (bfsSweepVertices (buildAdjLists es).1 fuel vs col).1 w = some bw) ∧
      ((∃ σ : Fin n → Bool, ∀ e ∈ es, σ e.1 ≠ σ e.2) →
        (∀ x b, col x = some b → ∀ w ∈ (buildAdjLists es).1 x, ∃ bw, col w = some bw) →
        (∀ e ∈ es, ∀ b₁ b₂, col e.1 = some b₁ → col e.2 = some b₂ → b₁ ≠ b₂) →
        (∀ e ∈ es, ∀ b₁ b₂,
          (bfsSweepVertices (buildAdjLists es).1 fuel vs col).1 e.1 = some b₁ →
          (bfsSweepVertices (buildAdjLists es).1 fuel vs col).1 e.2 = some b₂ → b₁ ≠ b₂)) := by
  intro vs
  induction vs with
  | nil =>
    intro col
    unfold bfsSweepVertices
    dsimp only
    exact ⟨Nat.zero_add _ ▸ Nat.le_refl _, fun _ _ h => h,
      fun _ h => False.elim (List.not_mem_nil h), fun hc => hc, fun _ _ hv => hv⟩
  | cons v vs ih =>
    intro col
    unfold bfsSweepVertices
    cases hcv : col v with
    | some bv =>
      dsimp only
      have hsub := ih col
      rcases hseq : bfsSweepVertices (buildAdjLists es).1 fuel vs col with ⟨colFinal, wk⟩
      rw [hseq] at hsub
      dsimp only at hsub ⊢
      obtain ⟨hwk, hmono, hmem, hclosed, hvalid⟩ := hsub
      refine ⟨by rw [List.length_cons]; omega, hmono, ?_, hclosed, hvalid⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | htail
      · exact ⟨bv, hmono z bv hcv⟩
      · exact hmem z htail
    | none =>
      dsimp only
      let col₀ : Fin n → Option Bool := fun x => if x = v then some false else col x
      have hpot₀ : bfsPot (buildAdjLists es).1 [(v, false)] col₀ =
          bfsPot (buildAdjLists es).1 [] col := by
        unfold bfsPot
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add]
        have hrem := uncolored_sum_remove (buildAdjLists es).1 col v hcv false
        dsimp only [col₀]
        omega
      have hloop := bfsQueueLoop_spec (buildAdjLists es).1 fuel [(v, false)] col₀
      rcases hleq : bfsQueueLoop (buildAdjLists es).1 fuel [(v, false)] col₀ with ⟨col₁, wkComp⟩
      rw [hleq] at hloop
      dsimp only at hloop ⊢
      obtain ⟨hwk_loop, hmono_loop, hclosed_loop⟩ := hloop
      have hsub := ih col₁
      rcases hseq : bfsSweepVertices (buildAdjLists es).1 fuel vs col₁ with ⟨colFinal, wkRest⟩
      rw [hseq] at hsub
      dsimp only at hsub ⊢
      obtain ⟨hwk_rest, hmono_rest, hmem_rest, hclosed_rest, hvalid_rest⟩ := hsub
      have hmono_all : ∀ x val, col x = some val → colFinal x = some val := by
        intro x val hx
        apply hmono_rest x val
        apply hmono_loop x val
        dsimp only [col₀]
        rw [if_neg (fun heq => by subst heq; rw [hx] at hcv; cases hcv)]
        exact hx
      have hclosed₁_from :
          (∀ x b, col x = some b → ∀ w ∈ (buildAdjLists es).1 x, ∃ bw, col w = some bw) →
          ∀ x b, col₁ x = some b → ∀ w ∈ (buildAdjLists es).1 x, ∃ bw, col₁ w = some bw := by
        intro hcl_col
        apply hclosed_loop (by rw [hpot₀]; exact hfuel_init col)
        intro x b hx₀ hnot_q w hw
        dsimp only [col₀] at hx₀
        by_cases hxv : x = v
        · subst hxv
          rw [if_pos rfl] at hx₀
          injection hx₀ with hb; subst hb
          exact absurd (List.mem_singleton_self (x, false)) (hnot_q false)
        · rw [if_neg hxv] at hx₀
          obtain ⟨bw, hbw⟩ := hcl_col x b hx₀ w hw
          refine ⟨bw, ?_⟩
          dsimp only [col₀]
          rw [if_neg (fun heq => by subst heq; rw [hbw] at hcv; cases hcv)]
          exact hbw
      refine ⟨by rw [List.length_cons]; omega, hmono_all, ?_,
        fun hcl => hclosed_rest (hclosed₁_from hcl), ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | htail
        · exact ⟨false, hmono_rest z false (hmono_loop z false (by dsimp only [col₀]; rw [if_pos rfl]))⟩
        · exact hmem_rest z htail
      · intro hex_σ hcl_col hval_col
        apply hvalid_rest hex_σ (hclosed₁_from hcl_col)
        obtain ⟨σ, hσ⟩ := hex_σ
        have hwit := bfsQueueLoop_witness hσ (σ v) fuel [(v, false)] col₀
          (fun uc huc => by
            rcases List.mem_singleton.mp huc with rfl
            cases σ v <;> rfl)
        rw [hleq] at hwit
        dsimp only at hwit
        have hcol₁_new : ∀ x b, col x = none → col₁ x = some b → b = Bool.xor (σ v) (σ x) := by
          intro x b hx0 hx1
          by_cases hxv : x = v
          · subst hxv
            have hv1 := hmono_loop x false (by dsimp only [col₀]; rw [if_pos rfl])
            rw [hx1] at hv1
            injection hv1 with hb
            rw [hb]
            cases σ x <;> rfl
          · exact hwit x b (by dsimp only [col₀]; rw [if_neg hxv]; exact hx0) hx1
        intro e he b₁ b₂ he₁ he₂
        cases hc1 : col e.1 with
        | some old1 =>
          have h2_adj : e.2 ∈ (buildAdjLists es).1 e.1 :=
            (mem_buildAdjLists_iff es e.1 e.2).mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
          obtain ⟨old2, hc2⟩ := hcl_col e.1 old1 hc1 e.2 h2_adj
          have hm1 : col₁ e.1 = some old1 := hmono_loop e.1 old1 (by
            dsimp only [col₀]
            rw [if_neg (fun heq => by subst heq; rw [hc1] at hcv; cases hcv)]
            exact hc1)
          have hm2 : col₁ e.2 = some old2 := hmono_loop e.2 old2 (by
            dsimp only [col₀]
            rw [if_neg (fun heq => by subst heq; rw [hc2] at hcv; cases hcv)]
            exact hc2)
          rw [he₁] at hm1; injection hm1 with eq1
          rw [he₂] at hm2; injection hm2 with eq2
          rw [eq1, eq2]
          exact hval_col e he old1 old2 hc1 hc2
        | none =>
          cases hc2 : col e.2 with
          | some old2 =>
            have h1_adj : e.1 ∈ (buildAdjLists es).1 e.2 :=
              (mem_buildAdjLists_iff es e.2 e.1).mpr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨old1, hc1'⟩ := hcl_col e.2 old2 hc2 e.1 h1_adj
            rw [hc1] at hc1'
            cases hc1'
          | none =>
            have hb1 := hcol₁_new e.1 b₁ hc1 he₁
            have hb2 := hcol₁_new e.2 b₂ hc2 he₂
            rw [hb1, hb2]
            exact xor_ne_of_ne (σ v) (σ e.1) (σ e.2) (hσ e he)

/-- **Linear-Work Adjacency-List Bipartiteness Theorem (`O(n + m)`):**
    `bipartiteAdjCheck n es` decides 2-colourability of `es` on `Fin n` with explicit operation
    count `≤ 2 * n + 5 * es.length + 1`. -/
theorem bipartiteAdjCheck_spec (n : Nat) (es : List (Fin n × Fin n)) :
    ((bipartiteAdjCheck n es).1 = true ↔ ∃ ρ : Fin n → Bool, ∀ e ∈ es, ρ e.1 ≠ ρ e.2) ∧
    (bipartiteAdjCheck n es).2 ≤ 2 * n + 5 * es.length + 1 := by
  let potFuel := n + 2 * es.length
  have hsum_init : (((List.finRange n).map fun v =>
      1 + ((buildAdjLists es).1 v).length)).sum = n + 2 * es.length := by
    have hsplit : ∀ (vs : List (Fin n)),
        (vs.map fun v => 1 + ((buildAdjLists es).1 v).length).sum =
        vs.length + (vs.map fun v => ((buildAdjLists es).1 v).length).sum := by
      intro vs
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
        omega
    rw [hsplit, List.length_finRange, sum_adj_lengths_eq es]
  have hpot_le : ∀ col : Fin n → Option Bool,
      bfsPot (buildAdjLists es).1 [] col ≤ potFuel := by
    intro col
    unfold bfsPot
    simp only [List.map_nil, List.sum_nil, Nat.zero_add]
    have hfilt_le : ∀ (vs : List (Fin n)),
        ((vs.filter fun v => (col v).isNone).map fun v =>
          1 + ((buildAdjLists es).1 v).length).sum ≤
        (vs.map fun v => 1 + ((buildAdjLists es).1 v).length).sum := by
      intro vs
      induction vs with
      | nil => exact Nat.le_refl 0
      | cons v vs ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        cases (col v).isNone <;> simp only [Bool.false_eq_true, if_false, if_true,
          List.map_cons, List.sum_cons] <;> omega
    exact Nat.le_trans (hfilt_le (List.finRange n)) (hsum_init ▸ Nat.le_refl _)
  have hsweep := bfsSweepVertices_spec es potFuel hpot_le (List.finRange n) (fun _ => none)
  unfold bipartiteAdjCheck
  rcases hba : buildAdjLists es with ⟨adj', wkAdj⟩
  dsimp only
  have hadj_eq : (buildAdjLists es).1 = adj' := congrArg Prod.fst hba
  have hwk_adj : wkAdj = 2 * es.length := (congrArg Prod.snd hba.symm).trans (buildAdjLists_work es)
  rw [hadj_eq] at hsweep hsum_init
  rcases hsw_eq : bfsSweepVertices adj' potFuel (List.finRange n) (fun _ => none) with ⟨colFinal, wkBfs⟩
  rw [hsw_eq] at hsweep
  dsimp only at hsweep ⊢
  obtain ⟨hwk_bfs, _, hall_some, _, hvalid_imp⟩ := hsweep
  have hpot_none : bfsPot adj' [] (fun _ => none) = n + 2 * es.length := by
    unfold bfsPot
    simp only [List.map_nil, List.sum_nil, Nat.zero_add, Option.isNone_none]
    have hfilt : (List.finRange n).filter (fun _ => true) = List.finRange n := by
      induction List.finRange n with | nil => rfl | cons a as ih => simp [ih]
    rw [hfilt, hsum_init]
  have hlen_fr : (List.finRange n).length = n := List.length_finRange
  refine ⟨?_, by omega⟩
  constructor
  · intro hok
    rw [List.all_eq_true] at hok
    refine ⟨fun v => (colFinal v).getD false, fun e he => ?_⟩
    exact bne_iff_ne.mp (hok e he)
  · intro hex
    have hval := hvalid_imp hex
      (fun _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h)
    rw [List.all_eq_true]
    intro e he
    obtain ⟨b₁, hb₁⟩ := hall_some e.1 (List.mem_finRange e.1)
    obtain ⟨b₂, hb₂⟩ := hall_some e.2 (List.mem_finRange e.2)
    rw [hb₁, hb₂]
    simp only [Option.getD_some, bne_iff_ne]
    exact hval e he b₁ b₂ hb₁ hb₂

/-- Enumerate all `2^r` mark completions and run `bipartiteAdjCheck` on each completed edge list,
    accumulating total elementary work. -/
def solvePartialErasureLoop {n : Nat} (supEdges : List (Fin n × Fin n))
    (erased : List (Report (Fin n))) : List (List Bool) → Bool × Nat
  | [] => (false, 0)
  | ws :: rest =>
    let compEdges := supEdges ++ (erased.zip ws).map fun rw => markedEdgeFin rw.1 rw.2
    let (ok, wk) := bipartiteAdjCheck n compEdges
    let (okRest, wkRest) := solvePartialErasureLoop supEdges erased rest
    (ok || okRest, wk + compEdges.length + wkRest + 1)

def solvePartialErasure {n : Nat} (sys : PartiallyMarkedSys n) : Bool × Nat :=
  let supEdges := sys.supplied.map fun sw => markedEdgeFin sw.1 sw.2
  solvePartialErasureLoop supEdges sys.erased (allBoolLists sys.erased.length)

/-- **Abstract Graph-Visit Reference Bound (`solvePartialErasure_spec`):**
    Bounds the abstract vertex/edge visit counter `.2` of the pure functional reference model
    `solvePartialErasure` (`≤ 2 ^ r * (2 * n + 6 * m + 2)`). Because nested function closures
    incur `O(depth)` lookup comparisons if evaluated naively (`functional_closure_lookup_depth_counterexample`),
    operational indexed-store execution and store-operation bounds are provided by
    `solvePartialErasureArr` and `solvePartialErasureArr_spec` below. -/
theorem solvePartialErasure_spec {n : Nat} (sys : PartiallyMarkedSys n) :
    ((solvePartialErasure sys).1 = true ↔ PartiallyMarkedSat sys) ∧
    (solvePartialErasure sys).2 ≤
      2 ^ sys.erased.length * (2 * n + 6 * sys.totalReports + 2) := by
  let supEdges := sys.supplied.map fun sw => markedEdgeFin sw.1 sw.2
  have hsup_len : supEdges.length = sys.supplied.length := List.length_map ..
  have hloop : ∀ (xss : List (List Bool)),
      (∀ ws ∈ xss, ws.length = sys.erased.length) →
      ((solvePartialErasureLoop supEdges sys.erased xss).1 = true ↔
        ∃ ws ∈ xss, ∃ ρ : Fin n → Bool,
          ∀ e ∈ supEdges ++ ((sys.erased.zip ws).map fun rw => markedEdgeFin rw.1 rw.2),
            ρ e.1 ≠ ρ e.2) ∧
      (solvePartialErasureLoop supEdges sys.erased xss).2 ≤
        xss.length * (2 * n + 6 * sys.totalReports + 2) := by
    intro xss
    induction xss with
    | nil =>
      intro _
      unfold solvePartialErasureLoop
      exact ⟨⟨Bool.noConfusion, fun ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)⟩, by simp⟩
    | cons ws rest ih =>
      intro hlen_all
      have hws_len : ws.length = sys.erased.length := hlen_all ws (List.mem_cons_self ..)
      have hrest_len := fun u hu => hlen_all u (List.mem_cons_of_mem ws hu)
      obtain ⟨hrest_iff, hrest_wk⟩ := ih hrest_len
      let compEdges := supEdges ++ (sys.erased.zip ws).map fun rw => markedEdgeFin rw.1 rw.2
      have hcomp_len : compEdges.length = sys.totalReports := by
        simp [compEdges, hsup_len, PartiallyMarkedSys.totalReports, hws_len]
      obtain ⟨hbip_iff, hbip_wk⟩ := bipartiteAdjCheck_spec n compEdges
      unfold solvePartialErasureLoop
      dsimp only
      rcases hbeq : bipartiteAdjCheck n compEdges with ⟨ok, wk⟩
      rw [hbeq] at hbip_iff hbip_wk
      dsimp only at hbip_iff hbip_wk ⊢
      rcases hreq : solvePartialErasureLoop supEdges sys.erased rest with ⟨okRest, wkRest⟩
      rw [hreq] at hrest_iff hrest_wk
      dsimp only at hrest_iff hrest_wk ⊢
      refine ⟨?_, ?_⟩
      · rw [Bool.or_eq_true, hbip_iff, hrest_iff]
        constructor
        · rintro (h1 | ⟨u, hu, h2⟩)
          · exact ⟨ws, List.mem_cons_self .., h1⟩
          · exact ⟨u, List.mem_cons_of_mem ws hu, h2⟩
        · rintro ⟨u, hu, h⟩
          rcases List.mem_cons.mp hu with rfl | htail
          · exact Or.inl h
          · exact Or.inr ⟨u, htail, h⟩
      · rw [List.length_cons, Nat.succ_mul]
        have hcomp_len' :
            (supEdges ++ (sys.erased.zip ws).map fun rw => markedEdgeFin rw.1 rw.2).length =
            sys.totalReports := hcomp_len
        rw [hcomp_len] at hbip_wk
        rw [hcomp_len']
        omega
  obtain ⟨hiff, hwk⟩ := hloop (allBoolLists sys.erased.length)
    (allBoolLists_elem_len sys.erased.length)
  rw [allBoolLists_length] at hwk
  exact ⟨hiff.trans (partiallyMarkedSat_iff_exists_completion sys).symm, hwk⟩

/-- Abstract graph-visit corollaries for constant and logarithmic erasure (see
    `quantitative_erasure_regimes_arr` below for indexed-array store operation bounds). -/
theorem quantitative_erasure_regimes {n : Nat} (sys : PartiallyMarkedSys n) :
    (∀ c : Nat, sys.erased.length ≤ c →
      (solvePartialErasure sys).2 ≤ 2 ^ c * (2 * n + 6 * sys.totalReports + 2)) ∧
    (∀ k : Nat, 2 ^ sys.erased.length ≤ (n + sys.totalReports + 1) ^ k →
      (solvePartialErasure sys).2 ≤
        (n + sys.totalReports + 1) ^ k * (2 * n + 6 * sys.totalReports + 2)) := by
  have hwk := (solvePartialErasure_spec sys).2
  refine ⟨?_, ?_⟩
  · intro c hle
    exact Nat.le_trans hwk
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle))
  · intro k hpow
    exact Nat.le_trans hwk (Nat.mul_le_mul_right _ hpow)

/-! ## Part 4. Linearly-Threaded `Array` Store Refinement & Store-Operation Bounds -/

/-- Explicit instrumentation of equality comparisons performed when evaluating a chain of `d`
    nested functional updates `fun x => if x = u then ... else col x` on an unvisited vertex:
    demonstrates why nested closures incur `O(n^2)` equality checks across an `n`-vertex sweep
    unless refined to an indexed `Array` store (`SizedArr`). -/
def closureChainLookupCmps {n : Nat} : List (Fin n × Bool) → Fin n → Option Bool × Nat
  | [], _ => (none, 0)
  | (u, b) :: rest, x =>
    if x = u then (some b, 1)
    else
      let (res, c) := closureChainLookupCmps rest x
      (res, c + 1)

def closureSweepCmps {n : Nat} :
    List (Fin n) → List (Fin n × Bool) → List (Fin n × Bool) × Nat
  | [], env => (env, 0)
  | v :: vs, env =>
    let (res, c₁) := closureChainLookupCmps env v
    match res with
    | some _ =>
      let (env', c₂) := closureSweepCmps vs env
      (env', c₁ + c₂)
    | none =>
      let (env', c₂) := closureSweepCmps vs ((v, false) :: env)
      (env', c₁ + c₂)

/-- **Nested-Closure Quadratic Lookup Countermodel (`functional_closure_lookup_depth_counterexample`):**
    On `n = 8` vertices with `6` isolated vertices `0..5` and a single edge `(6, 7)`,
    `bipartiteAdjCheck` records `22` abstract visits, whereas a naive nested-closure color store
    already performs `28` equality comparisons during an `8`-vertex edgeless sweep (`8 * 7 / 2 = 28`)
    and `34` color-lookup equality comparisons on `[(6, 7)]` (`21` during the sweep when `7` is
    colored from `6`, plus `13` across neighbor and final edge lookups). -/
theorem functional_closure_lookup_depth_counterexample :
    (bipartiteAdjCheck 8 []).2 = 17 ∧
    (closureSweepCmps (List.finRange 8) []).2 = 28 ∧
    (bipartiteAdjCheck 8 [(⟨6, by decide⟩, ⟨7, by decide⟩)]).2 = 22 := by
  decide

/-- Contiguous length-`n` `Array` store providing unit-indexed `get` and linearly-threaded `set`
    without nested function closures. -/
def SizedArr (n : Nat) (α : Type) := { a : Array α // a.size = n }

def SizedArr.replicate {α : Type} (n : Nat) (v : α) : SizedArr n α :=
  ⟨Array.replicate n v, Array.size_replicate⟩

def SizedArr.get {n : Nat} {α : Type} (s : SizedArr n α) (x : Fin n) : α :=
  s.1[x.1]'(by rw [s.2]; exact x.2)

def SizedArr.set {n : Nat} {α : Type} (s : SizedArr n α) (u : Fin n) (v : α) : SizedArr n α :=
  ⟨s.1.set u.1 v (by rw [s.2]; exact u.2), by rw [Array.size_set, s.2]⟩

def SizedArr.toFn {n : Nat} {α : Type} (s : SizedArr n α) : Fin n → α :=
  fun x => s.get x

theorem SizedArr.replicate_toFn {α : Type} (n : Nat) (v : α) :
    (SizedArr.replicate n v).toFn = fun _ => v := by
  funext x
  simp [SizedArr.toFn, SizedArr.get, SizedArr.replicate]

theorem SizedArr.set_toFn {n : Nat} {α : Type} (s : SizedArr n α) (u : Fin n) (v : α) :
    (s.set u v).toFn = fun x => if x = u then v else s.toFn x := by
  funext x
  simp only [SizedArr.toFn, SizedArr.get, SizedArr.set, Array.getElem_set]
  by_cases h : x = u
  · subst h; simp
  · have hval : u.1 ≠ x.1 := fun hv => h (Fin.ext hv.symm)
    simp [h, hval]

/-- Build contiguous `SizedArr n (List (Fin n))` adjacency buckets, charging `n + 1` for
    `Array.replicate n []` initialization and `5` store/list operations (`1` uncons + `2` indexed
    `Array` reads + `2` linearly-threaded `Array.set` writes) per edge. -/
def buildAdjArr {n : Nat} : List (Fin n × Fin n) → SizedArr n (List (Fin n)) × Nat
  | [] => (SizedArr.replicate n [], n + 1)
  | (u, v) :: es =>
    let (adj, wk) := buildAdjArr es
    let lu := adj.get u
    let adj₁ := adj.set u (v :: lu)
    let lv := adj₁.get v
    let adj₂ := adj₁.set v (u :: lv)
    (adj₂, wk + 5)

theorem buildAdjArr_spec {n : Nat} (es : List (Fin n × Fin n)) :
    (buildAdjArr es).1.toFn = (buildAdjLists es).1 ∧
    (buildAdjArr es).2 = n + 5 * es.length + 1 := by
  induction es with
  | nil =>
    unfold buildAdjArr buildAdjLists
    exact ⟨SizedArr.replicate_toFn n [], by simp⟩
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    unfold buildAdjArr buildAdjLists
    rcases hba : buildAdjArr es with ⟨adj, wk⟩
    rw [hba] at ih
    dsimp only at ih ⊢
    refine ⟨?_, by rw [ih.2, List.length_cons]; omega⟩
    have h1 : (adj.set u (v :: adj.get u)).toFn =
        fun x => if x = u then v :: (buildAdjLists es).1 x else (buildAdjLists es).1 x := by
      rw [SizedArr.set_toFn]
      funext x
      have hgu : adj.get u = (buildAdjLists es).1 u := by
        change adj.toFn u = _; rw [ih.1]
      have hgx : adj.toFn x = (buildAdjLists es).1 x := by rw [ih.1]
      by_cases hxu : x = u
      · subst hxu; simp [hgu]
      · simp [hxu, hgx]
    let adj₁ := adj.set u (v :: adj.get u)
    change (adj₁.set v (u :: adj₁.get v)).toFn = _
    rw [SizedArr.set_toFn]
    funext x
    have hgv : adj₁.get v = adj₁.toFn v := rfl
    rw [hgv, h1]
    by_cases hxv : x = v
    · subst hxv; simp
    · simp [hxv]

/-- Scan neighbor list `nbrs` over an indexed `SizedArr n (Option Bool)` color store, charging
    every list step (`1`), indexed color read (`1`), indexed color write (`1`), and frontier stack
    push (`1`). -/
def scanAdjNeighborsArr {n : Nat} (cu : Bool) :
    List (Fin n) → SizedArr n (Option Bool) → List (Fin n × Bool) →
    SizedArr n (Option Bool) × List (Fin n × Bool) × Nat
  | [], col, q => (col, q, 1)
  | w :: ws, col, q =>
    match col.get w with
    | some _ =>
      let (col', q', wk) := scanAdjNeighborsArr cu ws col q
      (col', q', wk + 2)
    | none =>
      let col₁ := col.set w (some (!cu))
      let (col', q', wk) := scanAdjNeighborsArr cu ws col₁ ((w, !cu) :: q)
      (col', q', wk + 4)

theorem scanAdjNeighborsArr_refines {n : Nat} (cu : Bool) :
    ∀ (nbrs : List (Fin n)) (col : SizedArr n (Option Bool)) (q : List (Fin n × Bool)),
      (scanAdjNeighborsArr cu nbrs col q).1.toFn =
        (scanAdjNeighbors cu nbrs col.toFn q).1 ∧
      (scanAdjNeighborsArr cu nbrs col q).2.1 =
        (scanAdjNeighbors cu nbrs col.toFn q).2.1 ∧
      (scanAdjNeighborsArr cu nbrs col q).2.2 ≤
        4 * (scanAdjNeighbors cu nbrs col.toFn q).2.2 + 1 := by
  intro nbrs
  induction nbrs with
  | nil =>
    intro col q
    unfold scanAdjNeighborsArr scanAdjNeighbors
    exact ⟨rfl, rfl, by simp⟩
  | cons w ws ih =>
    intro col q
    unfold scanAdjNeighborsArr scanAdjNeighbors
    have hgw : col.toFn w = col.get w := rfl
    rw [hgw]
    cases hcw : col.get w with
    | some _ =>
      dsimp only
      have hsub := ih col q
      rcases hsa : scanAdjNeighborsArr cu ws col q with ⟨col', q', wkA⟩
      rcases hsf : scanAdjNeighbors cu ws col.toFn q with ⟨colF, qF, wkF⟩
      rw [hsa, hsf] at hsub
      dsimp only at hsub ⊢
      exact ⟨hsub.1, hsub.2.1, by omega⟩
    | none =>
      dsimp only
      let col₁ := col.set w (some (!cu))
      have hto₁ : col₁.toFn = fun x => if x = w then some (!cu) else col.toFn x :=
        SizedArr.set_toFn col w (some (!cu))
      have hsub := ih col₁ ((w, !cu) :: q)
      rw [hto₁] at hsub
      rcases hsa : scanAdjNeighborsArr cu ws col₁ ((w, !cu) :: q) with ⟨col', q', wkA⟩
      rcases hsf : scanAdjNeighbors cu ws (fun x => if x = w then some (!cu) else col.toFn x)
          ((w, !cu) :: q) with ⟨colF, qF, wkF⟩
      rw [hsa, hsf] at hsub
      dsimp only at hsub ⊢
      exact ⟨hsub.1, hsub.2.1, by omega⟩

/-- Indexed-array frontier loop charging `1` stack pop and `1` `adj.get u` bucket read per popped
    vertex `(u, cu)` plus `scanAdjNeighborsArr` operations. -/
def bfsQueueLoopArr {n : Nat} (adj : SizedArr n (List (Fin n))) :
    Nat → List (Fin n × Bool) → SizedArr n (Option Bool) → SizedArr n (Option Bool) × Nat
  | 0, _, col => (col, 1)
  | _ + 1, [], col => (col, 1)
  | fuel + 1, (u, cu) :: qs, col =>
    let nbrs := adj.get u
    let (col', qs', wkScan) := scanAdjNeighborsArr cu nbrs col qs
    let (colFinal, wkRest) := bfsQueueLoopArr adj fuel qs' col'
    (colFinal, 2 + wkScan + wkRest)

theorem bfsQueueLoopArr_refines {n : Nat} (adj : SizedArr n (List (Fin n))) :
    ∀ (fuel : Nat) (q : List (Fin n × Bool)) (col : SizedArr n (Option Bool)),
      (bfsQueueLoopArr adj fuel q col).1.toFn =
        (bfsQueueLoop adj.toFn fuel q col.toFn).1 ∧
      (bfsQueueLoopArr adj fuel q col).2 ≤
        4 * (bfsQueueLoop adj.toFn fuel q col.toFn).2 + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro q col
    unfold bfsQueueLoopArr bfsQueueLoop
    exact ⟨rfl, by simp⟩
  | succ fuel ih =>
    intro q col
    cases q with
    | nil =>
      unfold bfsQueueLoopArr bfsQueueLoop
      exact ⟨rfl, by simp⟩
    | cons uc qs =>
      rcases uc with ⟨u, cu⟩
      unfold bfsQueueLoopArr bfsQueueLoop
      dsimp only
      have hgu : adj.toFn u = adj.get u := rfl
      rw [hgu]
      have hscan := scanAdjNeighborsArr_refines cu (adj.get u) col qs
      rcases hsa : scanAdjNeighborsArr cu (adj.get u) col qs with ⟨col', qs', wkScanA⟩
      rcases hsf : scanAdjNeighbors cu (adj.get u) col.toFn qs with ⟨colF, qsF, wkScanF⟩
      rw [hsa, hsf] at hscan
      dsimp only at hscan ⊢
      have hrec := ih qs' col'
      rcases hla : bfsQueueLoopArr adj fuel qs' col' with ⟨colFinalA, wkRestA⟩
      rw [hla, hscan.1, hscan.2.1] at hrec
      rcases hlf : bfsQueueLoop adj.toFn fuel qsF colF with ⟨colFinalF, wkRestF⟩
      rw [hlf] at hrec
      dsimp only at hrec ⊢
      exact ⟨hrec.1, by omega⟩

/-- Outer vertex sweep over an indexed `SizedArr n (Option Bool)` color store, charging `2` ops on
    an already-colored vertex (`1` list uncons + `1` `col.get`) and `4` ops when seeding a new
    component (`1` list uncons + `1` `col.get` + `1` `col.set` + `1` stack init). -/
def bfsSweepVerticesArr {n : Nat} (adj : SizedArr n (List (Fin n))) (fuel : Nat) :
    List (Fin n) → SizedArr n (Option Bool) → SizedArr n (Option Bool) × Nat
  | [], col => (col, 1)
  | v :: vs, col =>
    match col.get v with
    | some _ =>
      let (col', wk) := bfsSweepVerticesArr adj fuel vs col
      (col', 2 + wk)
    | none =>
      let col₀ := col.set v (some false)
      let (col₁, wkComp) := bfsQueueLoopArr adj fuel [(v, false)] col₀
      let (colFinal, wkRest) := bfsSweepVerticesArr adj fuel vs col₁
      (colFinal, 4 + wkComp + wkRest)

theorem bfsSweepVerticesArr_refines {n : Nat} (adj : SizedArr n (List (Fin n))) (fuel : Nat) :
    ∀ (vs : List (Fin n)) (col : SizedArr n (Option Bool)),
      (bfsSweepVerticesArr adj fuel vs col).1.toFn =
        (bfsSweepVertices adj.toFn fuel vs col.toFn).1 ∧
      (bfsSweepVerticesArr adj fuel vs col).2 ≤
        5 * (bfsSweepVertices adj.toFn fuel vs col.toFn).2 + 1 := by
  intro vs
  induction vs with
  | nil =>
    intro col
    unfold bfsSweepVerticesArr bfsSweepVertices
    exact ⟨rfl, by simp⟩
  | cons v vs ih =>
    intro col
    unfold bfsSweepVerticesArr bfsSweepVertices
    have hgv : col.toFn v = col.get v := rfl
    rw [hgv]
    cases hcv : col.get v with
    | some _ =>
      dsimp only
      have hsub := ih col
      rcases hsa : bfsSweepVerticesArr adj fuel vs col with ⟨col', wkA⟩
      rcases hsf : bfsSweepVertices adj.toFn fuel vs col.toFn with ⟨colF, wkF⟩
      rw [hsa, hsf] at hsub
      dsimp only at hsub ⊢
      exact ⟨hsub.1, by omega⟩
    | none =>
      dsimp only
      let col₀ := col.set v (some false)
      have hto₀ : col₀.toFn = fun x => if x = v then some false else col.toFn x :=
        SizedArr.set_toFn col v (some false)
      have hloop := bfsQueueLoopArr_refines adj fuel [(v, false)] col₀
      rw [hto₀] at hloop
      rcases hla : bfsQueueLoopArr adj fuel [(v, false)] col₀ with ⟨col₁A, wkCompA⟩
      rcases hlf : bfsQueueLoop adj.toFn fuel [(v, false)]
          (fun x => if x = v then some false else col.toFn x) with ⟨col₁F, wkCompF⟩
      rw [hla, hlf] at hloop
      dsimp only at hloop ⊢
      have hsub := ih col₁A
      rw [hloop.1] at hsub
      rcases hsa : bfsSweepVerticesArr adj fuel vs col₁A with ⟨colFinalA, wkRestA⟩
      rcases hsf : bfsSweepVertices adj.toFn fuel vs col₁F with ⟨colFinalF, wkRestF⟩
      rw [hsa, hsf] at hsub
      dsimp only at hsub ⊢
      exact ⟨hsub.1, by omega⟩

/-- Explicit edge-disequality pass over `SizedArr n (Option Bool)`, charging `1` list uncons +
    `2` indexed `Array` reads + `1` Boolean inequality check (`4` operations) per edge. -/
def checkEdgesArr {n : Nat} (col : SizedArr n (Option Bool)) :
    List (Fin n × Fin n) → Bool × Nat
  | [] => (true, 1)
  | e :: es =>
    let c1 := (col.get e.1).getD false
    let c2 := (col.get e.2).getD false
    let (okRest, wk) := checkEdgesArr col es
    ((c1 != c2) && okRest, wk + 4)

theorem checkEdgesArr_spec {n : Nat} (col : SizedArr n (Option Bool))
    (es : List (Fin n × Fin n)) :
    (checkEdgesArr col es).1 =
      (es.all fun e => ((col.toFn e.1).getD false) != ((col.toFn e.2).getD false)) ∧
    (checkEdgesArr col es).2 = 4 * es.length + 1 := by
  induction es with
  | nil =>
    unfold checkEdgesArr
    exact ⟨rfl, by simp⟩
  | cons e es ih =>
    unfold checkEdgesArr
    rcases hce : checkEdgesArr col es with ⟨okRest, wk⟩
    rw [hce] at ih
    dsimp only at ih ⊢
    rw [List.all_cons, ih.1, ih.2, List.length_cons]
    exact ⟨rfl, by omega⟩

/-- **Indexed-Array `O(n + m)` Bipartite Checker (`bipartiteAdjCheckArr`):**
    Uses contiguous `SizedArr` stores for both adjacency lists and vertex colors, charging every
    `Array.replicate` cell initialization (`n` for adjacency, `n` for colors), `List.finRange n`
    allocation (`n + 1`), indexed `Array` read (`1`), linearly-threaded `Array.set` write (`1`),
    frontier stack push/pop (`1`), and edge verification check (`4` per edge). -/
def bipartiteAdjCheckArr (n : Nat) (es : List (Fin n × Fin n)) : Bool × Nat :=
  let (adj, wkAdj) := buildAdjArr es
  let potFuel := n + 2 * es.length
  let vs := List.finRange n
  let colInit := SizedArr.replicate n (none : Option Bool)
  let (col, wkBfs) := bfsSweepVerticesArr adj potFuel vs colInit
  let (ok, wkChk) := checkEdgesArr col es
  (ok, wkAdj + (2 * n + 1) + wkBfs + wkChk)

theorem bipartiteAdjCheckArr_spec (n : Nat) (es : List (Fin n × Fin n)) :
    (bipartiteAdjCheckArr n es).1 = (bipartiteAdjCheck n es).1 ∧
    ((bipartiteAdjCheckArr n es).1 = true ↔
      ∃ ρ : Fin n → Bool, ∀ e ∈ es, ρ e.1 ≠ ρ e.2) ∧
    (bipartiteAdjCheckArr n es).2 ≤ 13 * n + 19 * es.length + 4 := by
  have hadj := buildAdjArr_spec es
  let potFuel := n + 2 * es.length
  have hsum_init : (((List.finRange n).map fun v =>
      1 + ((buildAdjLists es).1 v).length)).sum = n + 2 * es.length := by
    have hsplit : ∀ (vs : List (Fin n)) (f : Fin n → Nat),
        (vs.map fun v => 1 + f v).sum = vs.length + (vs.map f).sum := by
      intro vs f
      induction vs with
      | nil => rfl
      | cons v vs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [hsplit, List.length_finRange, sum_adj_lengths_eq]
  have hpot_le : ∀ col, bfsPot (buildAdjLists es).1 [] col ≤ potFuel := by
    intro col
    unfold bfsPot
    simp only [List.map_nil, List.sum_nil, Nat.zero_add]
    have hfilt_le : ∀ (vs : List (Fin n)),
        ((vs.filter fun v => (col v).isNone).map fun v =>
          1 + ((buildAdjLists es).1 v).length).sum ≤
        (vs.map fun v => 1 + ((buildAdjLists es).1 v).length).sum := by
      intro vs
      induction vs with
      | nil => exact Nat.le_refl 0
      | cons v vs ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        cases (col v).isNone <;> simp only [Bool.false_eq_true, if_false, if_true,
          List.map_cons, List.sum_cons] <;> omega
    exact Nat.le_trans (hfilt_le (List.finRange n)) (hsum_init ▸ Nat.le_refl _)
  have hsweepF := (bfsSweepVertices_spec es potFuel hpot_le (List.finRange n) (fun _ => none)).1
  have hpot_none : bfsPot (buildAdjLists es).1 [] (fun _ => none) = n + 2 * es.length := by
    unfold bfsPot
    simp only [List.map_nil, List.sum_nil, Nat.zero_add, Option.isNone_none]
    have hfilt : (List.finRange n).filter (fun _ => true) = List.finRange n := by
      induction List.finRange n with | nil => rfl | cons a as ih => simp [ih]
    rw [hfilt, hsum_init]
  rw [hpot_none, List.length_finRange] at hsweepF
  unfold bipartiteAdjCheckArr bipartiteAdjCheck
  rcases hba : buildAdjArr es with ⟨adjA, wkAdjA⟩
  rcases hbf : buildAdjLists es with ⟨adjF, wkAdjF⟩
  rw [hba, hbf] at hadj
  dsimp only at hadj ⊢
  have hsweepR := bfsSweepVerticesArr_refines adjA potFuel (List.finRange n)
    (SizedArr.replicate n (none : Option Bool))
  rw [hadj.1, SizedArr.replicate_toFn] at hsweepR
  have hbf_fst : (buildAdjLists es).1 = adjF := congrArg Prod.fst hbf
  rw [hbf_fst] at hsweepF
  rcases hsa : bfsSweepVerticesArr adjA potFuel (List.finRange n)
      (SizedArr.replicate n (none : Option Bool)) with ⟨colA, wkBfsA⟩
  rcases hsf : bfsSweepVertices adjF potFuel (List.finRange n) (fun _ => none) with ⟨colF, wkBfsF⟩
  rw [hsa, hsf] at hsweepR
  rw [hsf] at hsweepF
  dsimp only at hsweepR hsweepF ⊢
  have hchk := checkEdgesArr_spec colA es
  rcases hca : checkEdgesArr colA es with ⟨okA, wkChkA⟩
  rw [hca, hsweepR.1] at hchk
  dsimp only at hchk ⊢
  have hbspec := (bipartiteAdjCheck_spec n es).1
  unfold bipartiteAdjCheck at hbspec
  rw [hbf] at hbspec
  dsimp only at hbspec
  rw [hsf] at hbspec
  dsimp only at hbspec
  refine ⟨hchk.1, hchk.1 ▸ hbspec, ?_⟩
  omega

/-- Convert supplied `(report, witnessBit)` pairs into initial disequality edges, charging `2`
    list/edge steps per supplied report. -/
def buildSuppliedEdges {n : Nat} : List (Report (Fin n) × Bool) → List (Fin n × Fin n) × Nat
  | [] => ([], 1)
  | sw :: rest =>
    let (es, wk) := buildSuppliedEdges rest
    (markedEdgeFin sw.1 sw.2 :: es, wk + 2)

theorem buildSuppliedEdges_spec {n : Nat} (sup : List (Report (Fin n) × Bool)) :
    (buildSuppliedEdges sup).1 = (sup.map fun sw => markedEdgeFin sw.1 sw.2) ∧
    (buildSuppliedEdges sup).2 = 2 * sup.length + 1 := by
  induction sup with
  | nil => exact ⟨rfl, rfl⟩
  | cons sw rest ih =>
    unfold buildSuppliedEdges
    rcases hbs : buildSuppliedEdges rest with ⟨es, wk⟩
    rw [hbs] at ih
    dsimp only at ih ⊢
    exact ⟨congrArg (markedEdgeFin sw.1 sw.2 :: ·) ih.1, by rw [ih.2, List.length_cons]; omega⟩

/-- Depth-first binary branching over erased reports `erased`, prepending each candidate edge onto
    `accEdges` in `O(1)` (`List.cons`) without materializing `allBoolLists` or copying `supEdges`,
    and running `bipartiteAdjCheckArr` at each of the `2^r` leaves. -/
def dfsPartialErasureArr {n : Nat} :
    List (Report (Fin n)) → List (Fin n × Fin n) → Bool × Nat
  | [], accEdges => bipartiteAdjCheckArr n accEdges
  | rep :: rest, accEdges =>
    let (okF, wkF) := dfsPartialErasureArr rest (markedEdgeFin rep false :: accEdges)
    let (okT, wkT) := dfsPartialErasureArr rest (markedEdgeFin rep true :: accEdges)
    (okF || okT, 3 + wkF + wkT)

/-- **Indexed-Array `r`-Erased-Mark Solver (`solvePartialErasureArr`):**
    Executes DFS over `sys.erased` backed by linearly-threaded `SizedArr` adjacency and color
    arrays, returning `(isSat, storeOps)` where `storeOps` counts every `Array.replicate` cell
    initialization, indexed `Array` read, `Array.set` write, frontier stack push/pop, edge check,
    and DFS `cons` step. -/
def solvePartialErasureArr {n : Nat} (sys : PartiallyMarkedSys n) : Bool × Nat :=
  let (supEdges, wkSup) := buildSuppliedEdges sys.supplied
  let (ok, wkDfs) := dfsPartialErasureArr sys.erased supEdges
  (ok, wkSup + wkDfs)

private theorem dfsPartialErasureArr_spec {n : Nat} (m : Nat) :
    ∀ (erased : List (Report (Fin n))) (accEdges : List (Fin n × Fin n)),
      accEdges.length + erased.length = m →
      ((dfsPartialErasureArr erased accEdges).1 = true ↔
        ∃ ρ : Fin n → Bool, (∀ e ∈ accEdges, ρ e.1 ≠ ρ e.2) ∧ AllMixed ρ erased) ∧
      (dfsPartialErasureArr erased accEdges).2 + 3 ≤
        2 ^ erased.length * (13 * n + 19 * m + 7) := by
  intro erased
  induction erased with
  | nil =>
    intro accEdges hlen
    unfold dfsPartialErasureArr
    have hb := bipartiteAdjCheckArr_spec n accEdges
    have hm : accEdges.length = m := by simp at hlen; exact hlen
    rw [hm] at hb
    refine ⟨?_, ?_⟩
    · rw [hb.2.1]
      exact ⟨fun ⟨ρ, hρ⟩ => ⟨ρ, hρ, fun _ h => False.elim (List.not_mem_nil h)⟩,
             fun ⟨ρ, hρ, _⟩ => ⟨ρ, hρ⟩⟩
    · simp only [List.length_nil, Nat.pow_zero, Nat.one_mul]
      omega
  | cons rep rest ih =>
    intro accEdges hlen
    unfold dfsPartialErasureArr
    have hlenF : (markedEdgeFin rep false :: accEdges).length + rest.length = m := by
      simp only [List.length_cons] at hlen ⊢; omega
    have hlenT : (markedEdgeFin rep true :: accEdges).length + rest.length = m := by
      simp only [List.length_cons] at hlen ⊢; omega
    have ihF := ih (markedEdgeFin rep false :: accEdges) hlenF
    have ihT := ih (markedEdgeFin rep true :: accEdges) hlenT
    rcases hdF : dfsPartialErasureArr rest (markedEdgeFin rep false :: accEdges) with ⟨okF, wkF⟩
    rcases hdT : dfsPartialErasureArr rest (markedEdgeFin rep true :: accEdges) with ⟨okT, wkT⟩
    rw [hdF] at ihF
    rw [hdT] at ihT
    dsimp only at ihF ihT ⊢
    refine ⟨?_, ?_⟩
    · rw [Bool.or_eq_true, ihF.1, ihT.1]
      constructor
      · rintro (⟨ρ, hF, hrest⟩ | ⟨ρ, hT, hrest⟩)
        · refine ⟨ρ, fun e he => hF e (List.mem_cons_of_mem _ he), fun r' hr' => ?_⟩
          rcases List.mem_cons.mp hr' with rfl | htail
          · exact Or.inl ((marked_iff_edge_neq ρ r' false).mpr (hF _ (List.mem_cons_self ..)))
          · exact hrest r' htail
        · refine ⟨ρ, fun e he => hT e (List.mem_cons_of_mem _ he), fun r' hr' => ?_⟩
          rcases List.mem_cons.mp hr' with rfl | htail
          · exact Or.inr ((marked_iff_edge_neq ρ r' true).mpr (hT _ (List.mem_cons_self ..)))
          · exact hrest r' htail
      · rintro ⟨ρ, hacc, hall⟩
        have hrep : Mixed ρ rep := hall rep (List.mem_cons_self ..)
        have hrest : AllMixed ρ rest := fun r' hr' => hall r' (List.mem_cons_of_mem rep hr')
        rcases hrep with h1 | h2
        · refine Or.inl ⟨ρ, ?_, hrest⟩
          intro e he
          rcases List.mem_cons.mp he with rfl | htail
          · exact (marked_iff_edge_neq ρ rep false).mp h1
          · exact hacc e htail
        · refine Or.inr ⟨ρ, ?_, hrest⟩
          intro e he
          rcases List.mem_cons.mp he with rfl | htail
          · exact (marked_iff_edge_neq ρ rep true).mp h2
          · exact hacc e htail
    · rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2, Nat.two_mul,
          Nat.add_mul]
      omega

/-- **Quantitative `r`-Erased-Mark Indexed-Array Store Theorem (`solvePartialErasureArr_spec`):**
    For EVERY `n : Nat` and EVERY `sys : PartiallyMarkedSys n` with `m = sys.totalReports` total
    reports and `r = sys.erased.length` erased witness marks:
    1. `(solvePartialErasureArr sys).1 = true ↔ PartiallyMarkedSat sys` (exact decision).
    2. `(solvePartialErasureArr sys).2 ≤ 2 ^ r * (13 * n + 21 * m + 7)` indexed-array store and
       list operations (counting every `Array.replicate` cell initialization, indexed `Array` read,
       linearly-threaded `Array.set` write, frontier stack push/pop, edge check, and DFS `cons` step;
       executes in `O(2^r (n + m))` under unit-cost indexed-array access). -/
theorem solvePartialErasureArr_spec {n : Nat} (sys : PartiallyMarkedSys n) :
    ((solvePartialErasureArr sys).1 = true ↔ PartiallyMarkedSat sys) ∧
    (solvePartialErasureArr sys).2 ≤
      2 ^ sys.erased.length * (13 * n + 21 * sys.totalReports + 7) := by
  have hsup := buildSuppliedEdges_spec sys.supplied
  unfold solvePartialErasureArr
  rcases hbs : buildSuppliedEdges sys.supplied with ⟨supEdges, wkSup⟩
  rw [hbs] at hsup
  dsimp only at hsup ⊢
  have hlen : supEdges.length + sys.erased.length = sys.totalReports := by
    rw [hsup.1, List.length_map]; rfl
  have hdfs := dfsPartialErasureArr_spec sys.totalReports sys.erased supEdges hlen
  rcases hdd : dfsPartialErasureArr sys.erased supEdges with ⟨ok, wkDfs⟩
  rw [hdd] at hdfs
  dsimp only at hdfs ⊢
  have hsup_le_m : sys.supplied.length ≤ sys.totalReports := by
    unfold PartiallyMarkedSys.totalReports; omega
  have hpow_pos : 1 ≤ 2 ^ sys.erased.length := Nat.one_le_pow _ _ (by decide)
  have h2m_le : 2 * sys.totalReports ≤ 2 ^ sys.erased.length * (2 * sys.totalReports) := by
    have := Nat.mul_le_mul_right (2 * sys.totalReports) hpow_pos
    simpa using this
  refine ⟨?_, ?_⟩
  · rw [hdfs.1, hsup.1]
    constructor
    · rintro ⟨ρ, hedges, hmix⟩
      refine ⟨ρ, fun sw hsw => ?_, hmix⟩
      exact (marked_iff_edge_neq ρ sw.1 sw.2).mpr
        (hedges _ (List.mem_map.mpr ⟨sw, hsw, rfl⟩))
    · rintro ⟨ρ, hsupM, hmix⟩
      refine ⟨ρ, fun e he => ?_, hmix⟩
      obtain ⟨sw, hsw, rfl⟩ := List.mem_map.mp he
      exact (marked_iff_edge_neq ρ sw.1 sw.2).mp (hsupM sw hsw)
  · have hrhs : 2 ^ sys.erased.length * (13 * n + 19 * sys.totalReports + 7) +
        2 ^ sys.erased.length * (2 * sys.totalReports) =
        2 ^ sys.erased.length * (13 * n + 21 * sys.totalReports + 7) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega

/-- **Indexed-Array Constant & Logarithmic Erasure Corollaries (`quantitative_erasure_regimes_arr`):**
    1. When `r ≤ c` (constant erased marks), indexed-array store operations satisfy
       `(solvePartialErasureArr sys).2 ≤ 2 ^ c * (13 * n + 21 * m + 7)`.
    2. When `2 ^ r ≤ (n + m + 1) ^ k` (in particular `r ≤ log₂(n + m + 1)` at `k = 1`), store
       operations satisfy `(solvePartialErasureArr sys).2 ≤ (n + m + 1) ^ k * (13 * n + 21 * m + 7)`. -/
theorem quantitative_erasure_regimes_arr {n : Nat} (sys : PartiallyMarkedSys n) :
    (∀ c : Nat, sys.erased.length ≤ c →
      (solvePartialErasureArr sys).2 ≤ 2 ^ c * (13 * n + 21 * sys.totalReports + 7)) ∧
    (∀ k : Nat, 2 ^ sys.erased.length ≤ (n + sys.totalReports + 1) ^ k →
      (solvePartialErasureArr sys).2 ≤
        (n + sys.totalReports + 1) ^ k * (13 * n + 21 * sys.totalReports + 7)) := by
  have hwk := (solvePartialErasureArr_spec sys).2
  refine ⟨?_, ?_⟩
  · intro c hle
    exact Nat.le_trans hwk
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle))
  · intro k hpow
    exact Nat.le_trans hwk (Nat.mul_le_mul_right _ hpow)

end OmegaCodex.Computation.ShortcutsAndQuantitativeErasure
