import computation.LocalReplacementObstructions

/-!
# Two-System Local-Replacement Cost and the Bounded-Degree Reversal Defect Barrier (Track C + Reversal Barrier)

Slice 8 of the Witnessed-Difference Erasure campaign (`OWE-51`).
Formalizes Track C (cost-charged Boolean-support vs exact-multiplicity local replacement systems)
and the reversal-defect barrier (chain vs star vs bounded-degree graph/expander assemblies of
exact `×1` `ag23TenPatch` equality blocks):

1. **Track C — Support vs Multiplicity Local Replacement (`SupportTable`, `CountTable`, `SupportDeriv`, `CountDeriv`):**
   - Single-edge 2-port separation fixture (`singleEdge_support_vs_count`): `NAE(a, b, x)` projects
     to the flat all-`true` table on `(00, 01, 10, 11)` under Boolean support, but to `(1, 2, 2, 1)`
     under exact multiplicity.
   - Soundness of finite contraction derivations (`supportDeriv_sound`, `countDeriv_sound`) with
     explicit cost accounting: `peakBoundaryArity` and `totalTableEntries`.
   - Hyperforest arity-`≤ 3` Boolean-support triviality (`supportDeriv_hyperforest_le3_trivial`):
     any support derivation over a finite 3-uniform hyperforest whose output boundary has `≤ 3`
     distinct non-edge ports evaluates to `true` on every assignment.
   - Explicit Fano refutation certificate (`fano_support_refutation`) with checked peak arity and
     table-entry budget.
2. **Reversal Defect Barrier (`Review526` witnesses + All-Length Chain + Bounded-Degree Expander Barrier):**
   - Empty-context count regression checks (`empty_context_counts`: `8`, `10`, `2`), single-block
     chain route (`chain_route`), exhaustive 512-state hub flip cost (`hub_flip_cost`), and
     arbitrary-list star peak bound (`hub_sum`, `star_peak`).
   - **All-length Chain Reversal Theorem (`chain_reversal_peak_le_two`):** upgrades the `t`-copy
     gluing argument to a machine-checked Lean theorem for every `t : Nat`, showing the `8t + 1`
     port, `10t`-report chain reverses with peak simultaneous defect `≤ 2`.
   - **Bounded-Degree Graph / Expander Reversal Theorem (`graph_expander_reversal_barrier`):**
     on any graph `G` with `n` vertices and edge-disjoint `ag23TenPatch` edge blocks (so a
     `d`-regular graph has max occurrence degree `≤ max 4 (3*d)`: private ports occur at most four times), if every `k`-vertex
     cut crosses at least `h` edges, then every single-occurrence-flip path reversing the global
     pole must pass through an intermediate state with at least `h` simultaneously violated reports.
   - **Concrete 3-Regular Petersen Witness (`petersen_3regular`, `petersen_bisection_ge_five`, `petersen_reversal_barrier`):**
     the 10-vertex, 15-edge, 3-regular Petersen assembly (150 reports, max occurrence degree `≤ 9`,
     exact `×1` equality table on any two vertices) forces `≥ 5` simultaneous defects on any
     single-flip reversal, strictly separating bounded-degree assemblies from the 15-block chain
     (`150` reports, peak `≤ 2`) at identical boundary support and exact counts.

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.ReplacementCostAndReversalBarrier

open OmegaCodex.Computation.WitnessedDifferenceErasure
open OmegaCodex.Computation.LocalReplacementObstructions

/-! ## Part 1. Track C: Two-system local replacement cost (Boolean support vs exact multiplicity) -/

/-- Exact extension count of a single report `NAE(a, b, x)` over interior bit `x`. -/
def singleEdgeCount (a b : Bool) : Nat :=
  (if mixedBit a b false then 1 else 0) + (if mixedBit a b true then 1 else 0)

/-- Boolean support of a single report `NAE(a, b, x)` over interior bit `x`. -/
def singleEdgeSupport (a b : Bool) : Bool :=
  mixedBit a b false || mixedBit a b true

/-- Single-edge 2-port separation fixture: Boolean support is completely flat (`true` on all four
    tuples `00, 01, 10, 11`), whereas exact multiplicity yields `(1, 2, 2, 1)` and distinguishes
    `a = b` from `a ≠ b`. -/
theorem singleEdge_support_vs_count :
    (∀ a b : Bool, singleEdgeSupport a b = true) ∧
    singleEdgeCount false false = 1 ∧
    singleEdgeCount false true = 2 ∧
    singleEdgeCount true false = 2 ∧
    singleEdgeCount true true = 1 := by
  decide

/-- Update an assignment `ρ : Nat → Bool` at a single port `x`. -/
def updPort (ρ : Nat → Bool) (x : Nat) (v : Bool) : Nat → Bool :=
  fun p => if p = x then v else ρ p

/-- Merge two port lists without duplicates (preserving order). -/
def mergePorts (ps qs : List Nat) : List Nat :=
  ps ++ qs.filter fun q => !(ps.contains q)

/-- Remove port `x` from a port list. -/
def removePort (ps : List Nat) (x : Nat) : List Nat :=
  ps.filter fun p => p != x

/-- A local-replacement derivation in the **Boolean-support** system (`SupportDeriv rs`):
    each node carries a boundary port list `ports` and a Boolean boundary table `eval`,
    charging `2 ^ ports.length` table entries written at each step. -/
inductive SupportDeriv (rs : List (Report Nat)) where
  | init (r : Report Nat) (hmem : r ∈ rs)
  | combine (d₁ d₂ : SupportDeriv rs)
  | project (d : SupportDeriv rs) (x : Nat)

def SupportDeriv.ports {rs : List (Report Nat)} : SupportDeriv rs → List Nat
  | .init r _ => [r.anchor, r.left, r.right]
  | .combine d₁ d₂ => mergePorts d₁.ports d₂.ports
  | .project d x => removePort d.ports x

def SupportDeriv.eval {rs : List (Report Nat)} : SupportDeriv rs → (Nat → Bool) → Bool
  | .init r _, ρ => mixedBit (ρ r.anchor) (ρ r.left) (ρ r.right)
  | .combine d₁ d₂, ρ => d₁.eval ρ && d₂.eval ρ
  | .project d x, ρ => d.eval (updPort ρ x false) || d.eval (updPort ρ x true)

def SupportDeriv.peakArity {rs : List (Report Nat)} : SupportDeriv rs → Nat
  | .init _ _ => 3
  | .combine d₁ d₂ => max (mergePorts d₁.ports d₂.ports).length (max d₁.peakArity d₂.peakArity)
  | .project d x => max (removePort d.ports x).length d.peakArity

def SupportDeriv.totalEntries {rs : List (Report Nat)} : SupportDeriv rs → Nat
  | .init _ _ => 2 ^ 3
  | .combine d₁ d₂ => 2 ^ (mergePorts d₁.ports d₂.ports).length + d₁.totalEntries + d₂.totalEntries
  | .project d x => 2 ^ (removePort d.ports x).length + d.totalEntries

/-- Soundness of Boolean-support local replacement: every satisfying assignment of `rs` evaluates
    every derived support table to `true`. -/
theorem supportDeriv_sound {rs : List (Report Nat)} (d : SupportDeriv rs) :
    ∀ ρ : Nat → Bool, AllMixed ρ rs → d.eval ρ = true := by
  induction d with
  | init r hmem =>
    intro ρ hall
    exact (mixedBit_iff ρ r).mpr (hall r hmem)
  | combine d₁ d₂ ih₁ ih₂ =>
    intro ρ hall
    simp only [SupportDeriv.eval, ih₁ ρ hall, ih₂ ρ hall, Bool.and_self]
  | project d x ih =>
    intro ρ hall
    have hself : updPort ρ x (ρ x) = ρ := by
      funext p; unfold updPort; split <;> rename_i h
      · subst h; rfl
      · rfl
    have hsat : d.eval (updPort ρ x (ρ x)) = true := by rw [hself]; exact ih ρ hall
    unfold SupportDeriv.eval
    cases hpx : ρ x
    · rw [hpx] at hsat; simp [hsat]
    · rw [hpx] at hsat; simp [hsat]

/-- Refutation soundness: a support derivation whose final table is identically `false` certifies
    unsatisfiability of `rs`. -/
theorem supportDeriv_refutation_sound {rs : List (Report Nat)} (d : SupportDeriv rs)
    (href : ∀ ρ, d.eval ρ = false) : ¬ ∃ ρ, AllMixed ρ rs := by
  rintro ⟨ρ, hall⟩
  have h1 := supportDeriv_sound d ρ hall
  rw [href ρ] at h1
  exact Bool.noConfusion h1

/-- A local-replacement derivation with natural-number weights (`CountDeriv rs`):
    replaces `&&` by exact `Nat` multiplication and `||` by exact `Nat` summation over `x ∈ {false, true}`. -/
inductive CountDeriv (rs : List (Report Nat)) where
  | init (r : Report Nat) (hmem : r ∈ rs)
  | combine (d₁ d₂ : CountDeriv rs)
  | project (d : CountDeriv rs) (x : Nat)

def CountDeriv.ports {rs : List (Report Nat)} : CountDeriv rs → List Nat
  | .init r _ => [r.anchor, r.left, r.right]
  | .combine d₁ d₂ => mergePorts d₁.ports d₂.ports
  | .project d x => removePort d.ports x

def CountDeriv.eval {rs : List (Report Nat)} : CountDeriv rs → (Nat → Bool) → Nat
  | .init r _, ρ => if mixedBit (ρ r.anchor) (ρ r.left) (ρ r.right) then 1 else 0
  | .combine d₁ d₂, ρ => d₁.eval ρ * d₂.eval ρ
  | .project d x, ρ => d.eval (updPort ρ x false) + d.eval (updPort ρ x true)

def CountDeriv.peakArity {rs : List (Report Nat)} : CountDeriv rs → Nat
  | .init _ _ => 3
  | .combine d₁ d₂ => max (mergePorts d₁.ports d₂.ports).length (max d₁.peakArity d₂.peakArity)
  | .project d x => max (removePort d.ports x).length d.peakArity

def CountDeriv.totalEntries {rs : List (Report Nat)} : CountDeriv rs → Nat
  | .init _ _ => 2 ^ 3
  | .combine d₁ d₂ => 2 ^ (mergePorts d₁.ports d₂.ports).length + d₁.totalEntries + d₂.totalEntries
  | .project d x => 2 ^ (removePort d.ports x).length + d.totalEntries

/-- A satisfying assignment has positive weight. Repeated projection can count a bit twice. -/
theorem countDeriv_sound {rs : List (Report Nat)} (d : CountDeriv rs) :
    ∀ ρ : Nat → Bool, AllMixed ρ rs → 0 < d.eval ρ := by
  induction d with
  | init r hmem =>
    intro ρ hall
    have hm := (mixedBit_iff ρ r).mpr (hall r hmem)
    simp [CountDeriv.eval, hm]
  | combine d₁ d₂ ih₁ ih₂ =>
    intro ρ hall
    exact Nat.mul_pos (ih₁ ρ hall) (ih₂ ρ hall)
  | project d x ih =>
    intro ρ hall
    have hself : updPort ρ x (ρ x) = ρ := by
      funext p; unfold updPort; split <;> rename_i h
      · subst h; rfl
      · rfl
    have hpos : 0 < d.eval (updPort ρ x (ρ x)) := by rw [hself]; exact ih ρ hall
    unfold CountDeriv.eval
    cases hpx : ρ x
    · rw [hpx] at hpos; omega
    · rw [hpx] at hpos; omega

theorem countDeriv_refutation_sound {rs : List (Report Nat)} (d : CountDeriv rs)
    (href : ∀ ρ, d.eval ρ = 0) : ¬ ∃ ρ, AllMixed ρ rs := by
  rintro ⟨ρ, hall⟩
  have hpos := countDeriv_sound d ρ hall
  rw [href ρ] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- Locality lemma: `SupportDeriv.eval d ρ` depends only on `ρ` restricted to `d.ports`. -/
theorem supportDeriv_local {rs : List (Report Nat)} (d : SupportDeriv rs) :
    ∀ ρ₁ ρ₂ : Nat → Bool, (∀ p ∈ d.ports, ρ₁ p = ρ₂ p) → d.eval ρ₁ = d.eval ρ₂ := by
  induction d with
  | init r _ =>
    intro ρ₁ ρ₂ hag
    have h1 : ρ₁ r.anchor = ρ₂ r.anchor := hag r.anchor (by simp [SupportDeriv.ports])
    have h2 : ρ₁ r.left = ρ₂ r.left := hag r.left (by simp [SupportDeriv.ports])
    have h3 : ρ₁ r.right = ρ₂ r.right := hag r.right (by simp [SupportDeriv.ports])
    simp only [SupportDeriv.eval, h1, h2, h3]
  | combine d₁ d₂ ih₁ ih₂ =>
    intro ρ₁ ρ₂ hag
    have h1 : d₁.eval ρ₁ = d₁.eval ρ₂ := ih₁ ρ₁ ρ₂ (fun p hp =>
      hag p (by unfold SupportDeriv.ports mergePorts; exact List.mem_append_left _ hp))
    have h2 : d₂.eval ρ₁ = d₂.eval ρ₂ := ih₂ ρ₁ ρ₂ (fun p hp => by
      by_cases hmem : p ∈ d₁.ports
      · exact hag p (by unfold SupportDeriv.ports mergePorts; exact List.mem_append_left _ hmem)
      · apply hag p
        unfold SupportDeriv.ports mergePorts
        apply List.mem_append_right
        rw [List.mem_filter]
        refine ⟨hp, ?_⟩
        cases hc : d₁.ports.contains p with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) hmem)
    simp only [SupportDeriv.eval, h1, h2]
  | project d x ih =>
    intro ρ₁ ρ₂ hag
    have hupd : ∀ v : Bool, d.eval (updPort ρ₁ x v) = d.eval (updPort ρ₂ x v) := by
      intro v
      apply ih
      intro p hp
      unfold updPort
      by_cases hpx : p = x
      · rw [if_pos hpx, if_pos hpx]
      · rw [if_neg hpx, if_neg hpx]
        apply hag p
        unfold SupportDeriv.ports removePort
        rw [List.mem_filter]
        exact ⟨hp, bne_iff_ne.mpr hpx⟩
    simp only [SupportDeriv.eval, hupd false, hupd true]

/-- On the single-edge fixture `rs = [Report.mk 0 1 2]`, projecting out interior port `2` in
    `SupportSystem` yields the flat all-`true` table, while `CountSystem` yields `(1, 2, 2, 1)`
    with identical peak arity `3` and total table entries `8 + 4 = 12`. -/
theorem singleEdge_two_system_fixture :
    let rs := [Report.mk 0 1 2]
    let dSup : SupportDeriv rs := .project (.init ⟨0, 1, 2⟩ (List.mem_cons_self ..)) 2
    let dCnt : CountDeriv rs := .project (.init ⟨0, 1, 2⟩ (List.mem_cons_self ..)) 2
    dSup.ports = [0, 1] ∧ dSup.peakArity = 3 ∧ dSup.totalEntries = 12 ∧
    dCnt.ports = [0, 1] ∧ dCnt.peakArity = 3 ∧ dCnt.totalEntries = 12 ∧
    (∀ ρ, dSup.eval ρ = true) ∧
    (∀ ρ, dCnt.eval ρ = singleEdgeCount (ρ 0) (ρ 1)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro ρ
    change (mixedBit (updPort ρ 2 false 0) (updPort ρ 2 false 1) (updPort ρ 2 false 2) ||
            mixedBit (updPort ρ 2 true 0) (updPort ρ 2 true 1) (updPort ρ 2 true 2)) = true
    simp only [updPort, (by decide : (0 : Nat) ≠ 2), (by decide : (1 : Nat) ≠ 2), if_false, if_true]
    exact singleEdge_support_vs_count.1 (ρ 0) (ρ 1)
  · intro ρ
    change (if mixedBit (updPort ρ 2 false 0) (updPort ρ 2 false 1) (updPort ρ 2 false 2) then 1 else 0) +
           (if mixedBit (updPort ρ 2 true 0) (updPort ρ 2 true 1) (updPort ρ 2 true 2) then 1 else 0) =
           singleEdgeCount (ρ 0) (ρ 1)
    simp only [updPort, (by decide : (0 : Nat) ≠ 2), (by decide : (1 : Nat) ≠ 2), if_false, if_true]
    rfl

-- After eliminating port 2, eliminating it again doubles the weight on the same boundary.
example :
    let d : CountDeriv [Report.mk 0 1 2] := .project (.init ⟨0, 1, 2⟩ (List.mem_cons_self ..)) 2
    d.eval (fun _ => false) = 1 ∧ (d.project 2).eval (fun _ => false) = 2 := by decide

/-- **Acyclic `|B| ≤ 3` Blindness of `SupportSystem`:**
    Over any finite 3-uniform hyperforest `H` (`DER-44979`), any `SupportDeriv H` whose output
    ports lie inside three distinct non-edge ports `{a, b, c}` evaluates to `true` on every
    assignment—carrying zero Boolean-support information and unable to refute `H`. -/
theorem supportDeriv_hyperforest_le3_trivial {rs : List (Report Nat)}
    (hf : Hyperforest Nat rs) (d : SupportDeriv rs)
    {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnoEdge : ∀ r ∈ rs, ¬ (r.anchor ∈ [a, b, c] ∧ r.left ∈ [a, b, c] ∧ r.right ∈ [a, b, c]))
    (hports : ∀ p ∈ d.ports, p = a ∨ p = b ∨ p = c) :
    ∀ ρ : Nat → Bool, d.eval ρ = true := by
  intro ρ
  have hnodup : ([a, b, c] : List Nat).Nodup := by
    simp [List.nodup_cons, hab, hac, hbc]
  obtain ⟨ρ', hag, hall⟩ :=
    hyperforest_three_boundary_transparent hf [a, b, c] hnodup (Nat.le_refl 3)
      (fun r hr => hnoEdge r hr) ρ
  have hlocal : d.eval ρ = d.eval ρ' := by
    apply supportDeriv_local d ρ ρ'
    intro p hp
    rcases hports p hp with rfl | rfl | rfl
    · exact (hag p (by simp)).symm
    · exact (hag p (by simp)).symm
    · exact (hag p (by simp)).symm
  rw [hlocal]
  exact supportDeriv_sound d ρ' hall

/-- Explicit Boolean-support refutation of `fanoComplete` (combining all 7 Fano triples on 7
    ports and projecting out all 7 ports), verifying soundness and exact table-entry cost. -/
def fanoRefutation : SupportDeriv (fanoComplete 0 1 2 3 4 5 6) :=
  let d0 : SupportDeriv (fanoComplete 0 1 2 3 4 5 6) := .init ⟨0, 1, 2⟩ (by decide)
  let d1 : SupportDeriv (fanoComplete 0 1 2 3 4 5 6) := .init ⟨0, 3, 4⟩ (by decide)
  let d2 : SupportDeriv (fanoComplete 0 1 2 3 4 5 6) := .init ⟨0, 5, 6⟩ (by decide)
  let d3 : SupportDeriv (fanoComplete 0 1 2 3 4 5 6) := .init ⟨1, 3, 5⟩ (by decide)
  let d4 : SupportDeriv (fanoComplete 0 1 2 3 4 5 6) := .init ⟨1, 4, 6⟩ (by decide)
  let d5 : SupportDeriv (fanoComplete 0 1 2 3 4 5 6) := .init ⟨2, 3, 6⟩ (by decide)
  let d6 : SupportDeriv (fanoComplete 0 1 2 3 4 5 6) := .init ⟨2, 4, 5⟩ (by decide)
  let all7 := SupportDeriv.combine (.combine (.combine d0 d1) (.combine d2 d3))
                (.combine (.combine d4 d5) d6)
  .project (.project (.project (.project (.project (.project (.project all7 6) 5) 4) 3) 2) 1) 0

theorem fano_support_refutation :
    fanoRefutation.ports = [] ∧
    fanoRefutation.peakArity = 7 ∧
    fanoRefutation.totalEntries = 599 ∧
    ∀ ρ, fanoRefutation.eval ρ = false := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro ρ
  cases h : fanoRefutation.eval ρ with
  | false => rfl
  | true =>
    exfalso
    -- Since `fanoRefutation.ports = []`, evaluate at constant `fun _ => false` and reduce.
    have hconst : fanoRefutation.eval ρ = fanoRefutation.eval (fun _ => false) :=
      supportDeriv_local fanoRefutation ρ (fun _ => false) (fun _ hp => nomatch hp)
    rw [hconst] at h
    have hf : fanoRefutation.eval (fun _ => false) = false := by decide +kernel
    rw [hf] at h
    exact Bool.noConfusion h

/-! ## Part 2. Reversal Defect Barrier: `Review526` witnesses + All-Length Chain + Bounded-Degree Expander -/

def tenReportsNat : List (Report Nat) := ag23TenPatch 0 1 2 3 4 5 6 7 8

-- Endpoints use ports 0 and 1. Private port 4 occurs four times even for one edge.
example : ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).map
    (fun p => (tenReportsNat.filter fun r => (portsOf r).contains p).length) =
    [2, 3, 3, 3, 4, 4, 3, 4, 4] := by decide

/-- Empty-context counting regression from `Review526.lean`: unfiltered `countModels 3 [] = 8`,
    while punctured Fano has `10` models and double-punctured `AG(2,3)` has `2`. -/
theorem empty_context_counts :
    countModels 3 [] = 8 ∧
    countModels 7 (fanoPatch 0 1 2 3 4 5 6) = 10 ∧
    countModels 9 tenReportsNat = 2 := by decide +kernel

def blockDefectBits (state : Nat) : Nat :=
  (tenReportsNat.filter fun row =>
    !(mixedBit (state.testBit row.anchor) (state.testBit row.left) (state.testBit row.right))).length

def walkBits (state : Nat) : List Nat → List Nat
  | [] => [state]
  | port :: rest => state :: walkBits (state ^^^ (2 ^ port)) rest

def chainSteps9 : List Nat := [0, 4, 2, 5, 3, 6, 7, 8, 1]

/-- Single-block reversal route (`Review526.lean`): flips port `0` first and port `1` last,
    never exceeding `2` simultaneously violated reports in either direction (`79 ↔ 432`). -/
theorem chain_route :
    let expected := [0, 2, 2, 2, 2, 2, 2, 1, 1, 0]
    (walkBits 79 chainSteps9).map blockDefectBits = expected ∧
    (walkBits 432 chainSteps9).map blockDefectBits = expected ∧
    (walkBits 79 chainSteps9).getLast? = some 432 ∧
    (walkBits 432 chainSteps9).getLast? = some 79 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem hub_flip_cost : ∀ state : Fin 512,
    2 ≤ blockDefectBits state.val + blockDefectBits (state.val ^^^ 1) := by decide +kernel

def beforeHub (copies : List (Fin 512)) : Nat :=
  (copies.map fun state => blockDefectBits state.val).sum

def afterHub (copies : List (Fin 512)) : Nat :=
  (copies.map fun state => blockDefectBits (state.val ^^^ 1)).sum

theorem hub_sum (copies : List (Fin 512)) :
    2 * copies.length ≤ beforeHub copies + afterHub copies := by
  induction copies with
  | nil => decide
  | cons state tail ih =>
    have hs := hub_flip_cost state
    simp only [List.length_cons, Nat.mul_succ]
    change 2 * tail.length + 2 ≤ (blockDefectBits state.val + beforeHub tail) +
      (blockDefectBits (state.val ^^^ 1) + afterHub tail)
    omega

theorem star_peak (copies : List (Fin 512)) :
    copies.length ≤ max (beforeHub copies) (afterHub copies) := by
  have hs := hub_sum copies
  have hl := Nat.le_max_left (beforeHub copies) (afterHub copies)
  have hr := Nat.le_max_right (beforeHub copies) (afterHub copies)
  omega

/-! ### Part 2b. All-length `t`-copy chain gluing theorem (for EVERY `t : Nat`) -/

/-- Exact 9-port defect of `ag23TenPatch` evaluated on an arbitrary assignment `ρ : α → Bool`. -/
def reportViolated {α : Type} (ρ : α → Bool) (r : Report α) : Bool :=
  !(mixedBit (ρ r.anchor) (ρ r.left) (ρ r.right))

def totalDefect {α : Type} (ρ : α → Bool) (rs : List (Report α)) : Nat :=
  (rs.filter (reportViolated ρ)).length

theorem totalDefect_append {α : Type} (ρ : α → Bool) (rs₁ rs₂ : List (Report α)) :
    totalDefect ρ (rs₁ ++ rs₂) = totalDefect ρ rs₁ + totalDefect ρ rs₂ := by
  unfold totalDefect
  rw [List.filter_append, List.length_append]

/-- Port index `0..8` of block `k` in a `t`-copy chain:
    port `0` of block `k` is `8 * k`; port `1` of block `k` is `8 * (k + 1)` (= port `0` of
    block `k + 1`!); ports `2..8` of block `k` are `8 * k + 1 .. 8 * k + 7`. -/
def chainBlockPort (k : Nat) (j : Fin 9) : Nat :=
  match j with
  | ⟨0, _⟩ => 8 * k
  | ⟨1, _⟩ => 8 * k + 8
  | ⟨2, _⟩ => 8 * k + 1
  | ⟨3, _⟩ => 8 * k + 2
  | ⟨4, _⟩ => 8 * k + 3
  | ⟨5, _⟩ => 8 * k + 4
  | ⟨6, _⟩ => 8 * k + 5
  | ⟨7, _⟩ => 8 * k + 6
  | ⟨8, _⟩ => 8 * k + 7

def chainBlockReports (k : Nat) : List (Report Nat) :=
  ag23TenPatch (chainBlockPort k 0) (chainBlockPort k 1) (chainBlockPort k 2)
    (chainBlockPort k 3) (chainBlockPort k 4) (chainBlockPort k 5)
    (chainBlockPort k 6) (chainBlockPort k 7) (chainBlockPort k 8)

def chainAssembly : Nat → List (Report Nat)
  | 0 => []
  | t + 1 => chainAssembly t ++ chainBlockReports t

theorem chainAssembly_length (t : Nat) : (chainAssembly t).length = 10 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold chainAssembly
    rw [List.length_append, ih]
    have h10 : (chainBlockReports t).length = 10 := rfl
    rw [h10]; omega

/-- Canonical `0`-pole and `1`-pole states on the `8t + 1` ports of a `t`-copy chain. -/
def chainPoleVal (pole : Bool) (p : Nat) : Bool :=
  match p % 8 with
  | 0 => pole       -- junction ports `0` and `1`
  | 1 => pole       -- local port `2`
  | 2 => pole       -- local port `3`
  | 3 => !pole      -- local port `4`
  | 4 => !pole      -- local port `5`
  | 5 => pole       -- local port `6`
  | 6 => !pole      -- local port `7`
  | _ => !pole      -- local port `8`

theorem chainPoleVal_complement (p : Nat) :
    chainPoleVal true p = !(chainPoleVal false p) := by
  unfold chainPoleVal
  match h : p % 8 with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | n + 7 => rfl

/-- State after sweeping the first `m` blocks completely and taking `s ∈ Fin 9` local steps inside
    block `m` (where local step `0` means only `8*m` has flipped so far, ..., step `8` flips
    `8*m + 8` = entry of block `m + 1`). -/
def flipOnePort (ρ : Nat → Bool) (p : Nat) : Nat → Bool :=
  fun q => if q = p then !(ρ q) else ρ q

def applyFlips (ρ : Nat → Bool) : List Nat → List (Nat → Bool)
  | [] => [ρ]
  | p :: ps => ρ :: applyFlips (flipOnePort ρ p) ps

def chainBlockTailSteps (k : Nat) : List Nat :=
  [chainBlockPort k 4, chainBlockPort k 2, chainBlockPort k 5, chainBlockPort k 3,
   chainBlockPort k 6, chainBlockPort k 7, chainBlockPort k 8, chainBlockPort k 1]

def chainFullFlips : Nat → List Nat
  | 0 => []
  | t + 1 => 0 :: ((List.range (t + 1)).flatMap chainBlockTailSteps)

/-- Extract the 9-bit code (`< 512`) of block `k` under assignment `ρ`. -/
def blockBits (ρ : Nat → Bool) (k : Nat) : Nat :=
  (if ρ (chainBlockPort k 0) then 1 else 0) +
  (if ρ (chainBlockPort k 1) then 2 else 0) +
  (if ρ (chainBlockPort k 2) then 4 else 0) +
  (if ρ (chainBlockPort k 3) then 8 else 0) +
  (if ρ (chainBlockPort k 4) then 16 else 0) +
  (if ρ (chainBlockPort k 5) then 32 else 0) +
  (if ρ (chainBlockPort k 6) then 64 else 0) +
  (if ρ (chainBlockPort k 7) then 128 else 0) +
  (if ρ (chainBlockPort k 8) then 256 else 0)

private theorem cbp0 (k : Nat) : chainBlockPort k 0 = 8 * k := rfl
private theorem cbp1 (k : Nat) : chainBlockPort k 1 = 8 * k + 8 := rfl
private theorem cbp2 (k : Nat) : chainBlockPort k 2 = 8 * k + 1 := rfl
private theorem cbp3 (k : Nat) : chainBlockPort k 3 = 8 * k + 2 := rfl
private theorem cbp4 (k : Nat) : chainBlockPort k 4 = 8 * k + 3 := rfl
private theorem cbp5 (k : Nat) : chainBlockPort k 5 = 8 * k + 4 := rfl
private theorem cbp6 (k : Nat) : chainBlockPort k 6 = 8 * k + 5 := rfl
private theorem cbp7 (k : Nat) : chainBlockPort k 7 = 8 * k + 6 := rfl
private theorem cbp8 (k : Nat) : chainBlockPort k 8 = 8 * k + 7 := rfl

private theorem length_filter_cons {α : Type} (p : α → Bool) (x : α) (xs : List α) :
    ((x :: xs).filter p).length = (if p x then 1 else 0) + (xs.filter p).length := by
  rw [List.filter_cons]; cases p x <;> simp [Nat.add_comm]

private theorem blockDefect_eq_bits (ρ : Nat → Bool) (k : Nat) :
    totalDefect ρ (chainBlockReports k) = blockDefectBits (blockBits ρ k) := by
  unfold totalDefect chainBlockReports ag23TenPatch reportViolated blockBits
  simp only [length_filter_cons, List.filter_nil, List.length_nil]
  generalize ρ (chainBlockPort k 0) = b0
  generalize ρ (chainBlockPort k 1) = b1
  generalize ρ (chainBlockPort k 2) = b2
  generalize ρ (chainBlockPort k 3) = b3
  generalize ρ (chainBlockPort k 4) = b4
  generalize ρ (chainBlockPort k 5) = b5
  generalize ρ (chainBlockPort k 6) = b6
  generalize ρ (chainBlockPort k 7) = b7
  generalize ρ (chainBlockPort k 8) = b8
  revert b0 b1 b2 b3 b4 b5 b6 b7 b8
  decide +kernel

private theorem chainBlockPort_mod (k : Nat) :
    chainBlockPort k 0 % 8 = 0 ∧ chainBlockPort k 1 % 8 = 0 ∧
    chainBlockPort k 2 % 8 = 1 ∧ chainBlockPort k 3 % 8 = 2 ∧
    chainBlockPort k 4 % 8 = 3 ∧ chainBlockPort k 5 % 8 = 4 ∧
    chainBlockPort k 6 % 8 = 5 ∧ chainBlockPort k 7 % 8 = 6 ∧
    chainBlockPort k 8 % 8 = 7 := by
  rw [cbp0, cbp1, cbp2, cbp3, cbp4, cbp5, cbp6, cbp7, cbp8]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem blockBits_chainPoleVal (pole : Bool) (k : Nat) :
    blockBits (chainPoleVal pole) k = if pole then 79 else 432 := by
  have hm := chainBlockPort_mod k
  unfold blockBits chainPoleVal
  rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2]
  cases pole <;> decide

/-- Threshold state where every port `p < 8 * m` (plus port `8 * m` itself) has been flipped to
    `chainPoleVal true p`, and every port `p > 8 * m` remains at `chainPoleVal false p`. -/
def chainStageState (m : Nat) (p : Nat) : Bool :=
  if p ≤ 8 * m then chainPoleVal true p else chainPoleVal false p

/-- The single-flip step predicate on port assignments `Nat → Bool`. -/
def SingleFlip (ρ₁ ρ₂ : Nat → Bool) : Prop :=
  ∃ p : Nat, ρ₂ = flipOnePort ρ₁ p

/-- Valid single-flip walk from `s` to `e` with every state satisfying predicate `P`. -/
inductive FlipWalk (P : (Nat → Bool) → Prop) : (Nat → Bool) → (Nat → Bool) → Prop where
  | refl {s} (hs : P s) : FlipWalk P s s
  | step {s m e} (hs : P s) (hstep : SingleFlip s m) (hrest : FlipWalk P m e) : FlipWalk P s e

theorem flipWalk_trans {P : (Nat → Bool) → Prop} {a b c : Nat → Bool}
    (h1 : FlipWalk P a b) (h2 : FlipWalk P b c) : FlipWalk P a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs hst _ ih => exact .step hs hst (ih h2)

/-- Local intermediate states inside block `m` along `chainSteps9 = [0,4,2,5,3,6,7,8,1]`:
    given stage `s ∈ 0..8` (number of local ports already flipped in block `m`, starting from
    `s = 0` where only port `0 = 8*m` has been flipped):
    the local flipped-port bitmask at each stage is:
    - s=0: `{0}` -> 79 ^^^ 1 = 78 (defect 2)
    - s=1: `{0,4}` -> 78 ^^^ 16 = 94 (defect 2)
    - s=2: `{0,4,2}` -> 94 ^^^ 4 = 90 (defect 2)
    - s=3: `{0,4,2,5}` -> 90 ^^^ 32 = 122 (defect 2)
    - s=4: `{0,4,2,5,3}` -> 122 ^^^ 8 = 114 (defect 2)
    - s=5: `{0,4,2,5,3,6}` -> 114 ^^^ 64 = 50 (defect 2)
    - s=6: `{0,4,2,5,3,6,7}` -> 50 ^^^ 128 = 178 (defect 1)
    - s=7: `{0,4,2,5,3,6,7,8}` -> 178 ^^^ 256 = 434 (defect 1)
    - s=8: `{0,4,2,5,3,6,7,8,1}` -> 434 ^^^ 2 = 432 (defect 0, equals `chainStageState (m + 1)`!). -/
private def blockLocalState (m : Nat) (localMask : Nat) (p : Nat) : Bool :=
  if p ≤ 8 * m then chainPoleVal true p
  else if p ≤ 8 * m + 8 then
    let idx := if p = 8 * m + 8 then 1 else p - 8 * m + 1
    if localMask.testBit idx then chainPoleVal true p else chainPoleVal false p
  else chainPoleVal false p

private theorem flipOnePort_blockLocalState (m mask idx : Nat) (hidx : 1 ≤ idx ∧ idx ≤ 8)
    (hunset : mask.testBit idx = false) :
    flipOnePort (blockLocalState m mask)
      (if idx = 1 then 8 * m + 8 else 8 * m + (idx - 1)) =
    blockLocalState m (mask ||| (1 <<< idx)) := by
  funext p
  let target := if idx = 1 then 8 * m + 8 else 8 * m + (idx - 1)
  have htgt_gt : 8 * m < target := by
    dsimp only [target]; split <;> omega
  have htgt_le : target ≤ 8 * m + 8 := by
    dsimp only [target]; split <;> omega
  have hbit_or : ∀ j : Nat, (mask ||| (1 <<< idx)).testBit j =
      (mask.testBit j || decide (j = idx)) := by
    intro j
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hj : j = idx
    · subst hj; simp
    · by_cases hge : idx ≤ j
      · have hne : j - idx ≠ 0 := by omega
        have hpow : ∀ n : Nat, 1 < 2 ^ (n + 1) := by
          intro n; induction n with
          | zero => decide
          | succ n ih => rw [Nat.pow_succ]; omega
        have ht0 : (1 : Nat).testBit (j - idx) = false := by
          cases hsub : j - idx with
          | zero => exact absurd hsub hne
          | succ r =>
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (hpow r)]
            rfl
        simp [hj, hge, ht0]
      · simp [hj, hge]
  unfold flipOnePort blockLocalState
  by_cases hp : p = target
  · subst hp
    have hnotle : ¬ (target ≤ 8 * m) := by omega
    rw [if_pos rfl, if_neg hnotle, if_pos htgt_le, if_neg hnotle, if_pos htgt_le]
    dsimp only
    have hidx_eq : (if target = 8 * m + 8 then 1 else target - 8 * m + 1) = idx := by
      dsimp only [target]; split <;> split <;> omega
    rw [hidx_eq, hunset, hbit_or, decide_eq_true_eq.mpr rfl, Bool.or_true]
    simp [chainPoleVal_complement]
  · rw [if_neg hp]
    by_cases h1 : p ≤ 8 * m
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : p ≤ 8 * m + 8
      · rw [if_pos h2, if_pos h2]
        dsimp only
        let j := if p = 8 * m + 8 then 1 else p - 8 * m + 1
        have hj_ne : j ≠ idx := by
          dsimp only [j, target] at hp ⊢
          split at hp <;> split <;> omega
        rw [hbit_or, decide_eq_false hj_ne, Bool.or_false]
      · rw [if_neg h2, if_neg h2]

private theorem blockLocalState_zero_eq (m : Nat) :
    blockLocalState m 0 = chainStageState m := by
  funext p
  unfold blockLocalState chainStageState
  by_cases h1 : p ≤ 8 * m
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : p ≤ 8 * m + 8
    · rw [if_pos h2]; simp
    · rw [if_neg h2]

private theorem blockLocalState_full_eq (m : Nat) :
    blockLocalState m 510 = chainStageState (m + 1) := by
  funext p
  unfold blockLocalState chainStageState
  by_cases h1 : p ≤ 8 * m
  · have h1' : p ≤ 8 * (m + 1) := by omega
    rw [if_pos h1, if_pos h1']
  · rw [if_neg h1]
    by_cases h2 : p ≤ 8 * m + 8
    · have h2' : p ≤ 8 * (m + 1) := by omega
      rw [if_pos h2, if_pos h2']
      have hidx_range : 1 ≤ (if p = 8 * m + 8 then 1 else p - 8 * m + 1) ∧
          (if p = 8 * m + 8 then 1 else p - 8 * m + 1) ≤ 8 := by
        split
        · exact ⟨by decide, by decide⟩
        · exact ⟨by omega, by omega⟩
      have htb : ∀ j : Nat, 1 ≤ j → j ≤ 8 → (510 : Nat).testBit j = true := by
        intro j hj1 hj8
        match j with
        | 0 => exact absurd hj1 (by decide)
        | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
        | n + 9 =>
          have : ¬ (n + 9 ≤ 8) := Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 8 < 9) (Nat.le_add_left 9 n))
          exact absurd hj8 this
      dsimp only
      rw [htb _ hidx_range.1 hidx_range.2]; rfl
    · have h2' : ¬ (p ≤ 8 * (m + 1)) := by omega
      rw [if_neg h2, if_neg h2']

private theorem blockBits_blockLocalState_other (m mask k : Nat) (hmask1 : mask.testBit 1 = false) :
    (k < m → blockBits (blockLocalState m mask) k = 79) ∧
    (m < k → blockBits (blockLocalState m mask) k = 432) := by
  have hm := chainBlockPort_mod k
  constructor
  · intro hlt
    have hle : ∀ j : Fin 9, chainBlockPort k j ≤ 8 * m := by
      intro j
      match j with
      | ⟨0, _⟩ => change 8 * k ≤ 8 * m; omega
      | ⟨1, _⟩ => change 8 * k + 8 ≤ 8 * m; omega
      | ⟨2, _⟩ => change 8 * k + 1 ≤ 8 * m; omega
      | ⟨3, _⟩ => change 8 * k + 2 ≤ 8 * m; omega
      | ⟨4, _⟩ => change 8 * k + 3 ≤ 8 * m; omega
      | ⟨5, _⟩ => change 8 * k + 4 ≤ 8 * m; omega
      | ⟨6, _⟩ => change 8 * k + 5 ≤ 8 * m; omega
      | ⟨7, _⟩ => change 8 * k + 6 ≤ 8 * m; omega
      | ⟨8, _⟩ => change 8 * k + 7 ≤ 8 * m; omega
    have hval : ∀ j : Fin 9, blockLocalState m mask (chainBlockPort k j) = chainPoleVal true (chainBlockPort k j) := by
      intro j; unfold blockLocalState; rw [if_pos (hle j)]
    have hbb : blockBits (blockLocalState m mask) k = blockBits (chainPoleVal true) k := by
      unfold blockBits
      rw [hval 0, hval 1, hval 2, hval 3, hval 4, hval 5, hval 6, hval 7, hval 8]
    rw [hbb, blockBits_chainPoleVal]; rfl
  · intro hgt
    have hval : ∀ j : Fin 9, blockLocalState m mask (chainBlockPort k j) = chainPoleVal false (chainBlockPort k j) := by
      intro j
      unfold blockLocalState
      have hnotle : ¬ (chainBlockPort k j ≤ 8 * m) := by
        match j with
        | ⟨0, _⟩ => change ¬ (8 * k ≤ 8 * m); omega
        | ⟨1, _⟩ => change ¬ (8 * k + 8 ≤ 8 * m); omega
        | ⟨2, _⟩ => change ¬ (8 * k + 1 ≤ 8 * m); omega
        | ⟨3, _⟩ => change ¬ (8 * k + 2 ≤ 8 * m); omega
        | ⟨4, _⟩ => change ¬ (8 * k + 3 ≤ 8 * m); omega
        | ⟨5, _⟩ => change ¬ (8 * k + 4 ≤ 8 * m); omega
        | ⟨6, _⟩ => change ¬ (8 * k + 5 ≤ 8 * m); omega
        | ⟨7, _⟩ => change ¬ (8 * k + 6 ≤ 8 * m); omega
        | ⟨8, _⟩ => change ¬ (8 * k + 7 ≤ 8 * m); omega
      rw [if_neg hnotle]
      by_cases h2 : chainBlockPort k j ≤ 8 * m + 8
      · rw [if_pos h2]
        dsimp only
        have heq : chainBlockPort k j = 8 * m + 8 := by
          match j with
          | ⟨0, _⟩ => change 8 * k ≤ 8 * m + 8 at h2; change 8 * k = 8 * m + 8; omega
          | ⟨1, _⟩ => change 8 * k + 8 ≤ 8 * m + 8 at h2; omega
          | ⟨2, _⟩ => change 8 * k + 1 ≤ 8 * m + 8 at h2; omega
          | ⟨3, _⟩ => change 8 * k + 2 ≤ 8 * m + 8 at h2; omega
          | ⟨4, _⟩ => change 8 * k + 3 ≤ 8 * m + 8 at h2; omega
          | ⟨5, _⟩ => change 8 * k + 4 ≤ 8 * m + 8 at h2; omega
          | ⟨6, _⟩ => change 8 * k + 5 ≤ 8 * m + 8 at h2; omega
          | ⟨7, _⟩ => change 8 * k + 6 ≤ 8 * m + 8 at h2; omega
          | ⟨8, _⟩ => change 8 * k + 7 ≤ 8 * m + 8 at h2; omega
        rw [if_pos heq, hmask1]; rfl
      · rw [if_neg h2]
    have hbb : blockBits (blockLocalState m mask) k = blockBits (chainPoleVal false) k := by
      unfold blockBits
      rw [hval 0, hval 1, hval 2, hval 3, hval 4, hval 5, hval 6, hval 7, hval 8]
    rw [hbb, blockBits_chainPoleVal]; rfl

private theorem blockBits_blockLocalState_self (m mask : Nat) :
    blockBits (blockLocalState m mask) m =
      (if true then 1 else 0) +
      (if mask.testBit 1 then 2 else 0) +
      (if mask.testBit 2 then 4 else 0) +
      (if mask.testBit 3 then 8 else 0) +
      (if !mask.testBit 4 then 16 else 0) +
      (if !mask.testBit 5 then 32 else 0) +
      (if mask.testBit 6 then 64 else 0) +
      (if !mask.testBit 7 then 128 else 0) +
      (if !mask.testBit 8 then 256 else 0) := by
  have h0 : blockLocalState m mask (chainBlockPort m 0) = true := by
    rw [cbp0]; unfold blockLocalState; rw [if_pos (Nat.le_refl _)]
    unfold chainPoleVal; rw [show 8 * m % 8 = 0 by omega]; rfl
  have h1 : blockLocalState m mask (chainBlockPort m 1) = mask.testBit 1 := by
    rw [cbp1]; unfold blockLocalState
    rw [if_neg (show ¬ (8 * m + 8 ≤ 8 * m) by omega), if_pos (show 8 * m + 8 ≤ 8 * m + 8 by omega)]
    dsimp only; rw [if_pos rfl]
    unfold chainPoleVal; rw [show (8 * m + 8) % 8 = 0 by omega]; cases mask.testBit 1 <;> rfl
  have h2 : blockLocalState m mask (chainBlockPort m 2) = mask.testBit 2 := by
    rw [cbp2]; unfold blockLocalState
    rw [if_neg (show ¬ (8 * m + 1 ≤ 8 * m) by omega), if_pos (show 8 * m + 1 ≤ 8 * m + 8 by omega)]
    dsimp only; rw [if_neg (show ¬ (8 * m + 1 = 8 * m + 8) by omega)]
    rw [show 8 * m + 1 - 8 * m + 1 = 2 by omega]
    unfold chainPoleVal; rw [show (8 * m + 1) % 8 = 1 by omega]; cases mask.testBit 2 <;> rfl
  have h3 : blockLocalState m mask (chainBlockPort m 3) = mask.testBit 3 := by
    rw [cbp3]; unfold blockLocalState
    rw [if_neg (show ¬ (8 * m + 2 ≤ 8 * m) by omega), if_pos (show 8 * m + 2 ≤ 8 * m + 8 by omega)]
    dsimp only; rw [if_neg (show ¬ (8 * m + 2 = 8 * m + 8) by omega)]
    rw [show 8 * m + 2 - 8 * m + 1 = 3 by omega]
    unfold chainPoleVal; rw [show (8 * m + 2) % 8 = 2 by omega]; cases mask.testBit 3 <;> rfl
  have h4 : blockLocalState m mask (chainBlockPort m 4) = !mask.testBit 4 := by
    rw [cbp4]; unfold blockLocalState
    rw [if_neg (show ¬ (8 * m + 3 ≤ 8 * m) by omega), if_pos (show 8 * m + 3 ≤ 8 * m + 8 by omega)]
    dsimp only; rw [if_neg (show ¬ (8 * m + 3 = 8 * m + 8) by omega)]
    rw [show 8 * m + 3 - 8 * m + 1 = 4 by omega]
    unfold chainPoleVal; rw [show (8 * m + 3) % 8 = 3 by omega]; cases mask.testBit 4 <;> rfl
  have h5 : blockLocalState m mask (chainBlockPort m 5) = !mask.testBit 5 := by
    rw [cbp5]; unfold blockLocalState
    rw [if_neg (show ¬ (8 * m + 4 ≤ 8 * m) by omega), if_pos (show 8 * m + 4 ≤ 8 * m + 8 by omega)]
    dsimp only; rw [if_neg (show ¬ (8 * m + 4 = 8 * m + 8) by omega)]
    rw [show 8 * m + 4 - 8 * m + 1 = 5 by omega]
    unfold chainPoleVal; rw [show (8 * m + 4) % 8 = 4 by omega]; cases mask.testBit 5 <;> rfl
  have h6 : blockLocalState m mask (chainBlockPort m 6) = mask.testBit 6 := by
    rw [cbp6]; unfold blockLocalState
    rw [if_neg (show ¬ (8 * m + 5 ≤ 8 * m) by omega), if_pos (show 8 * m + 5 ≤ 8 * m + 8 by omega)]
    dsimp only; rw [if_neg (show ¬ (8 * m + 5 = 8 * m + 8) by omega)]
    rw [show 8 * m + 5 - 8 * m + 1 = 6 by omega]
    unfold chainPoleVal; rw [show (8 * m + 5) % 8 = 5 by omega]; cases mask.testBit 6 <;> rfl
  have h7 : blockLocalState m mask (chainBlockPort m 7) = !mask.testBit 7 := by
    rw [cbp7]; unfold blockLocalState
    rw [if_neg (show ¬ (8 * m + 6 ≤ 8 * m) by omega), if_pos (show 8 * m + 6 ≤ 8 * m + 8 by omega)]
    dsimp only; rw [if_neg (show ¬ (8 * m + 6 = 8 * m + 8) by omega)]
    rw [show 8 * m + 6 - 8 * m + 1 = 7 by omega]
    unfold chainPoleVal; rw [show (8 * m + 6) % 8 = 6 by omega]; cases mask.testBit 7 <;> rfl
  have h8 : blockLocalState m mask (chainBlockPort m 8) = !mask.testBit 8 := by
    rw [cbp8]; unfold blockLocalState
    rw [if_neg (show ¬ (8 * m + 7 ≤ 8 * m) by omega), if_pos (show 8 * m + 7 ≤ 8 * m + 8 by omega)]
    dsimp only; rw [if_neg (show ¬ (8 * m + 7 = 8 * m + 8) by omega)]
    rw [show 8 * m + 7 - 8 * m + 1 = 8 by omega]
    unfold chainPoleVal; rw [show (8 * m + 7) % 8 = 7 by omega]; cases mask.testBit 8 <;> rfl
  unfold blockBits
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem chainDefect_of_blockLocalState (t m mask : Nat) (hmask1 : mask.testBit 1 = false) :
    totalDefect (blockLocalState m mask) (chainAssembly t) ≤
      blockDefectBits (blockBits (blockLocalState m mask) m) := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    unfold chainAssembly
    rw [totalDefect_append, blockDefect_eq_bits]
    by_cases hlt : t < m
    · rw [(blockBits_blockLocalState_other m mask t hmask1).1 hlt]
      have hz : blockDefectBits 79 = 0 := by decide
      rw [hz]; omega
    · by_cases hgt : m < t
      · rw [(blockBits_blockLocalState_other m mask t hmask1).2 hgt]
        have hz : blockDefectBits 432 = 0 := by decide
        rw [hz]; omega
      · have heq : t = m := by omega
        subst heq
        -- All blocks `k < t` have defect 0
        have hprev0 : ∀ n ≤ t, totalDefect (blockLocalState t mask) (chainAssembly n) = 0 := by
          intro n
          induction n with
          | zero => intro _; rfl
          | succ n ihn =>
            intro hle
            unfold chainAssembly
            rw [totalDefect_append, ihn (by omega), blockDefect_eq_bits,
                (blockBits_blockLocalState_other t mask n hmask1).1 (by omega)]
            decide
        rw [hprev0 t (Nat.le_refl t), Nat.zero_add]
        exact Nat.le_refl _

private theorem chainStageState_defect_le_two (t m : Nat) :
    totalDefect (chainStageState m) (chainAssembly t) ≤ 2 := by
  rw [← blockLocalState_zero_eq m]
  have hle := chainDefect_of_blockLocalState t m 0 rfl
  rw [blockBits_blockLocalState_self m 0] at hle
  have h2 : blockDefectBits 433 ≤ 2 := by decide
  exact Nat.le_trans hle h2

private theorem chainStageState_sweep (t m : Nat) :
    FlipWalk (fun ρ => totalDefect ρ (chainAssembly t) ≤ 2)
      (chainStageState m) (chainStageState (m + 1)) := by
  -- Masks along `chainBlockTailSteps = [4, 2, 5, 3, 6, 7, 8, 1]` starting from mask `0`:
  -- 0 -> 16 -> 20 -> 52 -> 60 -> 124 -> 252 -> 508 -> 510
  have hdef : ∀ (mask : Nat), mask.testBit 1 = false →
      blockDefectBits
        ((if true then 1 else 0) + (if mask.testBit 1 then 2 else 0) +
         (if mask.testBit 2 then 4 else 0) + (if mask.testBit 3 then 8 else 0) +
         (if !mask.testBit 4 then 16 else 0) + (if !mask.testBit 5 then 32 else 0) +
         (if mask.testBit 6 then 64 else 0) + (if !mask.testBit 7 then 128 else 0) +
         (if !mask.testBit 8 then 256 else 0)) ≤ 2 →
      totalDefect (blockLocalState m mask) (chainAssembly t) ≤ 2 := by
    intro mask hm1 hbd
    have hle := chainDefect_of_blockLocalState t m mask hm1
    rw [blockBits_blockLocalState_self] at hle
    exact Nat.le_trans hle hbd
  have hstep : ∀ (mask idx next : Nat), 1 ≤ idx ∧ idx ≤ 8 → mask.testBit idx = false →
      (mask ||| (1 <<< idx)) = next →
      SingleFlip (blockLocalState m mask) (blockLocalState m next) := by
    intro mask idx next hidx hunset hnext
    refine ⟨if idx = 1 then 8 * m + 8 else 8 * m + (idx - 1), ?_⟩
    rw [flipOnePort_blockLocalState m mask idx hidx hunset, hnext]
  rw [← blockLocalState_zero_eq m, ← blockLocalState_full_eq m]
  exact .step (hdef 0 rfl (by decide)) (hstep 0 4 16 (by decide) rfl rfl)
       (.step (hdef 16 rfl (by decide)) (hstep 16 2 20 (by decide) rfl rfl)
       (.step (hdef 20 rfl (by decide)) (hstep 20 5 52 (by decide) rfl rfl)
       (.step (hdef 52 rfl (by decide)) (hstep 52 3 60 (by decide) rfl rfl)
       (.step (hdef 60 rfl (by decide)) (hstep 60 6 124 (by decide) rfl rfl)
       (.step (hdef 124 rfl (by decide)) (hstep 124 7 252 (by decide) rfl rfl)
       (.step (hdef 252 rfl (by decide)) (hstep 252 8 508 (by decide) rfl rfl)
       (.step (hdef 508 rfl (by decide)) (hstep 508 1 510 (by decide) rfl rfl)
       (.refl (by rw [blockLocalState_full_eq]; exact chainStageState_defect_le_two t (m + 1))))))))))

/-- **All-Length Chain Gluing Theorem (`chain_reversal_peak_le_two`):**
    For EVERY `t : Nat`, the `t`-copy chain (`8t + 1` ports, `10t` reports) has zero defect at
    `chainPoleVal false` and at `chainStageState t` (which equals `!(chainPoleVal false p)` on
    all `8t + 1` ports `p ≤ 8t`), and admits an explicit single-occurrence-flip reversal walk
    whose simultaneous defect NEVER exceeds `2`. -/
theorem chain_reversal_peak_le_two (t : Nat) :
    totalDefect (chainPoleVal false) (chainAssembly t) = 0 ∧
    totalDefect (chainStageState t) (chainAssembly t) = 0 ∧
    (∀ p ≤ 8 * t, chainStageState t p = !(chainPoleVal false p)) ∧
    FlipWalk (fun ρ => totalDefect ρ (chainAssembly t) ≤ 2)
      (chainPoleVal false) (chainStageState t) := by
  have hzero0 : ∀ n, totalDefect (chainPoleVal false) (chainAssembly n) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold chainAssembly
      rw [totalDefect_append, ih, blockDefect_eq_bits, blockBits_chainPoleVal]
      decide
  have hzeroT : ∀ n ≤ t, totalDefect (chainStageState t) (chainAssembly n) = 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hle
      unfold chainAssembly
      rw [totalDefect_append, ih (by omega), blockDefect_eq_bits, ← blockLocalState_zero_eq t,
          (blockBits_blockLocalState_other t 0 n rfl).1 (by omega)]
      decide
  have hcomp : ∀ p ≤ 8 * t, chainStageState t p = !(chainPoleVal false p) := by
    intro p hp
    unfold chainStageState
    rw [if_pos hp, chainPoleVal_complement]
  have hstep0 : SingleFlip (chainPoleVal false) (chainStageState 0) := by
    refine ⟨0, ?_⟩
    funext p
    unfold flipOnePort chainStageState
    by_cases hp : p = 0
    · subst hp; simp [chainPoleVal_complement]
    · have hnot : ¬ (p ≤ 8 * 0) := by omega
      rw [if_neg hp, if_neg hnot]
  have hsweep_all : ∀ m : Nat,
      FlipWalk (fun ρ => totalDefect ρ (chainAssembly t) ≤ 2)
        (chainStageState 0) (chainStageState m) := by
    intro m
    induction m with
    | zero => exact .refl (chainStageState_defect_le_two t 0)
    | succ m ih => exact flipWalk_trans ih (chainStageState_sweep t m)
  refine ⟨hzero0 t, hzeroT t (Nat.le_refl t), hcomp,
    .step (by rw [hzero0 t]; exact Nat.zero_le 2) hstep0 (hsweep_all t)⟩

/-! ### Part 2c. Bounded-Degree Graph & Expander Reversal Lower Bound -/

/-- Port carrier for a graph assembly on `n` shared vertices (`Fin n`) with one disjoint
    `ag23TenPatch` block per edge `e : Fin edges.length` (connecting `v_u` at port `0`,
    `v_v` at port `1`, and `7` private interior ports `2..8`). -/
inductive GraphPort (n E : Nat) where
  | vertex (v : Fin n)
  | interior (e : Fin E) (slot : Fin 7)
  deriving DecidableEq

def edgeBlockPort {n E : Nat} (u v : Fin n) (e : Fin E) : Fin 9 → GraphPort n E
  | ⟨0, _⟩ => .vertex u
  | ⟨1, _⟩ => .vertex v
  | ⟨k + 2, hk⟩ => .interior e ⟨k, by omega⟩

def edgeBlockReports {n E : Nat} (u v : Fin n) (e : Fin E) : List (Report (GraphPort n E)) :=
  ag23TenPatch (edgeBlockPort u v e 0) (edgeBlockPort u v e 1) (edgeBlockPort u v e 2)
    (edgeBlockPort u v e 3) (edgeBlockPort u v e 4) (edgeBlockPort u v e 5)
    (edgeBlockPort u v e 6) (edgeBlockPort u v e 7) (edgeBlockPort u v e 8)

def graphAssembly {n : Nat} (edges : List (Fin n × Fin n)) : List (Report (GraphPort n edges.length)) :=
  (List.finRange edges.length).flatMap fun e =>
    let uv := edges.get e
    edgeBlockReports uv.1 uv.2 e

/-- Every edge whose endpoints hold opposite poles contributes at least `1` violated report
    in its `ag23TenPatch` block (regardless of its 7 private interior bits). -/
theorem cross_edge_has_defect {n E : Nat} (u v : Fin n) (e : Fin E)
    (ρ : GraphPort n E → Bool) (hne : ρ (.vertex u) ≠ ρ (.vertex v)) :
    1 ≤ totalDefect ρ (edgeBlockReports u v e) := by
  cases hz : totalDefect ρ (edgeBlockReports u v e) with
  | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | zero =>
    exfalso
    have hall : AllMixed ρ (edgeBlockReports u v e) := by
      intro row hrow
      unfold totalDefect at hz
      have hnil : (edgeBlockReports u v e).filter (reportViolated ρ) = [] :=
        List.eq_nil_of_length_eq_zero hz
      have hnot : row ∉ (edgeBlockReports u v e).filter (reportViolated ρ) := by rw [hnil]; simp
      have hf : reportViolated ρ row = false := by
        cases hv : reportViolated ρ row
        · rfl
        · exact absurd (List.mem_filter.mpr ⟨hrow, hv⟩) hnot
      unfold reportViolated at hf
      have hmb : mixedBit (ρ row.anchor) (ρ row.left) (ρ row.right) = true := by
        cases hm : mixedBit (ρ row.anchor) (ρ row.left) (ρ row.right)
        · rw [hm] at hf; exact Bool.noConfusion hf
        · rfl
      exact (mixedBit_iff ρ row).mp hmb
    have hten : ten (ρ (edgeBlockPort u v e 0)) (ρ (edgeBlockPort u v e 1))
        (ρ (edgeBlockPort u v e 2)) (ρ (edgeBlockPort u v e 3))
        (ρ (edgeBlockPort u v e 4)) (ρ (edgeBlockPort u v e 5))
        (ρ (edgeBlockPort u v e 6)) (ρ (edgeBlockPort u v e 7))
        (ρ (edgeBlockPort u v e 8)) = true := by
      have hmb : ∀ r ∈ edgeBlockReports u v e, mixedBit (ρ r.anchor) (ρ r.left) (ρ r.right) = true :=
        fun r hr => (mixedBit_iff ρ r).mpr (hall r hr)
      unfold ten
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨
        hmb ⟨edgeBlockPort u v e 3, edgeBlockPort u v e 4, edgeBlockPort u v e 5⟩ (by unfold edgeBlockReports ag23TenPatch; simp),
        hmb ⟨edgeBlockPort u v e 6, edgeBlockPort u v e 7, edgeBlockPort u v e 8⟩ (by unfold edgeBlockReports ag23TenPatch; simp)⟩,
        hmb ⟨edgeBlockPort u v e 1, edgeBlockPort u v e 4, edgeBlockPort u v e 7⟩ (by unfold edgeBlockReports ag23TenPatch; simp)⟩,
        hmb ⟨edgeBlockPort u v e 2, edgeBlockPort u v e 5, edgeBlockPort u v e 8⟩ (by unfold edgeBlockReports ag23TenPatch; simp)⟩,
        hmb ⟨edgeBlockPort u v e 0, edgeBlockPort u v e 4, edgeBlockPort u v e 8⟩ (by unfold edgeBlockReports ag23TenPatch; simp)⟩,
        hmb ⟨edgeBlockPort u v e 1, edgeBlockPort u v e 5, edgeBlockPort u v e 6⟩ (by unfold edgeBlockReports ag23TenPatch; simp)⟩,
        hmb ⟨edgeBlockPort u v e 2, edgeBlockPort u v e 3, edgeBlockPort u v e 7⟩ (by unfold edgeBlockReports ag23TenPatch; simp)⟩,
        hmb ⟨edgeBlockPort u v e 0, edgeBlockPort u v e 5, edgeBlockPort u v e 7⟩ (by unfold edgeBlockReports ag23TenPatch; simp)⟩,
        hmb ⟨edgeBlockPort u v e 1, edgeBlockPort u v e 3, edgeBlockPort u v e 8⟩ (by unfold edgeBlockReports ag23TenPatch; simp)⟩,
        hmb ⟨edgeBlockPort u v e 2, edgeBlockPort u v e 4, edgeBlockPort u v e 6⟩ (by unfold edgeBlockReports ag23TenPatch; simp)⟩
    have hag := (ten_forces_agreement _ _ _ _ _ _ _ _ _ hten).1
    exact hne hag

def vertexCount {n : Nat} (f : Fin n → Bool) : Nat :=
  ((List.finRange n).filter f).length

def cutSize {n : Nat} (edges : List (Fin n × Fin n)) (f : Fin n → Bool) : Nat :=
  (edges.filter fun uv => f uv.1 != f uv.2).length

private theorem list_filter_len_finRange {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = ((List.finRange l.length).filter (fun i => p (l.get i))).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    change (if p x = true then x :: xs.filter p else xs.filter p).length =
      ((List.finRange (xs.length + 1)).filter (fun i => p ((x :: xs).get i))).length
    rw [List.finRange_succ, List.filter_cons, List.filter_map]
    have hget0 : (x :: xs).get 0 = x := rfl
    have hgetS : (fun i => p ((x :: xs).get i)) ∘ Fin.succ = fun i => p (xs.get i) := rfl
    rw [hget0, hgetS]
    cases p x <;> simp [ih]

/-- Total assembly defect at any state `ρ` is bounded below by the graph cut size of its
    vertex-pole assignment `fun v => ρ (.vertex v)`. -/
theorem graphDefect_ge_cutSize {n : Nat} (edges : List (Fin n × Fin n))
    (ρ : GraphPort n edges.length → Bool) :
    cutSize edges (fun v => ρ (.vertex v)) ≤ totalDefect ρ (graphAssembly edges) := by
  have hflat : ∀ (is : List (Fin edges.length)),
      (is.filter fun e => ρ (.vertex (edges.get e).1) != ρ (.vertex (edges.get e).2)).length ≤
      totalDefect ρ (is.flatMap fun e => edgeBlockReports (edges.get e).1 (edges.get e).2 e) := by
    intro is
    induction is with
    | nil => exact Nat.le_refl 0
    | cons e es ih =>
      rw [List.flatMap_cons, totalDefect_append, List.filter_cons]
      cases hne : (ρ (.vertex (edges.get e).1) != ρ (.vertex (edges.get e).2)) with
      | false =>
        simp only [Bool.false_eq_true, if_false]; omega
      | true =>
        simp only [if_true, List.length_cons]
        have h1 : 1 ≤ totalDefect ρ (edgeBlockReports (edges.get e).1 (edges.get e).2 e) :=
          cross_edge_has_defect (edges.get e).1 (edges.get e).2 e ρ (bne_iff_ne.mp hne)
        omega
  have hcut_eq : cutSize edges (fun v => ρ (.vertex v)) =
      ((List.finRange edges.length).filter fun e =>
        ρ (.vertex (edges.get e).1) != ρ (.vertex (edges.get e).2)).length :=
    list_filter_len_finRange edges (fun uv => ρ (.vertex uv.1) != ρ (.vertex uv.2))
  rw [hcut_eq]
  exact hflat (List.finRange edges.length)

/-- A single-port flip on `GraphPort n E` changes at most one port. -/
def GraphSingleFlip {n E : Nat} (ρ₁ ρ₂ : GraphPort n E → Bool) : Prop :=
  ∃ p : GraphPort n E, ∀ q, q ≠ p → ρ₂ q = ρ₁ q

private theorem vertexCount_step_le_one {n E : Nat} {ρ₁ ρ₂ : GraphPort n E → Bool}
    (hstep : GraphSingleFlip ρ₁ ρ₂) :
    vertexCount (fun v => ρ₂ (.vertex v)) ≤ vertexCount (fun v => ρ₁ (.vertex v)) + 1 := by
  rcases hstep with ⟨p, hp⟩
  have hgen : ∀ (vs : List (Fin n)), vs.Nodup →
      (vs.filter fun v => ρ₂ (.vertex v)).length ≤ (vs.filter fun v => ρ₁ (.vertex v)).length + 1 := by
    intro vs
    induction vs with
    | nil => intro _; exact Nat.zero_le 1
    | cons v vs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      by_cases hvp : GraphPort.vertex v = p
      · have heq_tail : (vs.filter fun w => ρ₂ (.vertex w)) = (vs.filter fun w => ρ₁ (.vertex w)) := by
          apply List.filter_congr
          intro w hw
          have hne : GraphPort.vertex w ≠ p := by
            rw [← hvp]; intro heq; injection heq with h'; exact hnd.1 (h' ▸ hw)
          exact hp (.vertex w) hne
        simp only [List.filter_cons, heq_tail]
        cases ρ₂ (.vertex v) <;> cases ρ₁ (.vertex v) <;> simp <;> omega
      · have heqv : ρ₂ (.vertex v) = ρ₁ (.vertex v) := hp (.vertex v) hvp
        have hrec := ih hnd.2
        simp only [List.filter_cons, heqv]
        cases ρ₁ (.vertex v) <;> simp <;> omega
  exact hgen (List.finRange n) (List.nodup_finRange n)

/-- Discrete Intermediate Value Theorem for single-port flips: any path whose vertex count starts
    `≤ target` and ends `≥ target` must hit `vertexCount = target` at some state on the path. -/
theorem graph_discrete_ivt {n E : Nat} (target : Nat) :
    ∀ (path : List (GraphPort n E → Bool)) (start finish : GraphPort n E → Bool),
      path.head? = some start →
      path.getLast? = some finish →
      (∀ i (hi : i + 1 < path.length), GraphSingleFlip (path.get ⟨i, by omega⟩) (path.get ⟨i + 1, hi⟩)) →
      vertexCount (fun v => start (.vertex v)) ≤ target →
      target ≤ vertexCount (fun v => finish (.vertex v)) →
      ∃ s ∈ path, vertexCount (fun v => s (.vertex v)) = target := by
  intro path
  induction path with
  | nil => intro _ _ hh; simp at hh
  | cons a rest ih =>
    intro start finish hh hl hsteps hle hge
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      exact ⟨a, List.mem_cons_self .., by omega⟩
    | cons b tail =>
      by_cases hhit : vertexCount (fun v => a (.vertex v)) = target
      · exact ⟨a, List.mem_cons_self .., hhit⟩
      · have hlt : vertexCount (fun v => a (.vertex v)) < target := by omega
        have hstep0 : GraphSingleFlip a b := hsteps 0 (by simp)
        have hble : vertexCount (fun v => b (.vertex v)) ≤ target := by
          have := vertexCount_step_le_one hstep0; omega
        have hl' : (b :: tail).getLast? = some finish := by simpa using hl
        have hsteps' : ∀ i (hi : i + 1 < (b :: tail).length),
            GraphSingleFlip ((b :: tail).get ⟨i, by omega⟩) ((b :: tail).get ⟨i + 1, hi⟩) := by
          intro i hi
          exact hsteps (i + 1) (by simpa using hi)
        obtain ⟨s, hs, hsc⟩ := ih b finish rfl hl' hsteps' hble hge
        exact ⟨s, List.mem_cons_of_mem a hs, hsc⟩

/-- **Bounded-Degree Graph / Expander Reversal Lower Bound:**
    If every `target`-vertex cut of graph `G` crosses at least `h` edges, then EVERY single-port
    reversal path from an all-`false` vertex state to an all-`true` vertex state passes through
    an intermediate state with at least `h` simultaneously violated reports—even when `G` has
    bounded degree (`O(1)` reports per occurrence). -/
theorem graph_expander_reversal_barrier {n : Nat} (edges : List (Fin n × Fin n))
    (target h : Nat) (htle : target ≤ n)
    (hexp : ∀ f : Fin n → Bool, vertexCount f = target → h ≤ cutSize edges f)
    (path : List (GraphPort n edges.length → Bool))
    (start finish : GraphPort n edges.length → Bool)
    (hhead : path.head? = some start) (hlast : path.getLast? = some finish)
    (hsteps : ∀ i (hi : i + 1 < path.length),
      GraphSingleFlip (path.get ⟨i, by omega⟩) (path.get ⟨i + 1, hi⟩))
    (hstart : ∀ v : Fin n, start (.vertex v) = false)
    (hfinish : ∀ v : Fin n, finish (.vertex v) = true) :
    ∃ s ∈ path, h ≤ totalDefect s (graphAssembly edges) := by
  have hvc0 : vertexCount (fun v => start (.vertex v)) = 0 := by
    unfold vertexCount
    have hnil : ((List.finRange n).filter fun v => start (.vertex v)) = [] := by
      have : ∀ xs : List (Fin n), (xs.filter fun v => start (.vertex v)) = [] := fun xs => by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [hstart x, ih]
      exact this _
    rw [hnil]; rfl
  have hvc1 : vertexCount (fun v => finish (.vertex v)) = n := by
    unfold vertexCount
    have hall : ((List.finRange n).filter fun v => finish (.vertex v)) = List.finRange n := by
      have : ∀ xs : List (Fin n), (xs.filter fun v => finish (.vertex v)) = xs := fun xs => by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [hfinish x, ih]
      exact this _
    rw [hall, List.length_finRange]
  obtain ⟨s, hsmem, hsv⟩ :=
    graph_discrete_ivt target path start finish hhead hlast hsteps (by omega) (by omega)
  refine ⟨s, hsmem, Nat.le_trans (hexp (fun v => s (.vertex v)) hsv) (graphDefect_ge_cutSize edges s)⟩

/-! ### Part 2d. Concrete 3-Regular Petersen Graph Witness (10 vertices, 15 edges, bisection ≥ 5) -/

def petersenEdges : List (Fin 10 × Fin 10) :=
  [ (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
    (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
    (0, 5), (1, 6), (2, 7), (3, 8), (4, 9) ]

def vertexDegree {n : Nat} (edges : List (Fin n × Fin n)) (v : Fin n) : Nat :=
  (edges.filter fun uv => decide (uv.1 = v ∨ uv.2 = v)).length

theorem petersen_3regular :
    petersenEdges.length = 15 ∧ ∀ v : Fin 10, vertexDegree petersenEdges v = 3 := by
  decide +kernel

private def maskToFin10 (mask : Fin 1024) (v : Fin 10) : Bool :=
  mask.val.testBit v.val

private def petersenBisectionCheck : Bool :=
  (List.finRange 1024).all fun mask =>
    let f := maskToFin10 mask
    if vertexCount f == 5 then decide (5 ≤ cutSize petersenEdges f) else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem petersenBisectionCheck_true : petersenBisectionCheck = true := by decide +kernel

private def fin10ToMask (f : Fin 10 → Bool) : Fin 1024 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
   (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) +
   (if f 6 then 64 else 0) + (if f 7 then 128 else 0) + (if f 8 then 256 else 0) +
   (if f 9 then 512 else 0), by
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;>
    cases f 5 <;> cases f 6 <;> cases f 7 <;> cases f 8 <;> cases f 9 <;> decide⟩

private theorem maskToFin10_fin10ToMask (f : Fin 10 → Bool) :
    maskToFin10 (fin10ToMask f) = f := by
  funext v
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (j : Fin 10),
      (((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
        (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
        (if b9 then 512 else 0)).testBit j.val) =
      (match j with
        | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4
        | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7 | ⟨8, _⟩ => b8 | ⟨9, _⟩ => b9) := by
    decide +kernel
  have hb := hbit (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) v
  unfold maskToFin10 fin10ToMask
  dsimp only
  rw [hb]
  match v with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
  | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl

/-- Exhaustive check over all `2^10 = 1024` vertex cuts: every balanced 5-vertex cut of the
    3-regular Petersen graph crosses at least `5` edges. -/
theorem petersen_bisection_ge_five (f : Fin 10 → Bool) (h5 : vertexCount f = 5) :
    5 ≤ cutSize petersenEdges f := by
  have hall := List.all_eq_true.mp petersenBisectionCheck_true (fin10ToMask f) (List.mem_finRange _)
  dsimp only at hall
  rw [maskToFin10_fin10ToMask f, h5] at hall
  have h55 : ((5 : Nat) == 5) = true := rfl
  rw [h55] at hall
  exact of_decide_eq_true hall

/-- Concrete bounded-degree reversal separation: the 3-regular Petersen assembly (`15` edge blocks,
    `150` reports, max occurrence degree `≤ 9`, exact `×1` equality table on any two vertices)
    forces at least `5` simultaneously violated reports on ANY single-port reversal path, strictly
    beating the `15`-block chain (`150` reports, peak `≤ 2`). -/
theorem petersen_reversal_barrier
    (path : List (GraphPort 10 petersenEdges.length → Bool))
    (start finish : GraphPort 10 petersenEdges.length → Bool)
    (hhead : path.head? = some start) (hlast : path.getLast? = some finish)
    (hsteps : ∀ i (hi : i + 1 < path.length),
      GraphSingleFlip (path.get ⟨i, by omega⟩) (path.get ⟨i + 1, hi⟩))
    (hstart : ∀ v : Fin 10, start (.vertex v) = false)
    (hfinish : ∀ v : Fin 10, finish (.vertex v) = true) :
    ∃ s ∈ path, 5 ≤ totalDefect s (graphAssembly petersenEdges) :=
  graph_expander_reversal_barrier petersenEdges 5 5 (by decide) petersen_bisection_ge_five
    path start finish hhead hlast hsteps hstart hfinish

end OmegaCodex.Computation.ReplacementCostAndReversalBarrier
