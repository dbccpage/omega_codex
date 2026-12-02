import computation.ReplacementCostAndReversalBarrier

/-!
# Treewidth / Balanced-Cut and Factor-Rank Lower Bounds on `CountDeriv`

Slice 12 of the Witnessed-Difference Erasure campaign (`OWE-51`).
Establishes quantitative structural lower and upper bounds on the natural-number weighted local
replacement calculus `CountDeriv` (`DER-44984`):

1. **Read-Once Contraction / Treewidth Lower Bound (`ContractionDeriv`):**
   - Defines `ContractionDeriv rs L`, the read-once exact-marginalization fragment of `CountDeriv rs`
     absorbing report index list `L : List (Fin rs.length)` with valid closed-port projections.
   - Proves the **1/3–2/3 Balanced Tree Separator Lemma** (`contraction_balanced_subtree`) and
     **Vertex-Boundary Inclusion** (`shared_port_mem_ports`): any port occurring both inside and
     outside a subtree `u` cannot have been projected out and must remain live in
     `u.toCountDeriv.ports`.
   - Deduces **`contraction_lower_bound_of_balanced_boundary`**: whenever every balanced report
     partition (`rs.length ≤ 3 * |L| ≤ 2 * rs.length`) has vertex boundary of size `≥ b`, every
     complete `ContractionDeriv` suffers `peakArity ≥ b` and `totalEntries ≥ 2 ^ b`.
   - Proves the **Graph-Assembly Vertex-Boundary Theorem** (`graphAssembly_balanced_boundary_from_cut`),
     lifting graph edge-expansion of `graphAssembly edges` directly to balanced report-partition
     vertex boundaries (using internal connectivity of `ag23TenPatch` on its 7 private interior
     ports, `ag23Ten_interior_connected`).
2. **Explicit `O(1)`-Arity Upper Bound on Chains (`chain_countDeriv_bounded_arity`):**
   - Constructs an explicit `CountDeriv (chainAssembly t)` computing exact endpoint equality
     `if ρ 0 = ρ (8 * t) then 1 else 0` for every `t ≥ 1` with constant `peakArity ≤ 9` and
     linear `totalEntries ≤ 9020 * t`.
3. **Exact `Int` Factor-Rank Lower Bound for General `CountDeriv` (Arbitrary Reuse):**
   - Defines `HasFactorRank f r` over `Int` and proves exact algebraic laws:
     multiplication (`hasFactorRank_mul`: `r₁ * r₂`),
     one-sided projection invariance (`hasFactorRank_project_left` / `right`), and table-arity
     bounding (`countDeriv_factorRank_le_left` / `right`).
   - Proves division-free `Int` Gaussian elimination (`int_linear_dep_of_lt`) and the **Identity
     Matrix Factor-Rank Theorem** (`identity_factor_rank_ge`: any factorization of `I_N` over `Int`
     needs `N ≤ r`).
   - Applies to the equality table on `k` parallel wires (`parallel_eq_factor_rank_ge_two_pow`,
     `parallel_eq_countDeriv_ports_ge`): ANY `CountDeriv` (even with arbitrary report reuse!) whose
     output realizes `k`-wire exact equality across a cut requires factor-rank `≥ 2 ^ k`, at least
     `k` live ports on each side (`peakArity ≥ 2 * k`), and `totalEntries ≥ 2 ^ (2 * k)`.

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.CountDerivLowerBounds

open OmegaCodex.Computation.WitnessedDifferenceErasure
open OmegaCodex.Computation.LocalReplacementObstructions
open OmegaCodex.Computation.ReplacementCostAndReversalBarrier

/-! ## Part 1. List / Nodup Combinatorial Helpers -/

/-- Port list of a `Report Nat`. -/
def reportPortList (r : Report Nat) : List Nat :=
  [r.anchor, r.left, r.right]

private theorem mem_mergePorts_left {ps qs : List Nat} {x : Nat} (hx : x ∈ ps) :
    x ∈ mergePorts ps qs :=
  List.mem_append_left _ hx

private theorem mem_mergePorts_right {ps qs : List Nat} {x : Nat} (hx : x ∈ qs) :
    x ∈ mergePorts ps qs := by
  by_cases hp : x ∈ ps
  · exact List.mem_append_left _ hp
  · apply List.mem_append_right
    rw [List.mem_filter]
    refine ⟨hx, ?_⟩
    cases hc : ps.contains x with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hp

private theorem mem_mergePorts_iff {ps qs : List Nat} {x : Nat} :
    x ∈ mergePorts ps qs ↔ x ∈ ps ∨ x ∈ qs := by
  constructor
  · intro hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_filter.mp h2).1
  · rintro (h1 | h2)
    · exact mem_mergePorts_left h1
    · exact mem_mergePorts_right h2

private theorem mem_removePort_iff {ps : List Nat} {x y : Nat} :
    y ∈ removePort ps x ↔ y ∈ ps ∧ y ≠ x := by
  unfold removePort
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, bne_iff_ne.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, bne_iff_ne.mpr h2⟩

private theorem length_erase_of_mem {α : Type} [DecidableEq α] {l : List α} {a : α} (h : a ∈ l) :
    (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => exact nomatch h
  | cons x xs ih =>
    rw [List.erase_cons]
    by_cases hax : x == a
    · rw [if_pos hax]; rfl
    · rw [if_neg hax]
      have hne : x ≠ a := fun heq => hax (beq_iff_eq.mpr heq)
      rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hne
      · simp only [List.length_cons]
        have := ih hxs
        omega

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] {l : List α} {a b : α}
    (hb : b ∈ l) (hne : b ≠ a) : b ∈ l.erase a := by
  induction l with
  | nil => exact nomatch hb
  | cons x xs ih =>
    rw [List.erase_cons]
    by_cases hax : x == a
    · rw [if_pos hax]
      have hx : x = a := beq_iff_eq.mp hax
      rcases List.mem_cons.mp hb with rfl | hxs
      · exact absurd hx hne
      · exact hxs
    · rw [if_neg hax]
      rcases List.mem_cons.mp hb with rfl | hxs
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (ih hxs)

/-- Pigeonhole length bound: any duplicate-free list `s` contained in `t` has `s.length ≤ t.length`. -/
theorem nodup_subset_length {α : Type} [DecidableEq α] :
    ∀ (s t : List α), s.Nodup → (∀ x ∈ s, x ∈ t) → s.length ≤ t.length := by
  intro s
  induction s with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a s ih =>
    intro t hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ t := hsub a (List.mem_cons_self ..)
    have hrec : s.length ≤ (t.erase a).length := ih (t.erase a) hnd.2 (fun x hx =>
      mem_erase_of_ne (hsub x (List.mem_cons_of_mem a hx)) (fun heq => hnd.1 (heq ▸ hx)))
    have her := length_erase_of_mem ha
    simp only [List.length_cons]
    omega

theorem countDeriv_ports_le_peakArity {rs : List (Report Nat)} (d : CountDeriv rs) :
    d.ports.length ≤ d.peakArity := by
  cases d with
  | init r _ => exact Nat.le_refl 3
  | combine d₁ d₂ => exact Nat.le_max_left _ _
  | project d x => exact Nat.le_max_left _ _

theorem countDeriv_pow_ports_le_totalEntries {rs : List (Report Nat)} (d : CountDeriv rs) :
    2 ^ d.ports.length ≤ d.totalEntries := by
  cases d with
  | init r _ => exact Nat.le_refl 8
  | combine d₁ d₂ =>
    unfold CountDeriv.ports CountDeriv.totalEntries
    omega
  | project d x =>
    unfold CountDeriv.ports CountDeriv.totalEntries
    omega

/-- Locality lemma for `CountDeriv`: `d.eval ρ` depends only on `ρ` restricted to `d.ports`. -/
theorem countDeriv_local {rs : List (Report Nat)} (d : CountDeriv rs) :
    ∀ ρ₁ ρ₂ : Nat → Bool, (∀ p ∈ d.ports, ρ₁ p = ρ₂ p) → d.eval ρ₁ = d.eval ρ₂ := by
  induction d with
  | init r _ =>
    intro ρ₁ ρ₂ hag
    have h1 : ρ₁ r.anchor = ρ₂ r.anchor := hag r.anchor (by simp [CountDeriv.ports])
    have h2 : ρ₁ r.left = ρ₂ r.left := hag r.left (by simp [CountDeriv.ports])
    have h3 : ρ₁ r.right = ρ₂ r.right := hag r.right (by simp [CountDeriv.ports])
    simp only [CountDeriv.eval, h1, h2, h3]
  | combine d₁ d₂ ih₁ ih₂ =>
    intro ρ₁ ρ₂ hag
    have h1 := ih₁ ρ₁ ρ₂ (fun p hp => hag p (mem_mergePorts_left hp))
    have h2 := ih₂ ρ₁ ρ₂ (fun p hp => hag p (mem_mergePorts_right hp))
    simp only [CountDeriv.eval, h1, h2]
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
        exact hag p (mem_removePort_iff.mpr ⟨hp, hpx⟩)
    simp only [CountDeriv.eval, hupd false, hupd true]

/-! ## Part 2. Read-Once `ContractionDeriv`, Exact Marginal Semantics & Balanced-Cut Lower Bound -/

/-- Exact read-once contraction derivation over `rs`, indexed by both the list `L` of absorbed
    report indices and the current live boundary port list `P : List Nat`.
    `project d x` requires both:
    - `hlive : x ∈ P` (`x` is currently a live boundary port, preventing double projection), and
    - `hclosed : ∀ i ∉ L, x ∉ reportPortList (rs.get i)` (`x` occurs in no unabsorbed report). -/
inductive ContractionDeriv (rs : List (Report Nat)) :
    List (Fin rs.length) → List Nat → Type where
  | leaf (i : Fin rs.length) :
      ContractionDeriv rs [i] (reportPortList (rs.get i))
  | combine {L₁ L₂ : List (Fin rs.length)} {P₁ P₂ : List Nat}
      (d₁ : ContractionDeriv rs L₁ P₁) (d₂ : ContractionDeriv rs L₂ P₂)
      (hdisj : ∀ i, i ∈ L₁ → i ∉ L₂) :
      ContractionDeriv rs (L₁ ++ L₂) (mergePorts P₁ P₂)
  | project {L : List (Fin rs.length)} {P : List Nat}
      (d : ContractionDeriv rs L P) (x : Nat)
      (hlive : x ∈ P)
      (hclosed : ∀ i : Fin rs.length, i ∉ L → x ∉ reportPortList (rs.get i)) :
      ContractionDeriv rs L (removePort P x)

def ContractionDeriv.toCountDeriv {rs : List (Report Nat)}
    {L : List (Fin rs.length)} {P : List Nat} :
    ContractionDeriv rs L P → CountDeriv rs
  | .leaf i => .init (rs.get i) (List.get_mem rs i)
  | .combine d₁ d₂ _ => .combine d₁.toCountDeriv d₂.toCountDeriv
  | .project d x _ _ => .project d.toCountDeriv x

/-- The type-level live-port index `P` coincides identically with `d.toCountDeriv.ports`. -/
theorem ContractionDeriv.ports_eq {rs : List (Report Nat)}
    {L : List (Fin rs.length)} {P : List Nat} (d : ContractionDeriv rs L P) :
    d.toCountDeriv.ports = P := by
  induction d with
  | leaf i => rfl
  | combine _ _ _ ih₁ ih₂ => simp [ContractionDeriv.toCountDeriv, CountDeriv.ports, ih₁, ih₂]
  | project _ _ _ _ ih => simp [ContractionDeriv.toCountDeriv, CountDeriv.ports, ih]

theorem ContractionDeriv.leaves_nodup {rs : List (Report Nat)}
    {L : List (Fin rs.length)} {P : List Nat}
    (d : ContractionDeriv rs L P) : L.Nodup := by
  induction d with
  | leaf i => simp
  | combine d₁ d₂ hdisj ih₁ ih₂ =>
    rw [List.nodup_append]
    exact ⟨ih₁, ih₂, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  | project _ _ _ _ ih => exact ih

/-- Eliminated interior variables accumulated along a `ContractionDeriv` tree. -/
def ContractionDeriv.elimVars {rs : List (Report Nat)}
    {L : List (Fin rs.length)} {P : List Nat} :
    ContractionDeriv rs L P → List Nat
  | .leaf _ => []
  | .combine d₁ d₂ _ => d₁.elimVars ++ d₂.elimVars
  | .project d x _ _ => x :: d.elimVars

/-- Exact indicator weight of the absorbed report occurrences `L` at assignment `ρ`. -/
def absorbedWeight (rs : List (Report Nat)) (L : List (Fin rs.length)) (ρ : Nat → Bool) : Nat :=
  match L with
  | [] => 1
  | i :: is =>
    (if mixedBit (ρ (rs.get i).anchor) (ρ (rs.get i).left) (ρ (rs.get i).right) then 1 else 0) *
      absorbedWeight rs is ρ

theorem absorbedWeight_append (rs : List (Report Nat)) (L₁ L₂ : List (Fin rs.length))
    (ρ : Nat → Bool) :
    absorbedWeight rs (L₁ ++ L₂) ρ = absorbedWeight rs L₁ ρ * absorbedWeight rs L₂ ρ := by
  induction L₁ with
  | nil => simp [absorbedWeight]
  | cons i is ih =>
    simp only [List.cons_append, absorbedWeight, ih, Nat.mul_assoc]

theorem absorbedWeight_upd_unused (rs : List (Report Nat)) (L : List (Fin rs.length))
    (ρ : Nat → Bool) (x : Nat) (v : Bool)
    (hun : ∀ i ∈ L, x ∉ reportPortList (rs.get i)) :
    absorbedWeight rs L (updPort ρ x v) = absorbedWeight rs L ρ := by
  induction L with
  | nil => rfl
  | cons i is ih =>
    have hi : x ∉ reportPortList (rs.get i) := hun i (List.mem_cons_self ..)
    have ha : updPort ρ x v (rs.get i).anchor = ρ (rs.get i).anchor := by
      unfold updPort
      rw [if_neg (fun (heq : (rs.get i).anchor = x) =>
        hi (heq ▸ List.mem_cons_self ..))]
    have hl : updPort ρ x v (rs.get i).left = ρ (rs.get i).left := by
      unfold updPort
      rw [if_neg (fun (heq : (rs.get i).left = x) =>
        hi (heq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)))]
    have hr : updPort ρ x v (rs.get i).right = ρ (rs.get i).right := by
      unfold updPort
      rw [if_neg (fun (heq : (rs.get i).right = x) =>
        hi (heq ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))]
    simp only [absorbedWeight, ha, hl, hr,
      ih (fun j hj => hun j (List.mem_cons_of_mem i hj))]

private theorem absorbedWeight_congr (rs : List (Report Nat)) (L : List (Fin rs.length))
    (σ τ : Nat → Bool)
    (h : ∀ i ∈ L, absorbedWeight rs [i] σ = absorbedWeight rs [i] τ) :
    absorbedWeight rs L σ = absorbedWeight rs L τ := by
  induction L with
  | nil => rfl
  | cons i is ih =>
    have hi := h i (List.mem_cons_self ..)
    simp only [absorbedWeight, Nat.mul_one] at hi
    simp only [absorbedWeight, hi, ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

/-- Marginal summation over an explicit list of eliminated variables `E`. -/
def marginalSum (E : List Nat) (f : (Nat → Bool) → Nat) (ρ : Nat → Bool) : Nat :=
  match E with
  | [] => f ρ
  | x :: xs => marginalSum xs f (updPort ρ x false) + marginalSum xs f (updPort ρ x true)

private theorem updPort_comm {ρ : Nat → Bool} {x y : Nat} (hne : x ≠ y) (u v : Bool) :
    updPort (updPort ρ x u) y v = updPort (updPort ρ y v) x u := by
  funext p
  unfold updPort
  by_cases hpy : p = y
  · subst hpy
    rw [if_pos rfl, if_neg (Ne.symm hne), if_pos rfl]
  · rw [if_neg hpy]
    by_cases hpx : p = x
    · subst hpx; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hpx, if_neg hpy, if_neg hpx]

private theorem marginalSum_mul_const_left (E : List Nat) (c : Nat)
    (g : (Nat → Bool) → Nat) (ρ : Nat → Bool) :
    marginalSum E (fun τ => c * g τ) ρ = c * marginalSum E g ρ := by
  induction E generalizing ρ with
  | nil => rfl
  | cons x xs ih =>
    simp only [marginalSum, ih, Nat.mul_add]

private theorem marginalSum_congr (E : List Nat) (f₁ f₂ : (Nat → Bool) → Nat)
    (h : ∀ τ, f₁ τ = f₂ τ) (ρ : Nat → Bool) :
    marginalSum E f₁ ρ = marginalSum E f₂ ρ := by
  induction E generalizing ρ with
  | nil => exact h ρ
  | cons x xs ih => simp only [marginalSum, ih]

private theorem marginalSum_upd_unused (E : List Nat) (y : Nat) (f : (Nat → Bool) → Nat)
    (hunused : ∀ τ v, f (updPort τ y v) = f τ)
    (hy : y ∉ E) (ρ : Nat → Bool) (v : Bool) :
    marginalSum E f (updPort ρ y v) = marginalSum E f ρ := by
  induction E generalizing ρ with
  | nil => exact hunused ρ v
  | cons x xs ih =>
    have hxy : x ≠ y := fun heq => hy (heq ▸ List.mem_cons_self ..)
    have hyxs : y ∉ xs := fun hm => hy (List.mem_cons_of_mem x hm)
    simp only [marginalSum]
    rw [updPort_comm (Ne.symm hxy) v false, updPort_comm (Ne.symm hxy) v true,
      ih hyxs (updPort ρ x false), ih hyxs (updPort ρ x true)]

/-- Every live port or eliminated variable of `d` occurs in at least one absorbed report of `L`. -/
theorem ContractionDeriv.port_origin {rs : List (Report Nat)}
    {L : List (Fin rs.length)} {P : List Nat} (d : ContractionDeriv rs L P) :
    ∀ p, (p ∈ P ∨ p ∈ d.elimVars) → ∃ i ∈ L, p ∈ reportPortList (rs.get i) := by
  induction d with
  | leaf i =>
    intro p hp
    rcases hp with hpP | hpE
    · exact ⟨i, List.mem_singleton_self _, hpP⟩
    · exact nomatch hpE
  | combine d₁ d₂ _ ih₁ ih₂ =>
    intro p hp
    rcases hp with hpP | hpE
    · rcases mem_mergePorts_iff.mp hpP with h1 | h2
      · obtain ⟨i, hi, hpi⟩ := ih₁ p (Or.inl h1)
        exact ⟨i, List.mem_append_left _ hi, hpi⟩
      · obtain ⟨i, hi, hpi⟩ := ih₂ p (Or.inl h2)
        exact ⟨i, List.mem_append_right _ hi, hpi⟩
    · rcases List.mem_append.mp hpE with h1 | h2
      · obtain ⟨i, hi, hpi⟩ := ih₁ p (Or.inr h1)
        exact ⟨i, List.mem_append_left _ hi, hpi⟩
      · obtain ⟨i, hi, hpi⟩ := ih₂ p (Or.inr h2)
        exact ⟨i, List.mem_append_right _ hi, hpi⟩
  | project d x hlive _ ih =>
    intro p hp
    rcases hp with hpP | hpE
    · exact ih p (Or.inl (mem_removePort_iff.mp hpP).1)
    · rcases List.mem_cons.mp hpE with rfl | hrest
      · exact ih p (Or.inl hlive)
      · exact ih p (Or.inr hrest)

/-- Every variable eliminated inside `d` is closed outside `L`: it occurs in no report `i ∉ L`. -/
theorem ContractionDeriv.elim_closed {rs : List (Report Nat)}
    {L : List (Fin rs.length)} {P : List Nat} (d : ContractionDeriv rs L P) :
    ∀ x ∈ d.elimVars, ∀ i : Fin rs.length, i ∉ L → x ∉ reportPortList (rs.get i) := by
  induction d with
  | leaf _ => intro _ hx; exact nomatch hx
  | combine d₁ d₂ _ ih₁ ih₂ =>
    intro x hx i hi
    rcases List.mem_append.mp hx with h1 | h2
    · exact ih₁ x h1 i (fun hm => hi (List.mem_append_left _ hm))
    · exact ih₂ x h2 i (fun hm => hi (List.mem_append_right _ hm))
  | project d y _ hclosed ih =>
    intro x hx i hi
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact hclosed i hi
    · exact ih x hrest i hi

/-- Eliminated variables are duplicate-free and disjoint from the remaining live ports `P`. -/
theorem ContractionDeriv.elimVars_nodup_and_disjoint {rs : List (Report Nat)}
    {L : List (Fin rs.length)} {P : List Nat} (d : ContractionDeriv rs L P) :
    d.elimVars.Nodup ∧ (∀ x ∈ d.elimVars, x ∉ P) := by
  induction d with
  | leaf _ => exact ⟨List.nodup_nil, fun _ hx => nomatch hx⟩
  | @combine L₁ L₂ P₁ P₂ d₁ d₂ hdisj ih₁ ih₂ =>
    simp only [ContractionDeriv.elimVars]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨ih₁.1, ih₂.1, fun a ha b hb hab => ?_⟩
      subst hab
      obtain ⟨j, hj, hpj⟩ := d₂.port_origin a (Or.inr hb)
      exact d₁.elim_closed a ha j (fun hj₁ => hdisj j hj₁ hj) hpj
    · intro x hx hp
      rcases List.mem_append.mp hx with h1 | h2
      · rcases mem_mergePorts_iff.mp hp with hp₁ | hp₂
        · exact ih₁.2 x h1 hp₁
        · obtain ⟨j, hj, hpj⟩ := d₂.port_origin x (Or.inl hp₂)
          exact d₁.elim_closed x h1 j (fun hj₁ => hdisj j hj₁ hj) hpj
      · rcases mem_mergePorts_iff.mp hp with hp₁ | hp₂
        · obtain ⟨i, hi, hpi⟩ := d₁.port_origin x (Or.inl hp₁)
          exact d₂.elim_closed x h2 i (hdisj i hi) hpi
        · exact ih₂.2 x h2 hp₂
  | project d x hlive _ ih =>
    simp only [ContractionDeriv.elimVars]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun hx => ih.2 x hx hlive, ih.1⟩
    · intro y hy hp
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact (mem_removePort_iff.mp hp).2 rfl
      · exact ih.2 y hrest (mem_removePort_iff.mp hp).1

/-- **Exact Marginalization Invariant (`ContractionDeriv`):**
    With live-port indexing (`hlive : x ∈ P`), every `ContractionDeriv` node evaluates to the
    exact marginal sum of the indicator product of its absorbed reports `L` over precisely its
    duplicate-free list `d.elimVars` of eliminated interior variables. -/
theorem contractionDeriv_eval_eq_marginal {rs : List (Report Nat)}
    {L : List (Fin rs.length)} {P : List Nat} (d : ContractionDeriv rs L P) (ρ : Nat → Bool) :
    d.toCountDeriv.eval ρ = marginalSum d.elimVars (absorbedWeight rs L) ρ := by
  induction d generalizing ρ with
  | leaf i =>
    simp [ContractionDeriv.toCountDeriv, ContractionDeriv.elimVars,
      CountDeriv.eval, marginalSum, absorbedWeight]
  | @combine L₁ L₂ P₁ P₂ d₁ d₂ hdisj ih₁ ih₂ =>
    simp only [ContractionDeriv.toCountDeriv, ContractionDeriv.elimVars, CountDeriv.eval, ih₁, ih₂]
    have hdisjE : ∀ x ∈ d₁.elimVars, ∀ y ∈ d₂.elimVars, x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      obtain ⟨j, hj, hpj⟩ := d₂.port_origin x (Or.inr hy)
      exact d₁.elim_closed x hx j (fun hj₁ => hdisj j hj₁ hj) hpj
    have h1unused : ∀ y ∈ d₂.elimVars, ∀ i ∈ L₁, y ∉ reportPortList (rs.get i) :=
      fun y hy i hi => d₂.elim_closed y hy i (hdisj i hi)
    have h2unused : ∀ x ∈ d₁.elimVars, ∀ j ∈ L₂, x ∉ reportPortList (rs.get j) :=
      fun x hx j hj => d₁.elim_closed x hx j (fun hj₁ => hdisj j hj₁ hj)
    have hbilin : ∀ (E₁ E₂ : List Nat) (τ : Nat → Bool),
        (∀ x ∈ E₁, ∀ y ∈ E₂, x ≠ y) →
        (∀ y ∈ E₂, ∀ i ∈ L₁, y ∉ reportPortList (rs.get i)) →
        (∀ x ∈ E₁, ∀ j ∈ L₂, x ∉ reportPortList (rs.get j)) →
        marginalSum E₁ (absorbedWeight rs L₁) τ * marginalSum E₂ (absorbedWeight rs L₂) τ =
          marginalSum (E₁ ++ E₂) (absorbedWeight rs (L₁ ++ L₂)) τ := by
      intro E₁
      induction E₁ with
      | nil =>
        intro E₂ τ _ hu₁ _
        simp only [List.nil_append, marginalSum]
        have hstep : marginalSum E₂ (absorbedWeight rs (L₁ ++ L₂)) τ =
            marginalSum E₂ (fun σ => absorbedWeight rs L₁ τ * absorbedWeight rs L₂ σ) τ := by
          have haux : ∀ (Es : List Nat) (σ : Nat → Bool),
              (∀ y ∈ Es, ∀ i ∈ L₁, y ∉ reportPortList (rs.get i)) →
              (∀ i ∈ L₁, absorbedWeight rs [i] σ = absorbedWeight rs [i] τ) →
              marginalSum Es (absorbedWeight rs (L₁ ++ L₂)) σ =
                marginalSum Es (fun ω => absorbedWeight rs L₁ τ * absorbedWeight rs L₂ ω) σ := by
            intro Es
            induction Es with
            | nil =>
              intro σ _ heqL₁
              simp only [marginalSum, absorbedWeight_append, absorbedWeight_congr rs L₁ σ τ heqL₁]
            | cons y ys ihy =>
              intro σ huys heqL₁
              simp only [marginalSum]
              have hupdL₁ : ∀ b : Bool, ∀ i ∈ L₁,
                  absorbedWeight rs [i] (updPort σ y b) = absorbedWeight rs [i] τ := by
                intro b i hi
                rw [absorbedWeight_upd_unused rs [i] σ y b (fun j hj => by
                  have hji : j = i := List.mem_singleton.mp hj
                  subst hji
                  exact huys y (List.mem_cons_self ..) j hi)]
                exact heqL₁ i hi
              rw [ihy (updPort σ y false) (fun z hz => huys z (List.mem_cons_of_mem y hz)) (hupdL₁ false),
                  ihy (updPort σ y true) (fun z hz => huys z (List.mem_cons_of_mem y hz)) (hupdL₁ true)]
          exact haux E₂ τ hu₁ (fun _ _ => rfl)
        rw [hstep, marginalSum_mul_const_left]
      | cons x xs ihx =>
        intro E₂ τ hneE hu₁ hu₂
        simp only [List.cons_append, marginalSum, Nat.add_mul]
        have hE₂_x : ∀ b : Bool,
            marginalSum E₂ (absorbedWeight rs L₂) τ =
              marginalSum E₂ (absorbedWeight rs L₂) (updPort τ x b) := by
          intro b
          symm
          apply marginalSum_upd_unused E₂ x (absorbedWeight rs L₂)
          · intro ω v
            exact absorbedWeight_upd_unused rs L₂ ω x v
              (hu₂ x (List.mem_cons_self ..))
          · exact fun hxE₂ => hneE x (List.mem_cons_self ..) x hxE₂ rfl
        rw [hE₂_x false,
            ihx E₂ (updPort τ x false)
              (fun a ha y hy => hneE a (List.mem_cons_of_mem x ha) y hy)
              hu₁
              (fun a ha => hu₂ a (List.mem_cons_of_mem x ha))]
        have hswitch : marginalSum E₂ (absorbedWeight rs L₂) (updPort τ x false) =
            marginalSum E₂ (absorbedWeight rs L₂) (updPort τ x true) := by
          rw [← hE₂_x false, hE₂_x true]
        rw [hswitch,
            ihx E₂ (updPort τ x true)
              (fun a ha y hy => hneE a (List.mem_cons_of_mem x ha) y hy)
              hu₁
              (fun a ha => hu₂ a (List.mem_cons_of_mem x ha))]
    exact hbilin d₁.elimVars d₂.elimVars ρ hdisjE h1unused h2unused
  | project d x _ _ ih =>
    simp only [ContractionDeriv.toCountDeriv, ContractionDeriv.elimVars,
      CountDeriv.eval, marginalSum, ih]

/-- **Double-Projection Counterexample & Live-Port Guard Witness (§2.1):**
    On the single report `NAE(0, 1, 2)`:
    - Unrestricted `CountDeriv` projecting port `2` once yields `(1, 2, 2, 1)` on boundary `00, 01, 10, 11`,
      and projecting `2` a second time yields `(2, 4, 4, 2)` and total `12 ≠ 6`.
    - Live-port-indexed `ContractionDeriv` permits the first projection (`2 ∈ [0, 1, 2]`), after which
      `2 ∉ removePort [0, 1, 2] 2 = [0, 1]`, blocking any second projection of `2`, and the complete
      live-port contraction of `0, 1, 2` evaluates to the exact model count `6`. -/
theorem double_projection_guard_and_overcount_witness :
    let r0 : Report Nat := ⟨0, 1, 2⟩
    let dInit : CountDeriv [r0] := .init r0 (List.mem_singleton_self _)
    let dOnce : CountDeriv [r0] := .project dInit 2
    let dTwice : CountDeriv [r0] := .project dOnce 2
    let dTotalBad : CountDeriv [r0] := .project (.project dTwice 1) 0
    let cLeaf : ContractionDeriv [r0] [⟨0, by decide⟩] [0, 1, 2] := .leaf ⟨0, by decide⟩
    let cOnce : ContractionDeriv [r0] [⟨0, by decide⟩] (removePort [0, 1, 2] 2) :=
      .project cLeaf 2 (by decide) (fun i hi => by
        match i with | ⟨0, _⟩ => exact False.elim (hi (List.mem_singleton_self _)))
    let cFull : ContractionDeriv [r0] [⟨0, by decide⟩]
        (removePort (removePort (removePort [0, 1, 2] 2) 1) 0) :=
      .project (.project cOnce 1 (by decide) (fun i hi => by
        match i with | ⟨0, _⟩ => exact False.elim (hi (List.mem_singleton_self _))))
        0 (by decide) (fun i hi => by
        match i with | ⟨0, _⟩ => exact False.elim (hi (List.mem_singleton_self _)))
    (dOnce.eval (fun _ => false) = 1 ∧
     dOnce.eval (fun p => p == 1) = 2 ∧
     dOnce.eval (fun p => p == 0) = 2 ∧
     dOnce.eval (fun _ => true) = 1) ∧
    (dTwice.eval (fun _ => false) = 2 ∧
     dTwice.eval (fun p => p == 1) = 4 ∧
     dTwice.eval (fun p => p == 0) = 4 ∧
     dTwice.eval (fun _ => true) = 2) ∧
    dTotalBad.eval (fun _ => false) = 12 ∧
    (2 ∉ removePort [0, 1, 2] 2) ∧
    cFull.toCountDeriv.eval (fun _ => false) = 6 := by
  decide

/-- **Vertex-Boundary Inclusion:** Every port `p` occurring in both a report inside `L` and a
    report outside `L` cannot have been projected out inside `d`, so `p ∈ d.toCountDeriv.ports`. -/
theorem shared_port_mem_ports {rs : List (Report Nat)}
    {L : List (Fin rs.length)} {P : List Nat}
    (d : ContractionDeriv rs L P) {i j : Fin rs.length} {p : Nat}
    (hi : i ∈ L) (hj : j ∉ L)
    (hpi : p ∈ reportPortList (rs.get i)) (hpj : p ∈ reportPortList (rs.get j)) :
    p ∈ d.toCountDeriv.ports := by
  induction d with
  | leaf k =>
    have hik : i = k := List.mem_singleton.mp hi
    subst hik
    exact hpi
  | combine d₁ d₂ hdisj ih₁ ih₂ =>
    have hj₁ : j ∉ _ := fun hm => hj (List.mem_append_left _ hm)
    have hj₂ : j ∉ _ := fun hm => hj (List.mem_append_right _ hm)
    rcases List.mem_append.mp hi with hi₁ | hi₂
    · exact mem_mergePorts_left (ih₁ hi₁ hj₁)
    · exact mem_mergePorts_right (ih₂ hi₂ hj₂)
  | project d x _ hclosed ih =>
    have hmem := ih hi hj
    have hne : p ≠ x := fun heq => hclosed j hj (heq ▸ hpj)
    exact mem_removePort_iff.mpr ⟨hmem, hne⟩

/-- **1/3–2/3 Balanced Tree Separator Lemma:** For any `M ≥ 2` and any `ContractionDeriv rs L P` with
    `M ≤ 3 * L.length`, there exists a subtree `u` absorbing `L'` with
    `M ≤ 3 * L'.length ∧ 3 * L'.length ≤ 2 * M`, whose port arity and entry count lie within
    `d.toCountDeriv.peakArity` and `d.toCountDeriv.totalEntries`. -/
theorem contraction_balanced_subtree {rs : List (Report Nat)} (M : Nat) (hM : 2 ≤ M) :
    ∀ {L : List (Fin rs.length)} {P : List Nat} (d : ContractionDeriv rs L P),
      M ≤ 3 * L.length →
      ∃ (L' : List (Fin rs.length)) (P' : List Nat) (u : ContractionDeriv rs L' P'),
        M ≤ 3 * L'.length ∧ 3 * L'.length ≤ 2 * M ∧
        u.toCountDeriv.ports.length ≤ d.toCountDeriv.peakArity ∧
        2 ^ u.toCountDeriv.ports.length ≤ d.toCountDeriv.totalEntries := by
  intro L P d hbig
  induction d with
  | leaf i =>
    have h1 : ([i] : List (Fin rs.length)).length = 1 := rfl
    rw [h1] at hbig
    refine ⟨[i], _, .leaf i, hbig, by omega,
      countDeriv_ports_le_peakArity _, countDeriv_pow_ports_le_totalEntries _⟩
  | @combine L₁ L₂ P₁ P₂ d₁ d₂ hdisj ih₁ ih₂ =>
    by_cases hok : 3 * (L₁ ++ L₂).length ≤ 2 * M
    · refine ⟨L₁ ++ L₂, _, .combine d₁ d₂ hdisj, hbig, hok,
        countDeriv_ports_le_peakArity _, countDeriv_pow_ports_le_totalEntries _⟩
    · have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
      by_cases h1 : M ≤ 3 * L₁.length
      · obtain ⟨L', P', u, hlo, hhi, hpk, hent⟩ := ih₁ h1
        refine ⟨L', P', u, hlo, hhi, ?_, ?_⟩
        · have hm1 : d₁.toCountDeriv.peakArity ≤ (CountDeriv.combine d₁.toCountDeriv d₂.toCountDeriv).peakArity :=
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
          exact Nat.le_trans hpk hm1
        · have hm2 : d₁.toCountDeriv.totalEntries ≤ (CountDeriv.combine d₁.toCountDeriv d₂.toCountDeriv).totalEntries := by
            change d₁.toCountDeriv.totalEntries ≤
              2 ^ (mergePorts d₁.toCountDeriv.ports d₂.toCountDeriv.ports).length +
              d₁.toCountDeriv.totalEntries + d₂.toCountDeriv.totalEntries
            exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
          exact Nat.le_trans hent hm2
      · have h2 : M ≤ 3 * L₂.length := by omega
        obtain ⟨L', P', u, hlo, hhi, hpk, hent⟩ := ih₂ h2
        refine ⟨L', P', u, hlo, hhi, ?_, ?_⟩
        · have hm1 : d₂.toCountDeriv.peakArity ≤ (CountDeriv.combine d₁.toCountDeriv d₂.toCountDeriv).peakArity :=
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
          exact Nat.le_trans hpk hm1
        · have hm2 : d₂.toCountDeriv.totalEntries ≤ (CountDeriv.combine d₁.toCountDeriv d₂.toCountDeriv).totalEntries := by
            change d₂.toCountDeriv.totalEntries ≤
              2 ^ (mergePorts d₁.toCountDeriv.ports d₂.toCountDeriv.ports).length +
              d₁.toCountDeriv.totalEntries + d₂.toCountDeriv.totalEntries
            exact Nat.le_add_left _ _
          exact Nat.le_trans hent hm2
  | project d x _ _ ih =>
    obtain ⟨L', P', u, hlo, hhi, hpk, hent⟩ := ih hbig
    refine ⟨L', P', u, hlo, hhi, ?_, ?_⟩
    · exact Nat.le_trans hpk (Nat.le_max_right _ _)
    · have hm : d.toCountDeriv.totalEntries ≤ (CountDeriv.project d.toCountDeriv x).totalEntries := by
        change d.toCountDeriv.totalEntries ≤
          2 ^ (removePort d.toCountDeriv.ports x).length + d.toCountDeriv.totalEntries
        exact Nat.le_add_left _ _
      exact Nat.le_trans hent hm

/-- Exact port boundary predicate: `p` connects some report in `L` to some report outside `L`. -/
def IsBoundaryPort (rs : List (Report Nat)) (L : List (Fin rs.length)) (p : Nat) : Prop :=
  (∃ i, i ∈ L ∧ p ∈ reportPortList (rs.get i)) ∧
  (∃ j, j ∉ L ∧ p ∈ reportPortList (rs.get j))

/-- **Balanced-Vertex-Cut / Treewidth Lower Bound on Complete `ContractionDeriv`:**
    If every balanced report subset `L` (`rs.length ≤ 3 * |L| ≤ 2 * rs.length`) admits a
    duplicate-free list of at least `b` boundary ports, then EVERY complete `ContractionDeriv`
    absorbing all reports of `rs` has `peakArity ≥ b` and `totalEntries ≥ 2 ^ b`. -/
theorem contraction_lower_bound_of_balanced_boundary {rs : List (Report Nat)}
    (hge2 : 2 ≤ rs.length) (b : Nat)
    (hcut : ∀ L : List (Fin rs.length), L.Nodup →
      rs.length ≤ 3 * L.length → 3 * L.length ≤ 2 * rs.length →
      ∃ B : List Nat, B.Nodup ∧ b ≤ B.length ∧ ∀ p ∈ B, IsBoundaryPort rs L p)
    {Lall : List (Fin rs.length)} {Pall : List Nat} (d : ContractionDeriv rs Lall Pall)
    (hcomp : ∀ i : Fin rs.length, i ∈ Lall) :
    b ≤ d.toCountDeriv.peakArity ∧ 2 ^ b ≤ d.toCountDeriv.totalEntries := by
  have hLlen : rs.length ≤ Lall.length := by
    have h1 := nodup_subset_length (List.finRange rs.length) Lall (List.nodup_finRange _)
      (fun i _ => hcomp i)
    rw [List.length_finRange] at h1
    exact h1
  have hbig : rs.length ≤ 3 * Lall.length := by omega
  obtain ⟨L', P', u, hlo, hhi, hpk, hent⟩ := contraction_balanced_subtree rs.length hge2 d hbig
  obtain ⟨B, hBnd, hBlen, hBbd⟩ := hcut L' u.leaves_nodup hlo hhi
  have hsub : ∀ p ∈ B, p ∈ u.toCountDeriv.ports := by
    intro p hp
    obtain ⟨⟨i, hi, hpi⟩, ⟨j, hj, hpj⟩⟩ := hBbd p hp
    exact shared_port_mem_ports u hi hj hpi hpj
  have hle_ports : B.length ≤ u.toCountDeriv.ports.length :=
    nodup_subset_length B u.toCountDeriv.ports hBnd hsub
  have hb_ports : b ≤ u.toCountDeriv.ports.length := Nat.le_trans hBlen hle_ports
  refine ⟨Nat.le_trans hb_ports hpk,
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hb_ports) hent⟩

/-! ## Part 2b. Graph-Assembly Balanced Boundary Lifting (for `ExplicitExpanderFamily`) -/

/-- Check over all `2^10 = 1024` report subsets of `ag23TenPatch`: every nonempty proper subset
    shares at least one **private interior** port (`2..8`) with its complement. -/
private def ag23TenFinReports : List (Report (Fin 9)) :=
  ag23TenPatch (0 : Fin 9) 1 2 3 4 5 6 7 8

private def ag23TenFinGet (i : Fin 10) : Report (Fin 9) :=
  ag23TenFinReports.get ⟨i.val, i.isLt⟩

private def ag23InteriorSplitCheck : Bool :=
  (List.finRange 1024).all fun mask =>
    if mask.val == 0 || mask.val == 1023 then true
    else
      (List.finRange 7).any fun slot =>
        let p : Fin 9 := ⟨slot.val + 2, by omega⟩
        let inMask := (List.finRange 10).any fun idx =>
          mask.val.testBit idx.val &&
          let r := ag23TenFinGet idx
          (r.anchor == p || r.left == p || r.right == p)
        let outMask := (List.finRange 10).any fun idx =>
          !(mask.val.testBit idx.val) &&
          let r := ag23TenFinGet idx
          (r.anchor == p || r.left == p || r.right == p)
        inMask && outMask

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem ag23InteriorSplitCheck_true : ag23InteriorSplitCheck = true := by decide +kernel

private def fin10MaskOf (f : Fin 10 → Bool) : Fin 1024 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
   (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) +
   (if f 6 then 64 else 0) + (if f 7 then 128 else 0) + (if f 8 then 256 else 0) +
   (if f 9 then 512 else 0), by
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;>
    cases f 5 <;> cases f 6 <;> cases f 7 <;> cases f 8 <;> cases f 9 <;> decide⟩

private theorem testBit_fin10MaskOf (f : Fin 10 → Bool) (j : Fin 10) :
    (fin10MaskOf f).val.testBit j.val = f j := by
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (j : Fin 10),
      (((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
        (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
        (if b9 then 512 else 0)).testBit j.val) =
      (match j with
        | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4
        | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7 | ⟨8, _⟩ => b8 | ⟨9, _⟩ => b9) := by
    decide +kernel
  have hb := hbit (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) j
  unfold fin10MaskOf; dsimp only; rw [hb]
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
  | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl

/-- Any nonempty proper subset of the 10 reports of `ag23TenPatch` shares at least one private
    interior port (`slot : Fin 7`, corresponding to ports `2..8`) with its complement. -/
theorem ag23Ten_interior_connected (f : Fin 10 → Bool)
    (hi : ∃ i : Fin 10, f i = true) (ho : ∃ j : Fin 10, f j = false) :
    ∃ (slot : Fin 7) (i j : Fin 10),
      f i = true ∧ f j = false ∧
      let p : Fin 9 := ⟨slot.val + 2, by omega⟩
      let ri := ag23TenFinGet i
      let rj := ag23TenFinGet j
      (ri.anchor = p ∨ ri.left = p ∨ ri.right = p) ∧
      (rj.anchor = p ∨ rj.left = p ∨ rj.right = p) := by
  have hall := List.all_eq_true.mp ag23InteriorSplitCheck_true (fin10MaskOf f) (List.mem_finRange _)
  dsimp only at hall
  have hne0 : (fin10MaskOf f).val ≠ 0 := by
    intro hz
    obtain ⟨i, hfi⟩ := hi
    have hb := testBit_fin10MaskOf f i
    rw [hz] at hb
    simp [hfi] at hb
  have hne1023 : (fin10MaskOf f).val ≠ 1023 := by
    intro hfull
    obtain ⟨j, hfj⟩ := ho
    have hb := testBit_fin10MaskOf f j
    rw [hfull] at hb
    have ht : ∀ k : Fin 10, (1023 : Nat).testBit k.val = true := by decide
    rw [ht j, hfj] at hb
    exact Bool.noConfusion hb
  have hcond : (((fin10MaskOf f).val == 0) || ((fin10MaskOf f).val == 1023)) = false := by
    rw [Bool.or_eq_false_iff]
    exact ⟨beq_false_of_ne hne0, beq_false_of_ne hne1023⟩
  rw [hcond] at hall
  simp only [Bool.false_eq_true, if_false] at hall
  obtain ⟨slot, _, hslot⟩ := List.any_eq_true.mp hall
  rw [Bool.and_eq_true] at hslot
  obtain ⟨i, _, hi'⟩ := List.any_eq_true.mp hslot.1
  obtain ⟨j, _, hj'⟩ := List.any_eq_true.mp hslot.2
  rw [Bool.and_eq_true, testBit_fin10MaskOf] at hi'
  rw [Bool.and_eq_true, testBit_fin10MaskOf] at hj'
  have hfj : f j = false := by
    cases h : f j with
    | false => rfl
    | true => rw [h] at hj'; exact Bool.noConfusion hj'.1
  refine ⟨slot, i, j, hi'.1, hfj, ?_, ?_⟩
  · rcases Bool.or_eq_true _ _ |>.mp hi'.2 with h12 | h3
    · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
      · exact Or.inl (beq_iff_eq.mp h1)
      · exact Or.inr (Or.inl (beq_iff_eq.mp h2))
    · exact Or.inr (Or.inr (beq_iff_eq.mp h3))
  · rcases Bool.or_eq_true _ _ |>.mp hj'.2 with h12 | h3
    · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
      · exact Or.inl (beq_iff_eq.mp h1)
      · exact Or.inr (Or.inl (beq_iff_eq.mp h2))
    · exact Or.inr (Or.inr (beq_iff_eq.mp h3))

/-- Numeric encoding of `GraphPort n E` into `Nat` (`vertex v ↦ v.val`,
    `interior e slot ↦ n + 7 * e.val + slot.val`), so `graphAssembly` maps injectively into
    `List (Report Nat)` for `CountDeriv` / `ContractionDeriv`. -/
def graphPortNat {n E : Nat} : GraphPort n E → Nat
  | .vertex v => v.val
  | .interior e slot => n + 7 * e.val + slot.val

theorem graphPortNat_injective {n E : Nat} : Function.Injective (graphPortNat (n := n) (E := E)) := by
  intro p₁ p₂ h
  cases p₁ with
  | vertex v₁ =>
    cases p₂ with
    | vertex v₂ =>
      dsimp only [graphPortNat] at h
      exact congrArg GraphPort.vertex (Fin.ext h)
    | interior e₂ s₂ =>
      dsimp only [graphPortNat] at h
      have hv₁ := v₁.isLt
      omega
  | interior e₁ s₁ =>
    cases p₂ with
    | vertex v₂ =>
      dsimp only [graphPortNat] at h
      have hv₂ := v₂.isLt
      omega
    | interior e₂ s₂ =>
      dsimp only [graphPortNat] at h
      have hs₁ := s₁.isLt
      have hs₂ := s₂.isLt
      have he : e₁.val = e₂.val := by omega
      have hs : s₁.val = s₂.val := by omega
      rw [Fin.ext he, Fin.ext hs]

/-- `Nat`-port version of `graphAssembly edges` (length `10 * edges.length`). -/
def graphAssemblyNat {n : Nat} (edges : List (Fin n × Fin n)) : List (Report Nat) :=
  (graphAssembly edges).map fun r => ⟨graphPortNat r.anchor, graphPortNat r.left, graphPortNat r.right⟩

theorem graphAssemblyNat_length {n : Nat} (edges : List (Fin n × Fin n)) :
    (graphAssemblyNat edges).length = 10 * edges.length := by
  unfold graphAssemblyNat graphAssembly
  rw [List.length_map]
  have hflat : ∀ (es : List (Fin edges.length)),
      (es.flatMap fun e => edgeBlockReports (edges.get e).1 (edges.get e).2 e).length = 10 * es.length := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have h10 : (edgeBlockReports (edges.get e).1 (edges.get e).2 e).length = 10 := rfl
      rw [h10]; omega
  rw [hflat, List.length_finRange]

private theorem flatMap_const_get {α β : Type} (k : Nat) (f : α → List β)
    (hlen : ∀ a, (f a).length = k) :
    ∀ (xs : List α) (i : Nat) (j : Nat) (hi : i < xs.length) (hj : j < k)
      (hidx : k * i + j < (xs.flatMap f).length),
      (xs.flatMap f).get ⟨k * i + j, hidx⟩ = (f (xs.get ⟨i, hi⟩)).get ⟨j, by rw [hlen]; exact hj⟩ := by
  intro xs
  induction xs with
  | nil => intro i _ hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons x xs ih =>
    intro i j hi hj hidx
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add] at hidx ⊢
      have hlt : j < (f x).length := by rw [hlen]; exact hj
      exact List.getElem_append_left hlt
    | succ i =>
      have hge : (f x).length ≤ k * (i + 1) + j := by rw [hlen, Nat.mul_succ]; omega
      have hsub : k * (i + 1) + j - (f x).length = k * i + j := by rw [hlen, Nat.mul_succ]; omega
      have hhi : i < xs.length := by simp only [List.length_cons] at hi; omega
      have hidx_app : k * (i + 1) + j < (f x ++ xs.flatMap f).length := by
        simpa only [List.flatMap_cons] using hidx
      have hidx' : k * i + j < (xs.flatMap f).length := by
        rw [List.length_append, hlen] at hidx_app; rw [Nat.mul_succ] at hidx_app; omega
      have hrec := ih i j hhi hj hidx'
      have hstep : ((x :: xs).flatMap f).get ⟨k * (i + 1) + j, hidx⟩ =
          (f x ++ xs.flatMap f)[k * (i + 1) + j]'hidx_app := by
        rw [List.get_eq_getElem]; simp only [List.flatMap_cons]
      rw [hstep, List.getElem_append_right hge]
      have hidx_eq : (xs.flatMap f)[k * (i + 1) + j - (f x).length]'(by rw [hsub]; exact hidx') =
          (xs.flatMap f)[k * i + j]'hidx' := by simp only [hsub]
      rw [hidx_eq]
      exact hrec

/-- Report `(10 * e + j)` of `graphAssemblyNat edges` is the `j`-th report of edge `e`'s
    `ag23TenPatch` block. -/
theorem graphAssemblyNat_get {n : Nat} (edges : List (Fin n × Fin n))
    (e : Fin edges.length) (j : Fin 10)
    (hidx : 10 * e.val + j.val < (graphAssemblyNat edges).length) :
    (graphAssemblyNat edges).get ⟨10 * e.val + j.val, hidx⟩ =
      let uv := edges.get e
      let r := ag23TenFinGet j
      ⟨graphPortNat (edgeBlockPort uv.1 uv.2 e r.anchor),
       graphPortNat (edgeBlockPort uv.1 uv.2 e r.left),
       graphPortNat (edgeBlockPort uv.1 uv.2 e r.right)⟩ := by
  unfold graphAssemblyNat
  rw [List.get_eq_getElem, List.getElem_map]
  unfold graphAssembly
  have h1 : (List.finRange edges.length).get ⟨e.val, by rw [List.length_finRange]; exact e.isLt⟩ = e := by
    simp
  have hlen_ga : ((List.finRange edges.length).flatMap fun e' =>
      edgeBlockReports (edges.get e').1 (edges.get e').2 e').length = 10 * edges.length := by
    have h := graphAssemblyNat_length edges
    unfold graphAssemblyNat graphAssembly at h
    rw [List.length_map] at h
    exact h
  have hfm := flatMap_const_get 10
    (fun e' : Fin edges.length => edgeBlockReports (edges.get e').1 (edges.get e').2 e')
    (fun _ => rfl) (List.finRange edges.length) e.val j.val
    (by rw [List.length_finRange]; exact e.isLt) j.isLt
    (by rw [hlen_ga]; rw [graphAssemblyNat_length] at hidx; exact hidx)
  change (fun r : Report (GraphPort n edges.length) =>
      Report.mk (graphPortNat r.anchor) (graphPortNat r.left) (graphPortNat r.right))
    (((List.finRange edges.length).flatMap fun e' =>
        edgeBlockReports (edges.get e').1 (edges.get e').2 e').get ⟨10 * e.val + j.val, _⟩) = _
  rw [hfm, h1]
  rcases j with ⟨j, hj⟩
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl

/-- Helper: every vertex port `u` and `v` of edge `e` appears in at least one report of edge `e`. -/
private theorem edge_endpoints_in_block {n : Nat} (edges : List (Fin n × Fin n))
    (e : Fin edges.length) :
    (∃ j : Fin 10, (edges.get e).1.val ∈ reportPortList
      ((graphAssemblyNat edges).get ⟨10 * e.val + j.val, by rw [graphAssemblyNat_length]; omega⟩)) ∧
    (∃ j : Fin 10, (edges.get e).2.val ∈ reportPortList
      ((graphAssemblyNat edges).get ⟨10 * e.val + j.val, by rw [graphAssemblyNat_length]; omega⟩)) := by
  refine ⟨⟨⟨4, by decide⟩, ?_⟩, ⟨⟨2, by decide⟩, ?_⟩⟩
  · rw [graphAssemblyNat_get]
    exact List.mem_cons_self ..
  · rw [graphAssemblyNat_get]
    exact List.mem_cons_self ..

private theorem fin_eq_of_beq {n : Nat} {a b : Fin n} (h : (a == b) = true) : a = b :=
  of_decide_eq_true h

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  decide_eq_false h

private theorem nat_beq_self (a : Nat) : (a == a) = true :=
  decide_eq_true rfl

private theorem fin_beq_self {n : Nat} (a : Fin n) : (a == a) = true :=
  decide_eq_true rfl

private theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact Bool.noConfusion h

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2 (fun a ha b hb h =>
      hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h)⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hyx ▸ hy)

private theorem filter_length_eq_finRange {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = ((List.finRange l.length).filter fun i => p (l.get i)).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hfr : List.finRange (x :: xs).length = 0 :: (List.finRange xs.length).map Fin.succ :=
      List.finRange_succ
    rw [hfr, List.filter_cons, List.filter_cons, List.filter_map]
    have h0 : (x :: xs).get 0 = x := rfl
    have hS : (fun i => p ((x :: xs).get i)) ∘ Fin.succ = fun i => p (xs.get i) := rfl
    rw [h0, hS]
    cases p x <;> simp [ih]

/-- **Graph-Assembly Balanced Boundary Lifting Theorem:**
    Let `edges` be a graph on `n ≥ 1` vertices (`E = edges.length ≥ 1`) where:
    - every vertex is incident to at most `D` edges (`1 ≤ D`),
    - `2 * E = D * n`, and
    - every vertex cut `f : Fin n → Bool` with `n ≤ 16 * vertexCount f` and
      `16 * vertexCount f ≤ 15 * n` crosses at least `cCut` edges.
    Then for EVERY balanced report subset `L` of `graphAssemblyNat edges`
    (`10 * E ≤ 3 * L.length ≤ 20 * E`), there exists a `Nodup` boundary port list `B` of size
    `≥ min (E / 12) (min (n / 16) (cCut / D))`!
    No looplessness assumption is needed. -/
theorem graphAssembly_balanced_boundary_from_cut {n D cCut : Nat}
    (edges : List (Fin n × Fin n)) (hD : 1 ≤ D) (_hEpos : 1 ≤ edges.length)
    (hdeg_le : ∀ v : Fin n, (edges.filter fun uv => decide (uv.1 = v ∨ uv.2 = v)).length ≤ D)
    (hdeg_eq : 2 * edges.length = D * n)
    (hexp : ∀ f : Fin n → Bool, n ≤ 16 * vertexCount f → 16 * vertexCount f ≤ 15 * n →
      cCut ≤ cutSize edges f)
    (L : List (Fin (graphAssemblyNat edges).length)) (hLnd : L.Nodup)
    (hLlo : (graphAssemblyNat edges).length ≤ 3 * L.length)
    (hLhi : 3 * L.length ≤ 2 * (graphAssemblyNat edges).length) :
    ∃ B : List Nat, B.Nodup ∧
      min (edges.length / 12) (min (n / 16) (cCut / D)) ≤ B.length ∧
      ∀ p ∈ B, IsBoundaryPort (graphAssemblyNat edges) L p := by
  let rs := graphAssemblyNat edges
  have hrs_len : rs.length = 10 * edges.length := graphAssemblyNat_length edges
  let inL : Fin edges.length → Fin 10 → Bool := fun e j =>
    L.contains ⟨10 * e.val + j.val, by rw [hrs_len]; omega⟩
  let isAllIn : Fin edges.length → Bool := fun e => (List.finRange 10).all fun j => inL e j
  let isAllOut : Fin edges.length → Bool := fun e => (List.finRange 10).all fun j => !(inL e j)
  let isSplit : Fin edges.length → Bool := fun e => !(isAllIn e) && !(isAllOut e)
  let splitEdges := (List.finRange edges.length).filter isSplit
  let inEdges := (List.finRange edges.length).filter isAllIn
  let outEdges := (List.finRange edges.length).filter isAllOut
  -- Constructive choice of the first matching interior slot for a split edge.
  let pickSlot (e : Fin edges.length) : Nat :=
    match (List.finRange 7).find? fun slot =>
      let p : Fin 9 := ⟨slot.val + 2, by omega⟩
      let hasI := (List.finRange 10).any fun i =>
        inL e i && let r := ag23TenFinGet i
        (r.anchor == p || r.left == p || r.right == p)
      let hasO := (List.finRange 10).any fun j =>
        !(inL e j) && let r := ag23TenFinGet j
        (r.anchor == p || r.left == p || r.right == p)
      hasI && hasO with
    | some slot => n + 7 * e.val + slot.val
    | none => n + 7 * e.val
  have hpick_valid : ∀ e ∈ splitEdges, IsBoundaryPort rs L (pickSlot e) ∧
      n + 7 * e.val ≤ pickSlot e ∧ pickSlot e < n + 7 * e.val + 7 := by
    intro e he
    have hex : ∃ slot ∈ List.finRange 7,
        (let p : Fin 9 := ⟨slot.val + 2, by omega⟩
         let hasI := (List.finRange 10).any fun i =>
           inL e i && let r := ag23TenFinGet i
           (r.anchor == p || r.left == p || r.right == p)
         let hasO := (List.finRange 10).any fun j =>
           !(inL e j) && let r := ag23TenFinGet j
           (r.anchor == p || r.left == p || r.right == p)
         hasI && hasO) = true := by
      have hsp := (List.mem_filter.mp he).2
      rw [Bool.and_eq_true] at hsp
      have hsp1 := eq_false_of_not_eq_true hsp.1
      have hsp2 := eq_false_of_not_eq_true hsp.2
      have hhasT : ∃ i : Fin 10, inL e i = true := by
        cases h : (List.finRange 10).any (fun j => inL e j) with
        | true => obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h; exact ⟨i, hi⟩
        | false =>
          exfalso
          have : isAllOut e = true := by
            unfold isAllOut; rw [List.all_eq_true]; intro j _
            cases hj : inL e j with
            | false => rfl
            | true =>
              have : (List.finRange 10).any (fun j => inL e j) = true :=
                List.any_eq_true.mpr ⟨j, List.mem_finRange j, hj⟩
              rw [this] at h; exact Bool.noConfusion h
          rw [this] at hsp2; exact Bool.noConfusion hsp2
      have hhasF : ∃ j : Fin 10, inL e j = false := by
        cases h : (List.finRange 10).any (fun j => !(inL e j)) with
        | true => obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h; exact ⟨j, eq_false_of_not_eq_true hj⟩
        | false =>
          exfalso
          have : isAllIn e = true := by
            unfold isAllIn; rw [List.all_eq_true]; intro j _
            cases hj : inL e j with
            | true => rfl
            | false =>
              have : (List.finRange 10).any (fun j => !(inL e j)) = true :=
                List.any_eq_true.mpr ⟨j, List.mem_finRange j, by rw [hj]; rfl⟩
              rw [this] at h; exact Bool.noConfusion h
          rw [this] at hsp1; exact Bool.noConfusion hsp1
      obtain ⟨s, i, j, hi, hj, hpi, hpj⟩ := ag23Ten_interior_connected (inL e) hhasT hhasF
      refine ⟨s, List.mem_finRange s, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨List.any_eq_true.mpr ⟨i, List.mem_finRange i, ?_⟩,
              List.any_eq_true.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
      · rw [Bool.and_eq_true]; refine ⟨hi, ?_⟩
        rcases hpi with h | h | h <;> simp only [h, fin_beq_self, Bool.true_or, Bool.or_true]
      · rw [Bool.and_eq_true]; refine ⟨by rw [hj]; rfl, ?_⟩
        rcases hpj with h | h | h <;> simp only [h, fin_beq_self, Bool.true_or, Bool.or_true]
    dsimp only [pickSlot]
    cases hfind : (List.finRange 7).find? (fun slot =>
      let p : Fin 9 := ⟨slot.val + 2, by omega⟩
      let hasI := (List.finRange 10).any fun i =>
        inL e i && let r := ag23TenFinGet i
        (r.anchor == p || r.left == p || r.right == p)
      let hasO := (List.finRange 10).any fun j =>
        !(inL e j) && let r := ag23TenFinGet j
        (r.anchor == p || r.left == p || r.right == p)
      hasI && hasO) with
    | none =>
      exfalso
      obtain ⟨s, hs, hpred⟩ := hex
      have hff := List.find?_eq_none.mp hfind s hs
      rw [hpred] at hff; exact hff rfl
    | some s =>
      dsimp only
      have hpred := List.find?_some hfind
      rw [Bool.and_eq_true] at hpred
      obtain ⟨i, _, hi'⟩ := List.any_eq_true.mp hpred.1
      obtain ⟨j, _, hj'⟩ := List.any_eq_true.mp hpred.2
      rw [Bool.and_eq_true] at hi' hj'
      have hfj : inL e j = false := eq_false_of_not_eq_true hj'.1
      refine ⟨⟨?_, ?_⟩, by omega, by have := s.isLt; omega⟩
      · refine ⟨⟨10 * e.val + i.val, by rw [hrs_len]; omega⟩, List.contains_iff_mem.mp hi'.1, ?_⟩
        change _ ∈ reportPortList ((graphAssemblyNat edges).get _)
        rw [graphAssemblyNat_get]
        dsimp only
        rcases Bool.or_eq_true _ _ |>.mp hi'.2 with h12 | h3
        · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
          · rw [fin_eq_of_beq h1]; exact List.mem_cons_self ..
          · rw [fin_eq_of_beq h2]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · rw [fin_eq_of_beq h3]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · refine ⟨⟨10 * e.val + j.val, by rw [hrs_len]; omega⟩, fun hm => ?_, ?_⟩
        · unfold inL at hfj; rw [List.contains_iff_mem.mpr hm] at hfj; exact Bool.noConfusion hfj
        · change _ ∈ reportPortList ((graphAssemblyNat edges).get _)
          rw [graphAssemblyNat_get]
          dsimp only
          rcases Bool.or_eq_true _ _ |>.mp hj'.2 with h12 | h3
          · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
            · rw [fin_eq_of_beq h1]; exact List.mem_cons_self ..
            · rw [fin_eq_of_beq h2]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [fin_eq_of_beq h3]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  -- Build the vertex-boundary list `Bv` and interior-boundary list `Bi`, disjoint (`< n` vs `≥ n`).
  let touchesIn : Fin n → Bool := fun v =>
    inEdges.any fun e => decide ((edges.get e).1 = v ∨ (edges.get e).2 = v)
  let touchesOut : Fin n → Bool := fun v =>
    outEdges.any fun e => decide ((edges.get e).1 = v ∨ (edges.get e).2 = v)
  let bVerts := (List.finRange n).filter fun v => touchesIn v && touchesOut v
  let Bv : List Nat := bVerts.map fun v => v.val
  let Bi : List Nat := splitEdges.map pickSlot
  have hBv_nd : Bv.Nodup := by
    have h1 : bVerts.Nodup := (List.nodup_finRange n).filter _
    exact nodup_map_of_inj_on h1 (fun a _ b _ h => Fin.ext h)
  have hBi_nd : Bi.Nodup := by
    have h1 : splitEdges.Nodup := (List.nodup_finRange edges.length).filter _
    apply nodup_map_of_inj_on h1
    intro e₁ he₁ e₂ he₂ heq
    have hb₁ := (hpick_valid e₁ he₁).2
    have hb₂ := (hpick_valid e₂ he₂).2
    exact Fin.ext (by omega)
  have hB_nd : (Bv ++ Bi).Nodup := by
    rw [List.nodup_append]
    refine ⟨hBv_nd, hBi_nd, fun a ha b hb heq => ?_⟩
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    have hge := (hpick_valid e he).2.1
    omega
  have hB_bd : ∀ p ∈ Bv ++ Bi, IsBoundaryPort rs L p := by
    intro p hp
    rcases List.mem_append.mp hp with hpv | hpi
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hpv
      have hboth := (List.mem_filter.mp hv).2
      rw [Bool.and_eq_true] at hboth
      obtain ⟨e₁, he₁, ht₁⟩ := List.any_eq_true.mp hboth.1
      obtain ⟨e₂, he₂, ht₂⟩ := List.any_eq_true.mp hboth.2
      have hin₁ := (List.mem_filter.mp he₁).2
      have hout₂ := (List.mem_filter.mp he₂).2
      have h1 : ∃ j : Fin 10, v.val ∈ reportPortList
          (rs.get ⟨10 * e₁.val + j.val, by rw [hrs_len]; omega⟩) := by
        rcases of_decide_eq_true ht₁ with h | h
        · rw [← h]; exact (edge_endpoints_in_block edges e₁).1
        · rw [← h]; exact (edge_endpoints_in_block edges e₁).2
      have h2 : ∃ j : Fin 10, v.val ∈ reportPortList
          (rs.get ⟨10 * e₂.val + j.val, by rw [hrs_len]; omega⟩) := by
        rcases of_decide_eq_true ht₂ with h | h
        · rw [← h]; exact (edge_endpoints_in_block edges e₂).1
        · rw [← h]; exact (edge_endpoints_in_block edges e₂).2
      obtain ⟨j₁, hj₁⟩ := h1
      obtain ⟨j₂, hj₂⟩ := h2
      refine ⟨⟨⟨10 * e₁.val + j₁.val, by rw [hrs_len]; omega⟩, ?_, hj₁⟩,
              ⟨⟨10 * e₂.val + j₂.val, by rw [hrs_len]; omega⟩, ?_, hj₂⟩⟩
      · exact List.contains_iff_mem.mp (List.all_eq_true.mp hin₁ j₁ (List.mem_finRange j₁))
      · intro hm
        have hf := List.all_eq_true.mp hout₂ j₂ (List.mem_finRange j₂)
        have ht : inL e₂ j₂ = true := List.contains_iff_mem.mpr hm
        rw [ht] at hf; exact Bool.noConfusion hf
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hpi
      exact (hpick_valid e he).1
  refine ⟨Bv ++ Bi, hB_nd, ?_, hB_bd⟩
  have hBlen : (Bv ++ Bi).length = bVerts.length + splitEdges.length := by
    rw [List.length_append, List.length_map, List.length_map]
  rw [hBlen]
  -- Case split on `splitEdges.length ≥ E / 12` vs `< E / 12`.
  by_cases hsp_big : edges.length / 12 ≤ splitEdges.length
  · exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
  · -- Case split on `bVerts.length ≥ n / 16` vs `< n / 16`.
    by_cases hbv_big : n / 16 ≤ bVerts.length
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) (by omega))
    · -- Both `splitEdges` and `bVerts` are small; show `touchesIn` is a balanced cut of `edges`
      -- and `cutSize edges touchesIn ≤ D * bVerts.length + splitEdges.length`.
      have hcnt_L : L.length ≤ 10 * inEdges.length + 10 * splitEdges.length := by
        let blockL : List (Fin rs.length) :=
          (inEdges ++ splitEdges).flatMap fun e =>
            (List.finRange 10).map fun j => ⟨10 * e.val + j.val, by rw [hrs_len]; omega⟩
        have hsub : ∀ x ∈ L, x ∈ blockL := by
          intro x hx
          let e : Fin edges.length := ⟨x.val / 10, by have hlt : x.val < 10 * edges.length := hrs_len ▸ x.isLt; omega⟩
          let j : Fin 10 := ⟨x.val % 10, Nat.mod_lt _ (by decide)⟩
          have hx_eq : x = ⟨10 * e.val + j.val, by rw [hrs_len]; omega⟩ :=
            Fin.ext (by dsimp only [e, j]; omega)
          have hnotOut : isAllOut e = false := by
            cases ho : isAllOut e with
            | false => rfl
            | true =>
              exfalso
              have hf := List.all_eq_true.mp ho j (List.mem_finRange j)
              have ht : inL e j = true := by
                unfold inL; rw [← hx_eq]; exact List.contains_iff_mem.mpr hx
              rw [ht] at hf; exact Bool.noConfusion hf
          have he_mem : e ∈ inEdges ++ splitEdges := by
            cases hi : isAllIn e with
            | true => exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange e, hi⟩)
            | false =>
              apply List.mem_append_right
              rw [List.mem_filter]
              refine ⟨List.mem_finRange e, ?_⟩
              unfold isSplit; rw [hi, hnotOut]; rfl
          exact List.mem_flatMap.mpr ⟨e, he_mem, List.mem_map.mpr ⟨j, List.mem_finRange j, hx_eq.symm⟩⟩
        have hle := nodup_subset_length L blockL hLnd hsub
        have hblen : blockL.length = 10 * (inEdges.length + splitEdges.length) := by
          have hfm : ∀ es : List (Fin edges.length),
              (es.flatMap fun e => (List.finRange 10).map fun j =>
                (⟨10 * e.val + j.val, by rw [hrs_len]; omega⟩ : Fin rs.length)).length = 10 * es.length := by
            intro es
            induction es with
            | nil => rfl
            | cons e es ih =>
              rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_finRange, List.length_cons]
              omega
          rw [hfm, List.length_append]
        rw [hblen] at hle; omega
      have hcnt_notL : rs.length - L.length ≤ 10 * outEdges.length + 10 * splitEdges.length := by
        let notL := (List.finRange rs.length).filter fun x => !(L.contains x)
        have hnotL_len : L.length + notL.length = rs.length := by
          have h1 : ((List.finRange rs.length).filter fun x => L.contains x).length = L.length := by
            have hle1 : L.length ≤ ((List.finRange rs.length).filter fun x => L.contains x).length :=
              nodup_subset_length L _ hLnd (fun x hx =>
                List.mem_filter.mpr ⟨List.mem_finRange x, List.contains_iff_mem.mpr hx⟩)
            have hle2 : ((List.finRange rs.length).filter fun x => L.contains x).length ≤ L.length :=
              nodup_subset_length _ L ((List.nodup_finRange _).filter _)
                (fun x hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
            omega
          have h2 : ∀ (xs : List (Fin rs.length)) (p : Fin rs.length → Bool),
              (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
            intro xs p
            induction xs with
            | nil => rfl
            | cons x xs ih =>
              rw [List.filter_cons, List.filter_cons]
              cases p x <;> simp <;> omega
          have h3 := h2 (List.finRange rs.length) (fun x => L.contains x)
          rw [h1, List.length_finRange] at h3
          exact h3
        let blockR : List (Fin rs.length) :=
          (outEdges ++ splitEdges).flatMap fun e =>
            (List.finRange 10).map fun j => ⟨10 * e.val + j.val, by rw [hrs_len]; omega⟩
        have hsub : ∀ x ∈ notL, x ∈ blockR := by
          intro x hx
          have hxnot : L.contains x = false := eq_false_of_not_eq_true (List.mem_filter.mp hx).2
          let e : Fin edges.length := ⟨x.val / 10, by have hlt : x.val < 10 * edges.length := hrs_len ▸ x.isLt; omega⟩
          let j : Fin 10 := ⟨x.val % 10, Nat.mod_lt _ (by decide)⟩
          have hx_eq : x = ⟨10 * e.val + j.val, by rw [hrs_len]; omega⟩ :=
            Fin.ext (by dsimp only [e, j]; omega)
          have hnotIn : isAllIn e = false := by
            cases hi : isAllIn e with
            | false => rfl
            | true =>
              exfalso
              have ht := List.all_eq_true.mp hi j (List.mem_finRange j)
              unfold inL at ht; rw [← hx_eq, hxnot] at ht; exact Bool.noConfusion ht
          have he_mem : e ∈ outEdges ++ splitEdges := by
            cases ho : isAllOut e with
            | true => exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange e, ho⟩)
            | false =>
              apply List.mem_append_right
              rw [List.mem_filter]
              refine ⟨List.mem_finRange e, ?_⟩
              unfold isSplit; rw [hnotIn, ho]; rfl
          exact List.mem_flatMap.mpr ⟨e, he_mem, List.mem_map.mpr ⟨j, List.mem_finRange j, hx_eq.symm⟩⟩
        have hle := nodup_subset_length notL blockR ((List.nodup_finRange _).filter _) hsub
        have hblen : blockR.length = 10 * (outEdges.length + splitEdges.length) := by
          have hfm : ∀ es : List (Fin edges.length),
              (es.flatMap fun e => (List.finRange 10).map fun j =>
                (⟨10 * e.val + j.val, by rw [hrs_len]; omega⟩ : Fin rs.length)).length = 10 * es.length := by
            intro es
            induction es with
            | nil => rfl
            | cons e es ih =>
              rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_finRange, List.length_cons]
              omega
          rw [hfm, List.length_append]
        rw [hblen] at hle; omega
      have hinc_bound_or : ∀ (Vsub : List (Fin n)) (Esub : List (Fin edges.length)),
          Esub.Nodup →
          (∀ e ∈ Esub, (edges.get e).1 ∈ Vsub ∨ (edges.get e).2 ∈ Vsub) →
          Esub.length ≤ D * Vsub.length := by
        intro Vsub Esub hEnd hsub
        let pairs : List (Fin n × Fin edges.length) :=
          Vsub.flatMap fun v =>
            ((List.finRange edges.length).filter fun e =>
              decide ((edges.get e).1 = v ∨ (edges.get e).2 = v)).map fun e => (v, e)
        have hdeg_idx : ∀ v : Fin n,
            ((List.finRange edges.length).filter fun e =>
              decide ((edges.get e).1 = v ∨ (edges.get e).2 = v)).length ≤ D := by
          intro v
          rw [← filter_length_eq_finRange edges (fun uv => decide (uv.1 = v ∨ uv.2 = v))]
          exact hdeg_le v
        have hp_len : pairs.length ≤ D * Vsub.length := by
          clear hsub hEnd Esub
          dsimp only [pairs]
          induction Vsub with
          | nil => exact Nat.le_refl 0
          | cons v vs ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.mul_succ]
            have := hdeg_idx v
            omega
        let pickV (e : Fin edges.length) : Fin n :=
          if Vsub.contains (edges.get e).1 then (edges.get e).1 else (edges.get e).2
        let img := Esub.map fun e => (pickV e, e)
        have himg_nd : img.Nodup :=
          nodup_map_of_inj_on hEnd (fun _ _ _ _ h => congrArg Prod.snd h)
        have himg_sub : ∀ x ∈ img, x ∈ pairs := by
          intro x hx
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          apply List.mem_flatMap.mpr
          unfold pickV
          cases hc : Vsub.contains (edges.get e).1 with
          | true =>
            simp only [if_true]
            refine ⟨(edges.get e).1, List.contains_iff_mem.mp hc, List.mem_map.mpr ⟨e, ?_, rfl⟩⟩
            exact List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true (Or.inl rfl)⟩
          | false =>
            simp only [Bool.false_eq_true, if_false]
            have h2 : (edges.get e).2 ∈ Vsub := by
              rcases hsub e he with h1 | h2
              · rw [List.contains_iff_mem.mpr h1] at hc; exact Bool.noConfusion hc
              · exact h2
            refine ⟨(edges.get e).2, h2, List.mem_map.mpr ⟨e, ?_, rfl⟩⟩
            exact List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true (Or.inr rfl)⟩
        have hle := nodup_subset_length img pairs himg_nd himg_sub
        rw [List.length_map] at hle
        exact Nat.le_trans hle hp_len
      let F := (List.finRange n).filter touchesIn
      let Fc := (List.finRange n).filter fun v => !(touchesIn v)
      have hF_in : inEdges.length ≤ D * F.length := by
        apply hinc_bound_or F inEdges ((List.nodup_finRange _).filter _)
        intro e he
        exact Or.inl (List.mem_filter.mpr
          ⟨List.mem_finRange _, List.any_eq_true.mpr ⟨e, he, decide_eq_true (Or.inl rfl)⟩⟩)
      have hFc_out : outEdges.length ≤ D * (Fc ++ bVerts).length := by
        apply hinc_bound_or (Fc ++ bVerts) outEdges ((List.nodup_finRange _).filter _)
        intro e he
        left
        let v := (edges.get e).1
        have hout_v : touchesOut v = true :=
          List.any_eq_true.mpr ⟨e, he, decide_eq_true (Or.inl rfl)⟩
        cases hti : touchesIn v with
        | false =>
          exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange v, by rw [hti]; rfl⟩)
        | true =>
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange v, by rw [hti, hout_v]; rfl⟩)
      have hF_Fc : F.length + Fc.length = n := by
        have hpart : ∀ (xs : List (Fin n)) (p : Fin n → Bool),
            (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
          intro xs p
          induction xs with
          | nil => rfl
          | cons x xs ih => rw [List.filter_cons, List.filter_cons]; cases p x <;> simp <;> omega
        have := hpart (List.finRange n) touchesIn
        rw [List.length_finRange] at this
        exact this
      have hsp_lt : 12 * splitEdges.length < edges.length := by omega
      have hbv_lt : 16 * bVerts.length < n := by omega
      have hLlo' : rs.length ≤ 3 * L.length := hLlo
      have hLhi' : 3 * L.length ≤ 2 * rs.length := hLhi
      have h4in : edges.length ≤ 4 * inEdges.length := by omega
      have h4out : edges.length ≤ 4 * outEdges.length := by omega
      have hD_F : D * n ≤ D * (8 * F.length) := by
        have h1 : D * n = 2 * edges.length := hdeg_eq.symm
        have h2 : 8 * (D * F.length) = D * (8 * F.length) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 8 D, Nat.mul_assoc]
        omega
      have h8F : n ≤ 8 * F.length := Nat.le_of_mul_le_mul_left hD_F (by omega)
      have hD_Fc : D * n ≤ D * (8 * (Fc.length + bVerts.length)) := by
        rw [List.length_append] at hFc_out
        have h1 : D * n = 2 * edges.length := hdeg_eq.symm
        have h2 : 8 * (D * (Fc.length + bVerts.length)) = D * (8 * (Fc.length + bVerts.length)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 8 D, Nat.mul_assoc]
        omega
      have h8Fc : n ≤ 8 * (Fc.length + bVerts.length) := Nat.le_of_mul_le_mul_left hD_Fc (by omega)
      have h16Fc : n ≤ 16 * Fc.length := by omega
      have hvc_lo : n ≤ 16 * vertexCount touchesIn := by change n ≤ 16 * F.length; omega
      have hvc_hi : 16 * vertexCount touchesIn ≤ 15 * n := by change 16 * F.length ≤ 15 * n; omega
      have hcut_ge : cCut ≤ cutSize edges touchesIn := hexp touchesIn hvc_lo hvc_hi
      -- Upper bound `cutSize edges touchesIn ≤ D * bVerts.length + splitEdges.length`.
      let crossIdx := (List.finRange edges.length).filter fun e =>
        touchesIn (edges.get e).1 != touchesIn (edges.get e).2
      have hcut_eq : cutSize edges touchesIn = crossIdx.length :=
        filter_length_eq_finRange edges (fun uv => touchesIn uv.1 != touchesIn uv.2)
      let crossOut := crossIdx.filter isAllOut
      let crossNotOut := crossIdx.filter fun e => !(isAllOut e)
      have hcross_sum : crossOut.length + crossNotOut.length = crossIdx.length := by
        have hpart : ∀ (xs : List (Fin edges.length)) (p : Fin edges.length → Bool),
            (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
          intro xs p
          induction xs with
          | nil => rfl
          | cons x xs ih => rw [List.filter_cons, List.filter_cons]; cases p x <;> simp <;> omega
        exact hpart crossIdx isAllOut
      have hcrossNotOut_le : crossNotOut.length ≤ splitEdges.length := by
        apply nodup_subset_length crossNotOut splitEdges (((List.nodup_finRange _).filter _).filter _)
        intro e he
        obtain ⟨he_cross, hnotOut⟩ := List.mem_filter.mp he
        have hne := bne_iff_ne.mp (List.mem_filter.mp he_cross).2
        have hnotIn : isAllIn e = false := by
          cases hi : isAllIn e with
          | false => rfl
          | true =>
            exfalso
            have hm : e ∈ inEdges := List.mem_filter.mpr ⟨List.mem_finRange e, hi⟩
            have h1 : touchesIn (edges.get e).1 = true :=
              List.any_eq_true.mpr ⟨e, hm, decide_eq_true (Or.inl rfl)⟩
            have h2 : touchesIn (edges.get e).2 = true :=
              List.any_eq_true.mpr ⟨e, hm, decide_eq_true (Or.inr rfl)⟩
            exact hne (h1.trans h2.symm)
        refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
        unfold isSplit; rw [hnotIn, eq_false_of_not_eq_true hnotOut]; rfl
      have hcrossOut_le : crossOut.length ≤ D * bVerts.length := by
        apply hinc_bound_or bVerts crossOut (((List.nodup_finRange _).filter _).filter _)
        intro e he
        obtain ⟨he_cross, hisOut⟩ := List.mem_filter.mp he
        have hne := bne_iff_ne.mp (List.mem_filter.mp he_cross).2
        have hmOut : e ∈ outEdges := List.mem_filter.mpr ⟨List.mem_finRange e, hisOut⟩
        cases h1 : touchesIn (edges.get e).1 with
        | true =>
          left
          refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
          have ho : touchesOut (edges.get e).1 = true :=
            List.any_eq_true.mpr ⟨e, hmOut, decide_eq_true (Or.inl rfl)⟩
          rw [h1, ho]; rfl
        | false =>
          right
          have h2 : touchesIn (edges.get e).2 = true := by
            cases hv : touchesIn (edges.get e).2 with
            | true => rfl
            | false => exact absurd (h1.trans hv.symm) hne
          refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
          have ho : touchesOut (edges.get e).2 = true :=
            List.any_eq_true.mpr ⟨e, hmOut, decide_eq_true (Or.inr rfl)⟩
          rw [h2, ho]; rfl
      have hcut_le : cCut ≤ D * (bVerts.length + splitEdges.length) := by
        have hspD : splitEdges.length ≤ D * splitEdges.length :=
          Nat.le_mul_of_pos_left splitEdges.length (by omega)
        rw [Nat.mul_add]
        omega
      have hdiv : cCut / D ≤ bVerts.length + splitEdges.length := by
        have h1 : cCut / D ≤ (D * (bVerts.length + splitEdges.length)) / D :=
          Nat.div_le_div_right hcut_le
        rw [Nat.mul_div_right _ (by omega)] at h1
        exact h1
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) hdiv)

/-! ## Part 3. Explicit `O(1)`-Arity Upper Bound on Chains (`chain_countDeriv_bounded_arity`) -/

/-- Lift a `CountDeriv rs₁` to `CountDeriv rs₂` along any list inclusion `rs₁ ⊆ rs₂`, preserving
    `ports`, `eval`, `peakArity`, and `totalEntries` identically. -/
def liftCountDeriv {rs₁ rs₂ : List (Report Nat)} (hsub : ∀ r ∈ rs₁, r ∈ rs₂) :
    CountDeriv rs₁ → CountDeriv rs₂
  | .init r hr => .init r (hsub r hr)
  | .combine d₁ d₂ => .combine (liftCountDeriv hsub d₁) (liftCountDeriv hsub d₂)
  | .project d x => .project (liftCountDeriv hsub d) x

private theorem liftCountDeriv_props {rs₁ rs₂ : List (Report Nat)} (hsub : ∀ r ∈ rs₁, r ∈ rs₂)
    (d : CountDeriv rs₁) :
    (liftCountDeriv hsub d).ports = d.ports ∧
    (liftCountDeriv hsub d).peakArity = d.peakArity ∧
    (liftCountDeriv hsub d).totalEntries = d.totalEntries ∧
    ∀ ρ, (liftCountDeriv hsub d).eval ρ = d.eval ρ := by
  induction d with
  | init r hr => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | combine d₁ d₂ ih₁ ih₂ =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold liftCountDeriv CountDeriv.ports; rw [ih₁.1, ih₂.1]
    · unfold liftCountDeriv CountDeriv.peakArity; rw [ih₁.1, ih₂.1, ih₁.2.1, ih₂.2.1]
    · unfold liftCountDeriv CountDeriv.totalEntries; rw [ih₁.1, ih₂.1, ih₁.2.2.1, ih₂.2.2.1]
    · intro ρ; unfold liftCountDeriv CountDeriv.eval; rw [ih₁.2.2.2 ρ, ih₂.2.2.2 ρ]
  | project d x ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold liftCountDeriv CountDeriv.ports; rw [ih.1]
    · unfold liftCountDeriv CountDeriv.peakArity; rw [ih.1, ih.2.1]
    · unfold liftCountDeriv CountDeriv.totalEntries; rw [ih.1, ih.2.2.1]
    · intro ρ; unfold liftCountDeriv CountDeriv.eval
      rw [ih.2.2.2 (updPort ρ x false), ih.2.2.2 (updPort ρ x true)]

/-- Single `ag23TenPatch` block derivation on block `k` of `chainAssembly`: combines all 10 reports
    and projects out the 7 interior ports `8*k+1 .. 8*k+7`, leaving `[8*k, 8*k+8]`. -/
def chainBlockCountDeriv (k : Nat) : CountDeriv (chainBlockReports k) :=
  let p0 := chainBlockPort k 0; let p1 := chainBlockPort k 1; let p2 := chainBlockPort k 2
  let p3 := chainBlockPort k 3; let p4 := chainBlockPort k 4; let p5 := chainBlockPort k 5
  let p6 := chainBlockPort k 6; let p7 := chainBlockPort k 7; let p8 := chainBlockPort k 8
  let r0 : CountDeriv (chainBlockReports k) := .init ⟨p3, p4, p5⟩ (by dsimp only [p3, p4, p5, chainBlockReports, ag23TenPatch]; simp)
  let r1 : CountDeriv (chainBlockReports k) := .init ⟨p6, p7, p8⟩ (by dsimp only [p6, p7, p8, chainBlockReports, ag23TenPatch]; simp)
  let r2 : CountDeriv (chainBlockReports k) := .init ⟨p1, p4, p7⟩ (by dsimp only [p1, p4, p7, chainBlockReports, ag23TenPatch]; simp)
  let r3 : CountDeriv (chainBlockReports k) := .init ⟨p2, p5, p8⟩ (by dsimp only [p2, p5, p8, chainBlockReports, ag23TenPatch]; simp)
  let r4 : CountDeriv (chainBlockReports k) := .init ⟨p0, p4, p8⟩ (by dsimp only [p0, p4, p8, chainBlockReports, ag23TenPatch]; simp)
  let r5 : CountDeriv (chainBlockReports k) := .init ⟨p1, p5, p6⟩ (by dsimp only [p1, p5, p6, chainBlockReports, ag23TenPatch]; simp)
  let r6 : CountDeriv (chainBlockReports k) := .init ⟨p2, p3, p7⟩ (by dsimp only [p2, p3, p7, chainBlockReports, ag23TenPatch]; simp)
  let r7 : CountDeriv (chainBlockReports k) := .init ⟨p0, p5, p7⟩ (by dsimp only [p0, p5, p7, chainBlockReports, ag23TenPatch]; simp)
  let r8 : CountDeriv (chainBlockReports k) := .init ⟨p1, p3, p8⟩ (by dsimp only [p1, p3, p8, chainBlockReports, ag23TenPatch]; simp)
  let r9 : CountDeriv (chainBlockReports k) := .init ⟨p2, p4, p6⟩ (by dsimp only [p2, p4, p6, chainBlockReports, ag23TenPatch]; simp)
  let all := CountDeriv.combine (.combine (.combine (.combine r0 r1) (.combine r2 r3)) (.combine r4 r5))
    (.combine (.combine r6 r7) (.combine r8 r9))
  .project (.project (.project (.project (.project (.project (.project all p8) p7) p6) p5) p4) p3) p2

private theorem mergePorts_length_le_add (ps qs : List Nat) :
    (mergePorts ps qs).length ≤ ps.length + qs.length := by
  unfold mergePorts
  rw [List.length_append]
  have := List.length_filter_le (fun q => !(ps.contains q)) qs
  omega

private theorem removePort_length_le (ps : List Nat) (x : Nat) :
    (removePort ps x).length ≤ ps.length :=
  List.length_filter_le _ _

private theorem ports_subset_nine (k : Nat) (ps : List Nat)
    (hnd : ps.Nodup)
    (hsub : ∀ p ∈ ps, p ∈ [8 * k, 8 * k + 1, 8 * k + 2, 8 * k + 3, 8 * k + 4, 8 * k + 5, 8 * k + 6, 8 * k + 7, 8 * k + 8]) :
    ps.length ≤ 9 := by
  have h := nodup_subset_length ps [8 * k, 8 * k + 1, 8 * k + 2, 8 * k + 3, 8 * k + 4, 8 * k + 5, 8 * k + 6, 8 * k + 7, 8 * k + 8] hnd hsub
  exact h

private theorem mergePorts_nodup {ps qs : List Nat} (hp : ps.Nodup) (hq : qs.Nodup) :
    (mergePorts ps qs).Nodup := by
  unfold mergePorts
  rw [List.nodup_append]
  refine ⟨hp, hq.filter _, fun a ha b hb heq => ?_⟩
  subst heq
  have hnf := (List.mem_filter.mp hb).2
  rw [List.contains_iff_mem.mpr ha] at hnf
  exact Bool.noConfusion hnf

private theorem removePort_nodup {ps : List Nat} (hp : ps.Nodup) (x : Nat) :
    (removePort ps x).Nodup :=
  hp.filter _

private theorem countDeriv_ports_nodup_of_uniform {rs : List (Report Nat)}
    (hunif : ∀ r ∈ rs, r.anchor ≠ r.left ∧ r.anchor ≠ r.right ∧ r.left ≠ r.right)
    (d : CountDeriv rs) : d.ports.Nodup := by
  induction d with
  | init r hr =>
    obtain ⟨h12, h13, h23⟩ := hunif r hr
    unfold CountDeriv.ports
    simp [List.nodup_cons, h12, h13, h23]
  | combine d₁ d₂ ih₁ ih₂ => exact mergePorts_nodup ih₁ ih₂
  | project d x ih => exact removePort_nodup ih x

private theorem chainBlockReports_uniform (k : Nat) :
    ∀ r ∈ chainBlockReports k, r.anchor ≠ r.left ∧ r.anchor ≠ r.right ∧ r.left ≠ r.right := by
  intro r hr
  unfold chainBlockReports ag23TenPatch chainBlockPort at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only; refine ⟨by omega, by omega, by omega⟩)

private def maxEntries9 {rs : List (Report Nat)} : CountDeriv rs → Nat
  | .init _ _ => 8
  | .combine a b => 512 + maxEntries9 a + maxEntries9 b
  | .project a _ => 512 + maxEntries9 a

private theorem chainBlockCountDeriv_peak_le_9 (k : Nat) :
    (chainBlockCountDeriv k).peakArity ≤ 9 ∧
    (chainBlockCountDeriv k).totalEntries ≤ 9000 ∧
    (∀ p ∈ (chainBlockCountDeriv k).ports, p = 8 * k ∨ p = 8 * k + 8) ∧
    (chainBlockCountDeriv k).ports.Nodup := by
  have hunif := chainBlockReports_uniform k
  have hports_in9 : ∀ d : CountDeriv (chainBlockReports k),
      ∀ p ∈ d.ports, p ∈ [8 * k, 8 * k + 1, 8 * k + 2, 8 * k + 3, 8 * k + 4, 8 * k + 5, 8 * k + 6, 8 * k + 7, 8 * k + 8] := by
    intro d
    induction d with
    | init r hr =>
      intro p hp
      unfold chainBlockReports ag23TenPatch chainBlockPort at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (unfold CountDeriv.ports at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp;
         rcases hp with rfl | rfl | rfl <;> simp only [List.mem_cons, true_or, or_true])
    | combine d₁ d₂ ih₁ ih₂ =>
      intro p hp
      rcases mem_mergePorts_iff.mp hp with h1 | h2
      · exact ih₁ p h1
      · exact ih₂ p h2
    | project d x ih =>
      intro p hp
      exact ih p (mem_removePort_iff.mp hp).1
  have hlen9 : ∀ d : CountDeriv (chainBlockReports k), d.ports.length ≤ 9 := fun d =>
    ports_subset_nine k d.ports (countDeriv_ports_nodup_of_uniform hunif d) (hports_in9 d)
  have hpeak9 : ∀ d : CountDeriv (chainBlockReports k), d.peakArity ≤ 9 := by
    intro d
    induction d with
    | init _ _ => change 3 ≤ 9; omega
    | combine d₁ d₂ ih₁ ih₂ =>
      have hlen := hlen9 (.combine d₁ d₂)
      change (mergePorts d₁.ports d₂.ports).length ≤ 9 at hlen
      change max (mergePorts d₁.ports d₂.ports).length (max d₁.peakArity d₂.peakArity) ≤ 9
      omega
    | project d x ih =>
      have hlen := hlen9 (.project d x)
      change (removePort d.ports x).length ≤ 9 at hlen
      change max (removePort d.ports x).length d.peakArity ≤ 9
      omega
  have hstep_ent : ∀ d : CountDeriv (chainBlockReports k), d.totalEntries ≤ maxEntries9 d := by
    intro d
    induction d with
    | init _ _ => exact Nat.le_refl 8
    | combine d₁ d₂ ih₁ ih₂ =>
      have hle := hlen9 (.combine d₁ d₂)
      have hp : 2 ^ (mergePorts d₁.ports d₂.ports).length ≤ 2 ^ 9 :=
        Nat.pow_le_pow_right (by decide) hle
      change 2 ^ (mergePorts d₁.ports d₂.ports).length + d₁.totalEntries + d₂.totalEntries ≤
        512 + maxEntries9 d₁ + maxEntries9 d₂
      omega
    | project d x ih =>
      have hle := hlen9 (.project d x)
      have hp : 2 ^ (removePort d.ports x).length ≤ 2 ^ 9 :=
        Nat.pow_le_pow_right (by decide) hle
      change 2 ^ (removePort d.ports x).length + d.totalEntries ≤ 512 + maxEntries9 d
      omega
  have hmax9_val : maxEntries9 (chainBlockCountDeriv k) = 8272 := by
    unfold chainBlockCountDeriv
    simp only [maxEntries9]
  refine ⟨hpeak9 (chainBlockCountDeriv k),
    Nat.le_trans (hstep_ent (chainBlockCountDeriv k)) (by rw [hmax9_val]; omega), ?_,
    countDeriv_ports_nodup_of_uniform hunif (chainBlockCountDeriv k)⟩
  intro p hp
  have hin := hports_in9 (chainBlockCountDeriv k) p hp
  unfold chainBlockCountDeriv at hp
  simp only [CountDeriv.ports, mem_removePort_iff] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hp8⟩, hp7⟩, hp6⟩, hp5⟩, hp4⟩, hp3⟩, hp2⟩ := hp
  simp only [chainBlockPort] at hp2 hp3 hp4 hp5 hp6 hp7 hp8
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd rfl hp2
  · exact absurd rfl hp3
  · exact absurd rfl hp4
  · exact absurd rfl hp5
  · exact absurd rfl hp6
  · exact absurd rfl hp7
  · exact absurd rfl hp8
  · exact Or.inr rfl

private theorem updPort_ne {ρ : Nat → Bool} {x y : Nat} {v : Bool} (h : y ≠ x) :
    updPort ρ x v y = ρ y := by
  unfold updPort; rw [if_neg h]

private theorem updPort_eq (ρ : Nat → Bool) (x : Nat) (v : Bool) :
    updPort ρ x v x = v := by
  unfold updPort; rw [if_pos rfl]

/-- Exact evaluation of `chainBlockCountDeriv k`: equals `1` if `ρ (8*k) = ρ (8*k + 8)`, else `0`. -/
theorem chainBlockCountDeriv_eval (k : Nat) (ρ : Nat → Bool) :
    (chainBlockCountDeriv k).eval ρ = if ρ (8 * k) = ρ (8 * k + 8) then 1 else 0 := by
  unfold chainBlockCountDeriv
  simp only [CountDeriv.eval, chainBlockPort, updPort]
  have hne01 : 8 * k ≠ 8 * k + 1 := by omega
  have hne02 : 8 * k ≠ 8 * k + 2 := by omega
  have hne03 : 8 * k ≠ 8 * k + 3 := by omega
  have hne04 : 8 * k ≠ 8 * k + 4 := by omega
  have hne05 : 8 * k ≠ 8 * k + 5 := by omega
  have hne06 : 8 * k ≠ 8 * k + 6 := by omega
  have hne07 : 8 * k ≠ 8 * k + 7 := by omega
  have hne81 : 8 * k + 8 ≠ 8 * k + 1 := by omega
  have hne82 : 8 * k + 8 ≠ 8 * k + 2 := by omega
  have hne83 : 8 * k + 8 ≠ 8 * k + 3 := by omega
  have hne84 : 8 * k + 8 ≠ 8 * k + 4 := by omega
  have hne85 : 8 * k + 8 ≠ 8 * k + 5 := by omega
  have hne86 : 8 * k + 8 ≠ 8 * k + 6 := by omega
  have hne87 : 8 * k + 8 ≠ 8 * k + 7 := by omega
  have hne12 : 8 * k + 1 ≠ 8 * k + 2 := by omega
  have hne13 : 8 * k + 1 ≠ 8 * k + 3 := by omega
  have hne14 : 8 * k + 1 ≠ 8 * k + 4 := by omega
  have hne15 : 8 * k + 1 ≠ 8 * k + 5 := by omega
  have hne16 : 8 * k + 1 ≠ 8 * k + 6 := by omega
  have hne17 : 8 * k + 1 ≠ 8 * k + 7 := by omega
  have hne23 : 8 * k + 2 ≠ 8 * k + 3 := by omega
  have hne24 : 8 * k + 2 ≠ 8 * k + 4 := by omega
  have hne25 : 8 * k + 2 ≠ 8 * k + 5 := by omega
  have hne26 : 8 * k + 2 ≠ 8 * k + 6 := by omega
  have hne27 : 8 * k + 2 ≠ 8 * k + 7 := by omega
  have hne34 : 8 * k + 3 ≠ 8 * k + 4 := by omega
  have hne35 : 8 * k + 3 ≠ 8 * k + 5 := by omega
  have hne36 : 8 * k + 3 ≠ 8 * k + 6 := by omega
  have hne37 : 8 * k + 3 ≠ 8 * k + 7 := by omega
  have hne45 : 8 * k + 4 ≠ 8 * k + 5 := by omega
  have hne46 : 8 * k + 4 ≠ 8 * k + 6 := by omega
  have hne47 : 8 * k + 4 ≠ 8 * k + 7 := by omega
  have hne56 : 8 * k + 5 ≠ 8 * k + 6 := by omega
  have hne57 : 8 * k + 5 ≠ 8 * k + 7 := by omega
  have hne67 : 8 * k + 6 ≠ 8 * k + 7 := by omega
  simp only [hne01, hne02, hne03, hne04, hne05, hne06, hne07,
    hne81, hne82, hne83, hne84, hne85, hne86, hne87,
    hne12, hne13, hne14, hne15, hne16, hne17,
    hne23, hne24, hne25, hne26, hne27,
    hne34, hne35, hne36, hne37,
    hne45, hne46, hne47, hne56, hne57, hne67,
    hne12.symm, hne13.symm, hne14.symm, hne15.symm, hne16.symm, hne17.symm,
    hne23.symm, hne24.symm, hne25.symm, hne26.symm, hne27.symm,
    hne34.symm, hne35.symm, hne36.symm, hne37.symm,
    hne45.symm, hne46.symm, hne47.symm, hne56.symm, hne57.symm, hne67.symm,
    ite_true, ite_false]
  cases ρ (8 * k) <;> cases ρ (8 * k + 8) <;> decide

/-- Sequential exact-counting derivation for `chainAssembly (t + 1)` with constant `peakArity ≤ 9`
    and linear `totalEntries ≤ 9020 * (t + 1)`. -/
def chainCountDeriv : (t : Nat) → CountDeriv (chainAssembly (t + 1))
  | 0 => liftCountDeriv (fun r hr => by unfold chainAssembly; exact List.mem_append_right _ hr)
      (chainBlockCountDeriv 0)
  | t + 1 =>
    let dPrev : CountDeriv (chainAssembly (t + 2)) :=
      liftCountDeriv (fun r hr => List.mem_append_left _ hr) (chainCountDeriv t)
    let dLast : CountDeriv (chainAssembly (t + 2)) :=
      liftCountDeriv (fun r hr => List.mem_append_right _ hr) (chainBlockCountDeriv (t + 1))
    .project (.combine dPrev dLast) (8 * (t + 1))

/-- **Bounded-Arity Chain Upper Bound:** For every `t : Nat`, `chainAssembly (t + 1)` admits an
    explicit `CountDeriv` computing exact endpoint equality `if ρ 0 = ρ (8*(t+1)) then 1 else 0`
    with constant `peakArity ≤ 9` and linear `totalEntries ≤ 9020 * (t + 1)`. -/
theorem chain_countDeriv_bounded_arity (t : Nat) :
    (chainCountDeriv t).peakArity ≤ 9 ∧
    (chainCountDeriv t).totalEntries ≤ 9020 * (t + 1) ∧
    (∀ p ∈ (chainCountDeriv t).ports, p = 0 ∨ p = 8 * (t + 1)) ∧
    (chainCountDeriv t).ports.Nodup ∧
    ∀ ρ, (chainCountDeriv t).eval ρ = if ρ 0 = ρ (8 * (t + 1)) then 1 else 0 := by
  induction t with
  | zero =>
    unfold chainCountDeriv
    have hl := liftCountDeriv_props (rs₁ := chainBlockReports 0) (rs₂ := chainAssembly 1)
      (fun r hr => by unfold chainAssembly; exact List.mem_append_right _ hr) (chainBlockCountDeriv 0)
    obtain ⟨hpk, hent, hpts, hnd⟩ := chainBlockCountDeriv_peak_le_9 0
    refine ⟨by rw [hl.2.1]; exact hpk, by rw [hl.2.2.1]; omega,
      by intro p hp; rw [hl.1] at hp; exact hpts p hp,
      by rw [hl.1]; exact hnd,
      fun ρ => by rw [hl.2.2.2 ρ, chainBlockCountDeriv_eval 0 ρ]⟩
  | succ t ih =>
    obtain ⟨ih_pk, ih_ent, ih_pts, ih_nd, ih_eval⟩ := ih
    obtain ⟨blk_pk, blk_ent, blk_pts, blk_nd⟩ := chainBlockCountDeriv_peak_le_9 (t + 1)
    let dPrev := liftCountDeriv (rs₂ := chainAssembly (t + 2)) (fun r hr => List.mem_append_left _ hr)
      (chainCountDeriv t)
    let dLast := liftCountDeriv (rs₂ := chainAssembly (t + 2)) (fun r hr => List.mem_append_right _ hr)
      (chainBlockCountDeriv (t + 1))
    have hp := liftCountDeriv_props (rs₂ := chainAssembly (t + 2)) (fun r hr => List.mem_append_left _ hr)
      (chainCountDeriv t)
    have hl := liftCountDeriv_props (rs₂ := chainAssembly (t + 2)) (fun r hr => List.mem_append_right _ hr)
      (chainBlockCountDeriv (t + 1))
    have hcomb_nd : (mergePorts dPrev.ports dLast.ports).Nodup :=
      mergePorts_nodup (hp.1 ▸ ih_nd) (hl.1 ▸ blk_nd)
    have hcomb_sub : ∀ p ∈ mergePorts dPrev.ports dLast.ports,
        p ∈ [0, 8 * (t + 1), 8 * (t + 2)] := by
      intro p hmem
      rcases mem_mergePorts_iff.mp hmem with h1 | h2
      · rw [hp.1] at h1
        rcases ih_pts p h1 with rfl | rfl <;> simp
      · rw [hl.1] at h2
        rcases blk_pts p h2 with rfl | rfl
        · simp
        · have heq : 8 * (t + 1) + 8 = 8 * (t + 2) := by omega
          rw [heq]; simp
    have hcomb_len : (mergePorts dPrev.ports dLast.ports).length ≤ 3 :=
      nodup_subset_length _ [0, 8 * (t + 1), 8 * (t + 2)] hcomb_nd hcomb_sub
    have hproj_len : (removePort (mergePorts dPrev.ports dLast.ports) (8 * (t + 1))).length ≤ 3 :=
      Nat.le_trans (removePort_length_le _ _) hcomb_len
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change max (removePort (mergePorts dPrev.ports dLast.ports) (8 * (t + 1))).length
        (max (mergePorts dPrev.ports dLast.ports).length (max dPrev.peakArity dLast.peakArity)) ≤ 9
      rw [hp.2.1, hl.2.1]
      omega
    · change 2 ^ (removePort (mergePorts dPrev.ports dLast.ports) (8 * (t + 1))).length +
        (2 ^ (mergePorts dPrev.ports dLast.ports).length + dPrev.totalEntries + dLast.totalEntries) ≤
        9020 * (t + 2)
      rw [hp.2.2.1, hl.2.2.1]
      have hp1 : 2 ^ (removePort (mergePorts dPrev.ports dLast.ports) (8 * (t + 1))).length ≤ 8 :=
        Nat.pow_le_pow_right (by decide) hproj_len
      have hp2 : 2 ^ (mergePorts dPrev.ports dLast.ports).length ≤ 8 :=
        Nat.pow_le_pow_right (by decide) hcomb_len
      omega
    · intro p hmem
      change p ∈ removePort (mergePorts dPrev.ports dLast.ports) (8 * (t + 1)) at hmem
      obtain ⟨hc, hne⟩ := mem_removePort_iff.mp hmem
      have h3 := hcomb_sub p hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · exact removePort_nodup hcomb_nd (8 * (t + 1))
    · intro ρ
      change dPrev.eval (updPort ρ (8 * (t + 1)) false) * dLast.eval (updPort ρ (8 * (t + 1)) false) +
        dPrev.eval (updPort ρ (8 * (t + 1)) true) * dLast.eval (updPort ρ (8 * (t + 1)) true) =
        if ρ 0 = ρ (8 * (t + 2)) then 1 else 0
      rw [hp.2.2.2, hp.2.2.2, hl.2.2.2, hl.2.2.2, ih_eval, ih_eval,
        chainBlockCountDeriv_eval, chainBlockCountDeriv_eval]
      have hne0 : (0 : Nat) ≠ 8 * (t + 1) := by omega
      have hne2 : 8 * (t + 1) + 8 ≠ 8 * (t + 1) := by omega
      have heq2 : 8 * (t + 1) + 8 = 8 * (t + 2) := by omega
      rw [updPort_ne hne0, updPort_ne hne0, updPort_eq, updPort_eq, updPort_ne hne2, updPort_ne hne2, heq2]
      cases ρ 0 <;> cases ρ (8 * (t + 2)) <;> decide

/-! ## Part 4. Exact `Int` Factor-Rank Lower Bound for General `CountDeriv` (With Reuse) -/

/-- Exact finite sum over `Fin n` in `Int` (core-only, zero Mathlib). -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    rw [ih, Int.add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    exact (finSum_add (fun j => finSum fun i => f i.castSucc j) (fun j => f (Fin.last m) j)).symm

theorem finSum_delta {n : Nat} (j : Fin n) (c : Int) :
    finSum (fun i : Fin n => if i = j then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    by_cases hlast : j = Fin.last n
    · subst hlast
      have h0 : finSum (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        have hc : ∀ i : Fin n, (if i.castSucc = Fin.last n then c else 0) = 0 := by
          intro i
          rw [if_neg]
          intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
        rw [finSum_congr hc, finSum_zero]
      rw [h0, if_pos rfl, Int.zero_add]
    · have hjlt : j.val < n := by
        have hlt := j.isLt
        have hne : j.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let j' : Fin n := ⟨j.val, hjlt⟩
      have hjeq : j = j'.castSucc := Fin.ext rfl
      have hlast_ne : Fin.last n ≠ j := fun h => hlast h.symm
      rw [if_neg hlast_ne, Int.add_zero]
      have hc : ∀ i : Fin n, (if i.castSucc = j then c else 0) = (if i = j' then c else 0) := by
        intro i
        rw [hjeq]
        by_cases h : i = j'
        · subst h; rw [if_pos rfl, if_pos rfl]
        · have hcs : i.castSucc ≠ j'.castSucc := fun heq =>
            h (Fin.ext (by have hv := congrArg Fin.val heq; exact hv))
          rw [if_neg hcs, if_neg h]
      rw [finSum_congr hc]
      exact ih j'

/-- Exact `Int` factor-rank predicate: `f` admits a rank-`r` bilinear factorization over `Int`. -/
def HasFactorRank {α β : Type} (f : α → β → Int) (r : Nat) : Prop :=
  ∃ (g : Fin r → α → Int) (h : Fin r → β → Int),
    ∀ a b, f a b = finSum (fun i : Fin r => g i a * h i b)

private theorem div_lt_of_lt_mul_right {a b c : Nat} (h : a < b * c) : a / c < b := by
  have hdm := Nat.div_add_mod a c
  by_cases hge : b ≤ a / c
  · have hm : c * b ≤ c * (a / c) := Nat.mul_le_mul_left c hge
    rw [Nat.mul_comm c b] at hm
    omega
  · exact Nat.lt_of_not_ge hge

private theorem lt_of_mul_zero_absurd {a b : Nat} (h : a < b * 0) : False := by
  rw [Nat.mul_zero] at h; exact Nat.not_lt_zero _ h

private theorem finSum_prod_index {r₁ r₂ : Nat} (F : Fin r₁ → Fin r₂ → Int) :
    finSum (fun k : Fin (r₁ * r₂) =>
      F ⟨k.val / r₂, by
        cases r₂ with
        | zero => exact False.elim (lt_of_mul_zero_absurd k.isLt)
        | succ r₂ => exact div_lt_of_lt_mul_right k.isLt⟩
        ⟨k.val % r₂, by
          cases r₂ with
          | zero => exact False.elim (lt_of_mul_zero_absurd k.isLt)
          | succ r₂ => exact Nat.mod_lt _ (Nat.succ_pos r₂)⟩) =
    finSum (fun i : Fin r₁ => finSum (fun j : Fin r₂ => F i j)) := by
  induction r₁ with
  | zero =>
    have hzero : ∀ (m : Nat) (h : m = 0) (g : Fin m → Int), finSum g = 0 := by
      intro m h; subst h; intro _; rfl
    exact hzero (0 * r₂) (Nat.zero_mul r₂) _
  | succ r₁ ih =>
    cases r₂ with
    | zero =>
      simp only [Nat.mul_zero, finSum]
      have hz : finSum (fun _ : Fin (r₁ + 1) => (0 : Int)) = 0 := finSum_zero (r₁ + 1)
      exact hz.symm
    | succ r₂ =>
      let R := r₂ + 1
      have hsplit : ∀ (m k : Nat) (G : Fin (m + k) → Int),
          finSum G = finSum (fun i : Fin m => G ⟨i.val, by omega⟩) +
                     finSum (fun j : Fin k => G ⟨m + j.val, by omega⟩) := by
        intro m k
        induction k with
        | zero =>
          intro G
          change finSum G = finSum (fun i : Fin m => G ⟨i.val, by omega⟩) + 0
          rw [Int.add_zero]
          exact finSum_congr fun _ => rfl
        | succ k ihk =>
          intro G
          change finSum (fun i : Fin (m + k) => G i.castSucc) + G (Fin.last (m + k)) =
            finSum (fun i : Fin m => G ⟨i.val, by omega⟩) +
              (finSum (fun j : Fin k => G ⟨m + j.val, by omega⟩) + G ⟨m + k, by omega⟩)
          have h1 := ihk (fun i : Fin (m + k) => G i.castSucc)
          rw [h1, Int.add_assoc]
          rfl
      have hmul_eq : (r₁ + 1) * R = r₁ * R + R := Nat.succ_mul r₁ R
      have hreindex : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (G₁ : Fin n₁ → Int) (G₂ : Fin n₂ → Int),
          (∀ i : Fin n₁, G₁ i = G₂ ⟨i.val, heq ▸ i.isLt⟩) → finSum G₁ = finSum G₂ := by
        intro n₁ n₂ heq
        subst heq
        intro G₁ G₂ h
        exact finSum_congr h
      have hG := hsplit (r₁ * R) R (fun k : Fin (r₁ * R + R) =>
        F ⟨k.val / R, div_lt_of_lt_mul_right (by have hlt := k.isLt; rw [hmul_eq]; exact hlt)⟩
          ⟨k.val % R, Nat.mod_lt _ (Nat.succ_pos r₂)⟩)
      have hmain : finSum (fun k : Fin ((r₁ + 1) * R) =>
          F ⟨k.val / R, div_lt_of_lt_mul_right k.isLt⟩
            ⟨k.val % R, Nat.mod_lt _ (Nat.succ_pos r₂)⟩) =
          finSum (fun k : Fin (r₁ * R + R) =>
            F ⟨k.val / R, div_lt_of_lt_mul_right (by have hlt := k.isLt; rw [hmul_eq]; exact hlt)⟩
              ⟨k.val % R, Nat.mod_lt _ (Nat.succ_pos r₂)⟩) :=
        hreindex _ _ hmul_eq _ _ (fun _ => rfl)
      rw [hmain, hG]
      have hleft : finSum (fun i : Fin (r₁ * R) =>
          F ⟨i.val / R, div_lt_of_lt_mul_right (by have := i.isLt; rw [hmul_eq]; omega)⟩
            ⟨i.val % R, Nat.mod_lt _ (Nat.succ_pos r₂)⟩) =
          finSum (fun i : Fin r₁ => finSum (fun j : Fin R => F i.castSucc j)) := by
        rw [← ih (fun i j => F i.castSucc j)]
        exact finSum_congr fun _ => rfl
      have hright : finSum (fun j : Fin R =>
          F ⟨(r₁ * R + j.val) / R, div_lt_of_lt_mul_right (by have := j.isLt; rw [hmul_eq]; omega)⟩
            ⟨(r₁ * R + j.val) % R, Nat.mod_lt _ (Nat.succ_pos r₂)⟩) =
          finSum (fun j : Fin R => F (Fin.last r₁) j) := by
        apply finSum_congr
        intro j
        have hdiv : (r₁ * R + j.val) / R = r₁ := by
          rw [Nat.mul_comm r₁ R, Nat.mul_add_div (Nat.succ_pos r₂), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hmod : (r₁ * R + j.val) % R = j.val := by
          rw [Nat.mul_comm r₁ R, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hf1 : (⟨(r₁ * R + j.val) / R, div_lt_of_lt_mul_right (by have := j.isLt; rw [hmul_eq]; omega)⟩ : Fin (r₁ + 1)) =
            Fin.last r₁ := Fin.ext hdiv
        have hf2 : (⟨(r₁ * R + j.val) % R, Nat.mod_lt _ (Nat.succ_pos r₂)⟩ : Fin R) = j := Fin.ext hmod
        rw [hf1, hf2]
      rw [hleft, hright]
      rfl

/-- Pointwise multiplication (`CountDeriv.combine`) multiplies factor-rank (`r₁ * r₂`). -/
theorem hasFactorRank_mul {α β : Type} {f₁ f₂ : α → β → Int} {r₁ r₂ : Nat}
    (h₁ : HasFactorRank f₁ r₁) (h₂ : HasFactorRank f₂ r₂) :
    HasFactorRank (fun a b => f₁ a b * f₂ a b) (r₁ * r₂) := by
  obtain ⟨g₁, k₁, hf₁⟩ := h₁
  obtain ⟨g₂, k₂, hf₂⟩ := h₂
  refine ⟨fun idx a =>
      g₁ ⟨idx.val / r₂, by cases r₂ with | zero => exact False.elim (lt_of_mul_zero_absurd idx.isLt) | succ r₂ => exact div_lt_of_lt_mul_right idx.isLt⟩ a *
      g₂ ⟨idx.val % r₂, by cases r₂ with | zero => exact False.elim (lt_of_mul_zero_absurd idx.isLt) | succ r₂ => exact Nat.mod_lt _ (Nat.succ_pos r₂)⟩ a,
    fun idx b =>
      k₁ ⟨idx.val / r₂, by cases r₂ with | zero => exact False.elim (lt_of_mul_zero_absurd idx.isLt) | succ r₂ => exact div_lt_of_lt_mul_right idx.isLt⟩ b *
      k₂ ⟨idx.val % r₂, by cases r₂ with | zero => exact False.elim (lt_of_mul_zero_absurd idx.isLt) | succ r₂ => exact Nat.mod_lt _ (Nat.succ_pos r₂)⟩ b,
    fun a b => ?_⟩
  dsimp only
  rw [hf₁ a b, hf₂ a b]
  have hprod : finSum (fun i : Fin r₁ => g₁ i a * k₁ i b) *
      finSum (fun j : Fin r₂ => g₂ j a * k₂ j b) =
      finSum (fun i : Fin r₁ => finSum (fun j : Fin r₂ => (g₁ i a * g₂ j a) * (k₁ i b * k₂ j b))) := by
    rw [← finSum_mul_right]
    apply finSum_congr
    intro i
    rw [← finSum_mul_left]
    apply finSum_congr
    intro j
    rw [Int.mul_assoc, Int.mul_left_comm (k₁ i b) (g₂ j a), ← Int.mul_assoc]
  rw [hprod, ← finSum_prod_index (fun i j => (g₁ i a * g₂ j a) * (k₁ i b * k₂ j b))]

/-- Summing over a one-sided update (`CountDeriv.project`) NEVER increases factor-rank. -/
theorem hasFactorRank_project_left {α β : Type} {f : α → β → Int} {r : Nat}
    (u₀ u₁ : α → α) (hf : HasFactorRank f r) :
    HasFactorRank (fun a b => f (u₀ a) b + f (u₁ a) b) r := by
  obtain ⟨g, h, hfg⟩ := hf
  refine ⟨fun i a => g i (u₀ a) + g i (u₁ a), h, fun a b => ?_⟩
  dsimp only
  rw [hfg (u₀ a) b, hfg (u₁ a) b, ← finSum_add]
  apply finSum_congr
  intro i
  exact (Int.add_mul (g i (u₀ a)) (g i (u₁ a)) (h i b)).symm

theorem hasFactorRank_project_right {α β : Type} {f : α → β → Int} {r : Nat}
    (u₀ u₁ : β → β) (hf : HasFactorRank f r) :
    HasFactorRank (fun a b => f a (u₀ b) + f a (u₁ b)) r := by
  obtain ⟨g, h, hfg⟩ := hf
  refine ⟨g, fun i b => h i (u₀ b) + h i (u₁ b), fun a b => ?_⟩
  dsimp only
  rw [hfg a (u₀ b), hfg a (u₁ b), ← finSum_add]
  apply finSum_congr
  intro i
  exact (Int.mul_add (g i a) (h i (u₀ b)) (h i (u₁ b))).symm

/-- Constructive search for a nonzero coordinate in `Fin N → Int` (zero `Classical.choice`). -/
private def findNonzeroFin : {N : Nat} → (Fin N → Int) → Option (Fin N)
  | 0, _ => none
  | n + 1, f =>
    if f (Fin.last n) != 0 then some (Fin.last n)
    else (findNonzeroFin (fun i : Fin n => f i.castSucc)).map Fin.castSucc

private theorem findNonzeroFin_some {N : Nat} {f : Fin N → Int} {j : Fin N}
    (h : findNonzeroFin f = some j) : f j ≠ 0 := by
  induction N with
  | zero => cases h
  | succ n ih =>
    unfold findNonzeroFin at h
    cases hc : (f (Fin.last n) != 0) with
    | true =>
      rw [hc] at h; simp only [if_true, Option.some.injEq] at h
      subst h
      exact bne_iff_ne.mp hc
    | false =>
      rw [hc] at h; simp only [Bool.false_eq_true, if_false] at h
      cases hf : findNonzeroFin (fun i : Fin n => f i.castSucc) with
      | none => rw [hf] at h; cases h
      | some j' =>
        rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact ih hf

private theorem findNonzeroFin_none {N : Nat} {f : Fin N → Int}
    (h : findNonzeroFin f = none) : ∀ j : Fin N, f j = 0 := by
  induction N with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
    unfold findNonzeroFin at h
    cases hc : (f (Fin.last n) != 0) with
    | true => rw [hc] at h; simp at h
    | false =>
      rw [hc] at h; simp only [Bool.false_eq_true, if_false] at h
      have hlast : f (Fin.last n) = 0 := by
        by_cases hz : f (Fin.last n) = 0
        · exact hz
        · rw [bne_iff_ne.mpr hz] at hc; exact Bool.noConfusion hc
      have hnone : findNonzeroFin (fun i : Fin n => f i.castSucc) = none := by
        cases hf : findNonzeroFin (fun i : Fin n => f i.castSucc) with
        | none => rfl
        | some j' => rw [hf] at h; cases h
      intro j
      by_cases hjl : j = Fin.last n
      · subst hjl; exact hlast
      · have hjlt : j.val < n := by
          have := j.isLt
          have hne : j.val ≠ n := fun hv => hjl (Fin.ext hv)
          omega
        exact ih hnone ⟨j.val, hjlt⟩

/-- Delete index `j₀ : Fin (m + 1)`, embedding `Fin m → Fin (m + 1)`. -/
private def skipIdx {m : Nat} (j₀ : Fin (m + 1)) (k : Fin m) : Fin (m + 1) :=
  if h : k.val < j₀.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

private theorem skipIdx_ne {m : Nat} (j₀ : Fin (m + 1)) (k : Fin m) : skipIdx j₀ k ≠ j₀ := by
  unfold skipIdx
  by_cases h : k.val < j₀.val
  · rw [dif_pos h]; intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  · rw [dif_neg h]; intro heq; have := congrArg Fin.val heq; dsimp only at this; omega

private theorem finSum_extract {m : Nat} (j₀ : Fin (m + 1)) (f : Fin (m + 1) → Int) :
    finSum f = f j₀ + finSum (fun k : Fin m => f (skipIdx j₀ k)) := by
  induction m with
  | zero =>
    have hj : j₀ = Fin.last 0 := Fin.ext (by have := j₀.isLt; simp only [Fin.val_last]; omega)
    subst hj
    simp only [finSum]; omega
  | succ m ih =>
    by_cases hlast : j₀ = Fin.last (m + 1)
    · subst hlast
      change finSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) =
        f (Fin.last (m + 1)) + finSum (fun k : Fin (m + 1) => f (skipIdx (Fin.last (m + 1)) k))
      have hsk : ∀ k : Fin (m + 1), skipIdx (Fin.last (m + 1)) k = k.castSucc := by
        intro k; unfold skipIdx
        rw [dif_pos (by simp only [Fin.val_last]; exact k.isLt)]; rfl
      have hcongr : finSum (fun k : Fin (m + 1) => f (skipIdx (Fin.last (m + 1)) k)) =
          finSum (fun k : Fin (m + 1) => f k.castSucc) :=
        finSum_congr fun k => by rw [hsk k]
      rw [hcongr, Int.add_comm]
    · have hjlt : j₀.val < m + 1 := by
        have := j₀.isLt
        have hne : j₀.val ≠ m + 1 := fun hv => hlast (Fin.ext hv)
        omega
      let j₀' : Fin (m + 1) := ⟨j₀.val, hjlt⟩
      have hjeq : j₀ = j₀'.castSucc := Fin.ext rfl
      have hrec := ih j₀' (fun i : Fin (m + 1) => f i.castSucc)
      change finSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) =
        f j₀ + (finSum (fun k : Fin m => f (skipIdx j₀ k.castSucc)) + f (skipIdx j₀ (Fin.last m)))
      have hsk_last : skipIdx j₀ (Fin.last m) = Fin.last (m + 1) := by
        unfold skipIdx
        have hnot : ¬ (Fin.last m).val < j₀.val := by simp only [Fin.val_last]; omega
        rw [dif_neg hnot]; exact Fin.ext (by simp)
      have hsk_cast : ∀ k : Fin m, skipIdx j₀ k.castSucc = (skipIdx j₀' k).castSucc := by
        intro k
        unfold skipIdx
        by_cases h : k.val < j₀'.val
        · have h' : k.castSucc.val < j₀.val := h
          rw [dif_pos h', dif_pos h]; rfl
        · have h' : ¬ k.castSucc.val < j₀.val := h
          rw [dif_neg h', dif_neg h]; rfl
      have hcongr : finSum (fun k : Fin m => f (skipIdx j₀ k.castSucc)) =
          finSum (fun k : Fin m => f (skipIdx j₀' k).castSucc) :=
        finSum_congr fun k => by rw [hsk_cast k]
      rw [hsk_last, hcongr, hrec, hjeq]
      omega

/-- **Division-Free `Int` Linear Dependence Theorem (`int_linear_dep_of_lt`):**
    Any `N` vectors in `Int^r` with `r < N` have a nontrivial `Int` linear dependency
    (zero division, zero Mathlib, zero `Classical.choice`). -/
theorem int_linear_dep_of_lt :
    ∀ (r N : Nat), r < N → ∀ (v : Fin N → Fin r → Int),
      ∃ c : Fin N → Int, (∃ j : Fin N, c j ≠ 0) ∧
        ∀ i : Fin r, finSum (fun j : Fin N => c j * v j i) = 0 := by
  intro r
  induction r with
  | zero =>
    intro N hlt v
    refine ⟨fun _ => 1, ⟨⟨0, hlt⟩, Int.one_ne_zero⟩, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro N hlt v
    cases N with
    | zero => exact False.elim (Nat.not_lt_zero _ hlt)
    | succ m =>
      let a : Fin (m + 1) → Int := fun j => v j (Fin.last r)
      cases hnz : findNonzeroFin a with
      | none =>
        have ha0 : ∀ j, a j = 0 := findNonzeroFin_none hnz
        obtain ⟨c, hcnz, hcz⟩ := ih (m + 1) (by omega) (fun j i => v j i.castSucc)
        refine ⟨c, hcnz, fun i => ?_⟩
        by_cases hlast : i = Fin.last r
        · subst hlast
          have h0 : ∀ j, c j * v j (Fin.last r) = 0 := fun j => by
            have : v j (Fin.last r) = 0 := ha0 j
            rw [this, Int.mul_zero]
          rw [finSum_congr h0, finSum_zero]
        · have hilt : i.val < r := by
            have := i.isLt
            have hne : i.val ≠ r := fun hv => hlast (Fin.ext hv)
            omega
          exact hcz ⟨i.val, hilt⟩
      | some j₀ =>
        have ha0 : a j₀ ≠ 0 := findNonzeroFin_some hnz
        let w : Fin m → Fin r → Int := fun k i =>
          a j₀ * v (skipIdx j₀ k) i.castSucc - a (skipIdx j₀ k) * v j₀ i.castSucc
        obtain ⟨d, ⟨k₀, hdk₀⟩, hdz⟩ := ih m (by omega) w
        -- Construct `c : Fin (m + 1) → Int`: `c j₀ = -∑_k d k * a (skipIdx j₀ k)`,
        -- `c (skipIdx j₀ k) = a j₀ * d k`.
        let c : Fin (m + 1) → Int := fun j =>
          if h1 : j.val < j₀.val then a j₀ * d ⟨j.val, by omega⟩
          else if h2 : j.val = j₀.val then -(finSum (fun k : Fin m => d k * a (skipIdx j₀ k)))
          else a j₀ * d ⟨j.val - 1, by omega⟩
        have hc_j₀ : c j₀ = -(finSum (fun k : Fin m => d k * a (skipIdx j₀ k))) := by
          unfold c
          rw [dif_neg (Nat.lt_irrefl j₀.val), dif_pos rfl]
        have hc_skip : ∀ k : Fin m, c (skipIdx j₀ k) = a j₀ * d k := by
          intro k
          unfold c skipIdx
          by_cases h : k.val < j₀.val
          · rw [dif_pos h, dif_pos h]
          · rw [dif_neg h, dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega)]
            have hsub : (⟨k.val + 1 - 1, by have := k.isLt; omega⟩ : Fin m) = k :=
              Fin.ext (by dsimp only; omega)
            rw [hsub]
        refine ⟨c, ⟨skipIdx j₀ k₀, ?_⟩, fun i => ?_⟩
        · rw [hc_skip k₀]
          exact Int.mul_ne_zero ha0 hdk₀
        · rw [finSum_extract j₀ (fun j => c j * v j i), hc_j₀]
          have hskip_rw : finSum (fun k : Fin m => c (skipIdx j₀ k) * v (skipIdx j₀ k) i) =
              finSum (fun k : Fin m => (a j₀ * d k) * v (skipIdx j₀ k) i) :=
            finSum_congr fun k => by rw [hc_skip k]
          rw [hskip_rw]
          by_cases hlast : i = Fin.last r
          · subst hlast
            change -(finSum fun k : Fin m => d k * a (skipIdx j₀ k)) * a j₀ +
              finSum (fun k : Fin m => (a j₀ * d k) * a (skipIdx j₀ k)) = 0
            have hpull : finSum (fun k : Fin m => (a j₀ * d k) * a (skipIdx j₀ k)) =
                a j₀ * finSum (fun k : Fin m => d k * a (skipIdx j₀ k)) := by
              rw [← finSum_mul_left]
              exact finSum_congr fun k => Int.mul_assoc (a j₀) (d k) (a (skipIdx j₀ k))
            rw [hpull, Int.neg_mul, Int.mul_comm (finSum _) (a j₀)]
            omega
          · have hilt : i.val < r := by
              have := i.isLt
              have hne : i.val ≠ r := fun hv => hlast (Fin.ext hv)
              omega
            let i' : Fin r := ⟨i.val, hilt⟩
            have hieq : i = i'.castSucc := Fin.ext rfl
            rw [hieq]
            have hdist : -(finSum fun k : Fin m => d k * a (skipIdx j₀ k)) * v j₀ i'.castSucc =
                finSum (fun k : Fin m => -(d k * (a (skipIdx j₀ k) * v j₀ i'.castSucc))) := by
              rw [Int.neg_mul, ← finSum_mul_right]
              have hneg : ∀ (n : Nat) (g : Fin n → Int), -(finSum g) = finSum (fun k => -(g k)) := by
                intro n g
                induction n with
                | zero => rfl
                | succ n ihn => unfold finSum; rw [Int.neg_add, ihn]
              rw [hneg]
              exact finSum_congr fun k => by rw [Int.mul_assoc]
            rw [hdist, ← finSum_add]
            have hmatch : finSum (fun k : Fin m =>
                -(d k * (a (skipIdx j₀ k) * v j₀ i'.castSucc)) +
                  (a j₀ * d k) * v (skipIdx j₀ k) i'.castSucc) =
                finSum (fun k : Fin m => d k * w k i') := by
              apply finSum_congr
              intro k
              unfold w
              rw [Int.mul_sub, Int.mul_comm (a j₀) (d k), Int.mul_assoc]
              omega
            rw [hmatch]
            exact hdz i'

/-- **Exact `Int` Identity Matrix Factor-Rank Lower Bound:**
    Any rank-`r` bilinear factorization of the `N × N` identity matrix over `Int` satisfies `N ≤ r`. -/
theorem identity_factor_rank_ge (N r : Nat)
    (h : HasFactorRank (fun (x y : Fin N) => if x = y then (1 : Int) else 0) r) :
    N ≤ r := by
  by_cases hle : N ≤ r
  · exact hle
  · exfalso
    obtain ⟨g, k, hgk⟩ := h
    obtain ⟨c, ⟨y₀, hcy₀⟩, hcz⟩ := int_linear_dep_of_lt r N (by omega) (fun x i => g i x)
    have h1 : finSum (fun x : Fin N => c x * (if x = y₀ then (1 : Int) else 0)) = c y₀ := by
      have hc : ∀ x : Fin N, c x * (if x = y₀ then (1 : Int) else 0) = if x = y₀ then c y₀ else 0 := by
        intro x
        by_cases hxy : x = y₀
        · subst hxy; rw [if_pos rfl, if_pos rfl, Int.mul_one]
        · rw [if_neg hxy, if_neg hxy, Int.mul_zero]
      rw [finSum_congr hc]
      exact finSum_delta y₀ (c y₀)
    have h2 : finSum (fun x : Fin N => c x * (if x = y₀ then (1 : Int) else 0)) = 0 := by
      have hsub : ∀ x : Fin N, c x * (if x = y₀ then (1 : Int) else 0) =
          finSum (fun i : Fin r => (c x * g i x) * k i y₀) := by
        intro x
        have hxy : (if x = y₀ then (1 : Int) else 0) = finSum (fun i : Fin r => g i x * k i y₀) := hgk x y₀
        rw [hxy, ← finSum_mul_left]
        exact finSum_congr fun i => (Int.mul_assoc (c x) (g i x) (k i y₀)).symm
      rw [finSum_congr hsub, finSum_swap]
      have hz : ∀ i : Fin r, finSum (fun x : Fin N => (c x * g i x) * k i y₀) = 0 := by
        intro i
        rw [finSum_mul_right, hcz i, Int.zero_mul]
      rw [finSum_congr hz, finSum_zero]
    exact hcy₀ (h1.symm.trans h2)

/-- Bit-vector bijection `Fin (2 ^ k) ↔ (Fin k → Bool)` for `k`-wire exact equality. -/
def bitsOfFin (k : Nat) (x : Fin (2 ^ k)) : Fin k → Bool :=
  fun i => x.val.testBit i.val

def finOfBits : (k : Nat) → (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, f =>
    let rest := finOfBits k (fun i => f i.castSucc)
    ⟨rest.val + if f (Fin.last k) then 2 ^ k else 0, by
      have hlt := rest.isLt
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      cases f (Fin.last k) <;> simp <;> omega⟩

theorem bitsOfFin_finOfBits (k : Nat) (f : Fin k → Bool) :
    bitsOfFin k (finOfBits k f) = f := by
  funext i
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    unfold bitsOfFin finOfBits
    dsimp only
    by_cases hlast : i = Fin.last k
    · subst hlast
      have hlt := (finOfBits k fun j => f j.castSucc).isLt
      cases hb : f (Fin.last k) with
      | false =>
        simp only [Bool.false_eq_true, if_false, Nat.add_zero, Fin.val_last]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
      | true =>
        simp only [if_true, Fin.val_last]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : ((finOfBits k fun j => f j.castSucc).val + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt]
        rw [hdiv]; rfl
    · have hilt : i.val < k := by
        have := i.isLt
        have hne : i.val ≠ k := fun hv => hlast (Fin.ext hv)
        omega
      let i' : Fin k := ⟨i.val, hilt⟩
      have hieq : i = i'.castSucc := Fin.ext rfl
      have hrec := ih (fun j => f j.castSucc) i'
      unfold bitsOfFin at hrec
      cases hb : f (Fin.last k) with
      | false =>
        simp only [Bool.false_eq_true, if_false, Nat.add_zero]
        rw [hieq]; exact hrec
      | true =>
        simp only [if_true]
        let v := (finOfBits k fun j => f j.castSucc).val
        have hsplit : 2 ^ k = 2 ^ i.val * 2 ^ (k - i.val) := by
          have heq : i.val + (k - i.val) = k := by omega
          rw [← Nat.pow_add, heq]
        have heven : ∃ m, 2 ^ (k - i.val) = 2 * m := by
          have h1 : k - i.val = (k - i.val - 1) + 1 := by omega
          refine ⟨2 ^ (k - i.val - 1), ?_⟩
          have h2 : 2 ^ ((k - i.val - 1) + 1) = 2 * 2 ^ (k - i.val - 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [← h1] at h2
          exact h2
        obtain ⟨m, hm⟩ := heven
        have hdiv : (v + 2 ^ k) / 2 ^ i.val = v / 2 ^ i.val + 2 * m := by
          rw [hsplit, hm, Nat.mul_comm (2 ^ i.val) (2 * m), Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        have hmod : (v / 2 ^ i.val + 2 * m) % 2 = (v / 2 ^ i.val) % 2 := by omega
        change (v + 2 ^ k).testBit i.val = f i
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm, Nat.and_one_is_mod,
            hmod, ← Nat.and_one_is_mod, Nat.and_comm, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
        change (finOfBits k fun j => f j.castSucc).val.testBit i'.val = f i
        rw [hieq]; exact hrec

theorem bitsOfFin_injective (k : Nat) {x y : Fin (2 ^ k)} (h : bitsOfFin k x = bitsOfFin k y) :
    x = y := by
  have hval : ∀ (k a b : Nat), a < 2 ^ k → b < 2 ^ k →
      (∀ i : Fin k, a.testBit i.val = b.testBit i.val) → a = b := by
    intro k
    induction k with
    | zero => intro a b ha hb _; omega
    | succ k ih =>
      intro a b ha hb hall
      have hdiva : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
      have hdivb : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
      have hdiv_eq : a / 2 = b / 2 := by
        apply ih (a / 2) (b / 2) hdiva hdivb
        intro i
        have hi := hall ⟨i.val + 1, by omega⟩
        simp only [Nat.testBit_succ] at hi
        exact hi
      have hbit0 := hall ⟨0, Nat.succ_pos k⟩
      simp only [Nat.testBit_zero] at hbit0
      have hmod_eq : a % 2 = b % 2 := by
        cases ha2 : a % 2 with
        | zero =>
          cases hb2 : b % 2 with
          | zero => rfl
          | succ m =>
            have hb1 : b % 2 = 1 := by omega
            rw [ha2, hb1] at hbit0; exact absurd hbit0 (by decide)
        | succ m =>
          have ha1 : a % 2 = 1 := by omega
          cases hb2 : b % 2 with
          | zero => rw [ha1, hb2] at hbit0; exact absurd hbit0 (by decide)
          | succ m' => omega
      omega
  exact Fin.ext (hval k x.val y.val x.isLt y.isLt (fun i => congrFun h i))

/-- Constructive Boolean equality on `Fin k → Bool` (zero `Classical.choice`). -/
def eqAssign (k : Nat) (α β : Fin k → Bool) : Bool :=
  (List.finRange k).all fun i => α i == β i

theorem eqAssign_eq_true_iff (k : Nat) (α β : Fin k → Bool) :
    eqAssign k α β = true ↔ α = β := by
  constructor
  · intro h
    funext i
    exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))
  · rintro rfl
    unfold eqAssign
    rw [List.all_eq_true]
    intro i _
    exact beq_self_eq_true (α i)

/-- **Parallel `k`-Wire Exact Equality Factor-Rank Lower Bound (`2 ^ k ≤ r`):**
    Any `Int` bilinear factorization of `k`-wire exact equality `fun α β => if eqAssign k α β then 1 else 0`
    on `(Fin k → Bool) × (Fin k → Bool)` requires factor-rank `r ≥ 2 ^ k`. -/
theorem parallel_eq_factor_rank_ge_two_pow (k r : Nat)
    (h : HasFactorRank (fun (α β : Fin k → Bool) => if eqAssign k α β then (1 : Int) else 0) r) :
    2 ^ k ≤ r := by
  obtain ⟨g, hfn, hfg⟩ := h
  apply identity_factor_rank_ge (2 ^ k) r
  refine ⟨fun i x => g i (bitsOfFin k x), fun i y => hfn i (bitsOfFin k y), fun x y => ?_⟩
  dsimp only
  have hiff : (x = y) ↔ (eqAssign k (bitsOfFin k x) (bitsOfFin k y) = true) :=
    ⟨fun hxy => (eqAssign_eq_true_iff k _ _).mpr (hxy ▸ rfl),
     fun heq => bitsOfFin_injective k ((eqAssign_eq_true_iff k _ _).mp heq)⟩
  by_cases hxy : x = y
  · rw [if_pos hxy, ← hfg (bitsOfFin k x) (bitsOfFin k y)]; dsimp only; rw [if_pos (hiff.mp hxy)]
  · rw [if_neg hxy, ← hfg (bitsOfFin k x) (bitsOfFin k y)]; dsimp only; rw [if_neg (fun heq => hxy (hiff.mpr heq))]

/-- Core-only deduplication and index lookup on `List Nat`. -/
private def dedupNat : List Nat → List Nat
  | [] => []
  | a :: xs => if xs.contains a then dedupNat xs else a :: dedupNat xs

private theorem mem_dedupNat_iff {a : Nat} : ∀ {xs : List Nat}, a ∈ dedupNat xs ↔ a ∈ xs
  | [] => ⟨fun h => h, fun h => h⟩
  | b :: xs => by
    unfold dedupNat
    cases hc : xs.contains b with
    | true =>
      simp only [if_true, mem_dedupNat_iff, List.mem_cons]
      have hb : b ∈ xs := List.contains_iff_mem.mp hc
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun hab => hab ▸ hb) id⟩
    | false =>
      simp only [Bool.false_eq_true, if_false, List.mem_cons, mem_dedupNat_iff]

private theorem dedupNat_nodup : ∀ xs : List Nat, (dedupNat xs).Nodup
  | [] => List.nodup_nil
  | b :: xs => by
    unfold dedupNat
    cases hc : xs.contains b with
    | true => simp only [if_true]; exact dedupNat_nodup xs
    | false =>
      simp only [Bool.false_eq_true, if_false, List.nodup_cons, mem_dedupNat_iff]
      refine ⟨fun hb => ?_, dedupNat_nodup xs⟩
      rw [List.contains_iff_mem.mpr hb] at hc; exact Bool.noConfusion hc

private def findIdxNat (p : Nat) : List Nat → Option Nat
  | [] => none
  | a :: xs => if a == p then some 0 else (findIdxNat p xs).map (· + 1)

private theorem findIdxNat_get_of_nodup :
    ∀ (l : List Nat), l.Nodup → ∀ (i : Fin l.length), findIdxNat (l.get i) l = some i.val
  | [], _, i => Fin.elim0 i
  | a :: xs, hnd, i => by
    rw [List.nodup_cons] at hnd
    cases i using Fin.cases with
    | zero =>
      change (if a == a then some 0 else _) = some 0
      rw [nat_beq_self]; rfl
    | succ j =>
      have hne : (a == xs.get j) = false :=
        nat_beq_false (fun heq => hnd.1 (heq ▸ List.get_mem xs j))
      change (if a == xs.get j then some 0 else (findIdxNat (xs.get j) xs).map (· + 1)) = some (j.val + 1)
      rw [hne, if_neg (by decide), findIdxNat_get_of_nodup xs hnd.2 j]
      rfl

/-- Combine left assignment `α : Fin k → Bool` on ports `0..k-1` and right assignment
    `β : Fin k → Bool` on ports `k..2k-1` (defaulting to `false` elsewhere). -/
def splitAssign (k : Nat) (α β : Fin k → Bool) (p : Nat) : Bool :=
  if h1 : p < k then α ⟨p, h1⟩
  else if h2 : p < 2 * k then β ⟨p - k, by omega⟩
  else false

/-- Any `CountDeriv` node `d` has factor-rank across the `(0..k-1 | k..2k-1)` cut bounded by
    `2 ^ (leftLivePorts.length)` (and symmetrically `2 ^ (rightLivePorts.length)`), REGARDLESS of
    how many times `d` reuses reports! -/
theorem countDeriv_factorRank_le_left {rs : List (Report Nat)} (k : Nat) (d : CountDeriv rs) :
    let leftPorts := dedupNat (d.ports.filter fun p => decide (p < k))
    HasFactorRank (fun (α β : Fin k → Bool) => (d.eval (splitAssign k α β) : Int))
      (2 ^ leftPorts.length) := by
  intro leftPorts
  let assignOf (x : Fin (2 ^ leftPorts.length)) : Fin k → Bool := fun j =>
    match findIdxNat j.val leftPorts with
    | some idx => x.val.testBit idx
    | none => false
  let matchesLeft (x : Fin (2 ^ leftPorts.length)) (α : Fin k → Bool) : Bool :=
    (List.finRange leftPorts.length).all fun idx =>
      let p := leftPorts.get idx
      if h : p < k then α ⟨p, h⟩ == x.val.testBit idx.val else true
  refine ⟨fun x α => if matchesLeft x α then 1 else 0,
          fun x β => (d.eval (splitAssign k (assignOf x) β) : Int),
          fun α β => ?_⟩
  let bitsα : Fin leftPorts.length → Bool := fun idx =>
    let p := leftPorts.get idx
    if h : p < k then α ⟨p, h⟩ else false
  let x₀ : Fin (2 ^ leftPorts.length) := finOfBits leftPorts.length bitsα
  have hmatch_iff : ∀ x : Fin (2 ^ leftPorts.length), matchesLeft x α = true ↔ x = x₀ := by
    intro x
    constructor
    · intro hm
      apply bitsOfFin_injective leftPorts.length
      rw [bitsOfFin_finOfBits]
      funext idx
      have hall := List.all_eq_true.mp hm idx (List.mem_finRange idx)
      dsimp only at hall
      have hlt : leftPorts.get idx < k := by
        have hmem : leftPorts.get idx ∈ leftPorts := List.get_mem leftPorts idx
        have hmem' : leftPorts.get idx ∈ d.ports.filter fun p => decide (p < k) :=
          mem_dedupNat_iff.mp hmem
        exact of_decide_eq_true (List.mem_filter.mp hmem').2
      rw [dif_pos hlt] at hall
      unfold bitsOfFin bitsα
      rw [dif_pos hlt]
      exact (beq_iff_eq.mp hall).symm
    · rintro rfl
      unfold matchesLeft
      rw [List.all_eq_true]
      intro idx _
      have htb : x₀.val.testBit idx.val = bitsα idx :=
        congrFun (bitsOfFin_finOfBits leftPorts.length bitsα) idx
      dsimp only
      rw [htb]
      dsimp only [bitsα]
      by_cases h : leftPorts.get idx < k
      · rw [dif_pos h, dif_pos h, beq_self_eq_true]
      · rw [dif_neg h]
  have hnd : leftPorts.Nodup := dedupNat_nodup _
  have hlocal : d.eval (splitAssign k (assignOf x₀) β) = d.eval (splitAssign k α β) := by
    apply countDeriv_local d
    intro p hp
    unfold splitAssign
    by_cases h1 : p < k
    · rw [dif_pos h1, dif_pos h1]
      have hmem : p ∈ leftPorts :=
        mem_dedupNat_iff.mpr (List.mem_filter.mpr ⟨hp, decide_eq_true h1⟩)
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
      have hidxOf : findIdxNat p leftPorts = some idx.val := by
        rw [← hidx]; exact findIdxNat_get_of_nodup leftPorts hnd idx
      unfold assignOf
      dsimp only
      rw [hidxOf]
      dsimp only
      have htb : x₀.val.testBit idx.val = bitsα idx :=
        congrFun (bitsOfFin_finOfBits leftPorts.length bitsα) idx
      rw [htb]
      dsimp only [bitsα]
      have hp_eq : leftPorts.get idx = p := hidx
      have hlt : leftPorts.get idx < k := hp_eq ▸ h1
      rw [dif_pos hlt]
      exact congrArg α (Fin.ext hp_eq)
    · rw [dif_neg h1, dif_neg h1]
  have hsum : finSum (fun x : Fin (2 ^ leftPorts.length) =>
      (if matchesLeft x α = true then (1 : Int) else 0) * (d.eval (splitAssign k (assignOf x) β) : Int)) =
      (d.eval (splitAssign k (assignOf x₀) β) : Int) := by
    have hc : ∀ x : Fin (2 ^ leftPorts.length),
        (if matchesLeft x α = true then (1 : Int) else 0) * (d.eval (splitAssign k (assignOf x) β) : Int) =
        if x = x₀ then (d.eval (splitAssign k (assignOf x₀) β) : Int) else 0 := by
      intro x
      by_cases hx : x = x₀
      · subst hx
        rw [if_pos ((hmatch_iff x₀).mpr rfl), if_pos rfl, Int.one_mul]
      · have hf : matchesLeft x α ≠ true := fun ht => hx ((hmatch_iff x).mp ht)
        rw [if_neg hf, if_neg hx, Int.zero_mul]
    rw [finSum_congr hc]
    exact finSum_delta x₀ _
  rw [hsum, hlocal]

/-- Symmetrically, `d`'s factor-rank across `(0..k-1 | k..2k-1)` is bounded by `2 ^ rightPorts.length`. -/
theorem countDeriv_factorRank_le_right {rs : List (Report Nat)} (k : Nat) (d : CountDeriv rs) :
    let rightPorts := dedupNat (d.ports.filter fun p => decide (k ≤ p ∧ p < 2 * k))
    HasFactorRank (fun (α β : Fin k → Bool) => (d.eval (splitAssign k α β) : Int))
      (2 ^ rightPorts.length) := by
  intro rightPorts
  let assignOf (y : Fin (2 ^ rightPorts.length)) : Fin k → Bool := fun j =>
    match findIdxNat (k + j.val) rightPorts with
    | some idx => y.val.testBit idx
    | none => false
  let matchesRight (y : Fin (2 ^ rightPorts.length)) (β : Fin k → Bool) : Bool :=
    (List.finRange rightPorts.length).all fun idx =>
      let p := rightPorts.get idx
      if h : k ≤ p ∧ p < 2 * k then β ⟨p - k, by omega⟩ == y.val.testBit idx.val else true
  refine ⟨fun y α => (d.eval (splitAssign k α (assignOf y)) : Int),
          fun y β => if matchesRight y β then 1 else 0,
          fun α β => ?_⟩
  let bitsβ : Fin rightPorts.length → Bool := fun idx =>
    let p := rightPorts.get idx
    if h : k ≤ p ∧ p < 2 * k then β ⟨p - k, by omega⟩ else false
  let y₀ : Fin (2 ^ rightPorts.length) := finOfBits rightPorts.length bitsβ
  have hmatch_iff : ∀ y : Fin (2 ^ rightPorts.length), matchesRight y β = true ↔ y = y₀ := by
    intro y
    constructor
    · intro hm
      apply bitsOfFin_injective rightPorts.length
      rw [bitsOfFin_finOfBits]
      funext idx
      have hall := List.all_eq_true.mp hm idx (List.mem_finRange idx)
      dsimp only at hall
      have hbounds : k ≤ rightPorts.get idx ∧ rightPorts.get idx < 2 * k := by
        have hmem : rightPorts.get idx ∈ rightPorts := List.get_mem rightPorts idx
        have hmem' : rightPorts.get idx ∈ d.ports.filter fun p => decide (k ≤ p ∧ p < 2 * k) :=
          mem_dedupNat_iff.mp hmem
        exact of_decide_eq_true (List.mem_filter.mp hmem').2
      rw [dif_pos hbounds] at hall
      unfold bitsOfFin bitsβ
      rw [dif_pos hbounds]
      exact (beq_iff_eq.mp hall).symm
    · rintro rfl
      unfold matchesRight
      rw [List.all_eq_true]
      intro idx _
      have htb : y₀.val.testBit idx.val = bitsβ idx :=
        congrFun (bitsOfFin_finOfBits rightPorts.length bitsβ) idx
      dsimp only
      rw [htb]
      dsimp only [bitsβ]
      by_cases h : k ≤ rightPorts.get idx ∧ rightPorts.get idx < 2 * k
      · rw [dif_pos h, dif_pos h, beq_self_eq_true]
      · rw [dif_neg h]
  have hnd : rightPorts.Nodup := dedupNat_nodup _
  have hlocal : d.eval (splitAssign k α (assignOf y₀)) = d.eval (splitAssign k α β) := by
    apply countDeriv_local d
    intro p hp
    unfold splitAssign
    by_cases h1 : p < k
    · rw [dif_pos h1, dif_pos h1]
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : p < 2 * k
      · rw [dif_pos h2, dif_pos h2]
        have hbounds : k ≤ p ∧ p < 2 * k := ⟨by omega, h2⟩
        have hmem : p ∈ rightPorts :=
          mem_dedupNat_iff.mpr (List.mem_filter.mpr ⟨hp, decide_eq_true hbounds⟩)
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
        have hidxOf : findIdxNat p rightPorts = some idx.val := by
          rw [← hidx]; exact findIdxNat_get_of_nodup rightPorts hnd idx
        unfold assignOf
        dsimp only
        have hkp : k + (p - k) = p := by omega
        rw [hkp, hidxOf]
        dsimp only
        have htb : y₀.val.testBit idx.val = bitsβ idx :=
          congrFun (bitsOfFin_finOfBits rightPorts.length bitsβ) idx
        rw [htb]
        dsimp only [bitsβ]
        have hp_eq : rightPorts.get idx = p := hidx
        have hbounds' : k ≤ rightPorts.get idx ∧ rightPorts.get idx < 2 * k := hp_eq ▸ hbounds
        rw [dif_pos hbounds']
        exact congrArg β (Fin.ext (by dsimp only; rw [hp_eq]))
      · rw [dif_neg h2, dif_neg h2]
  have hsum : finSum (fun y : Fin (2 ^ rightPorts.length) =>
      (d.eval (splitAssign k α (assignOf y)) : Int) * (if matchesRight y β = true then (1 : Int) else 0)) =
      (d.eval (splitAssign k α (assignOf y₀)) : Int) := by
    have hc : ∀ y : Fin (2 ^ rightPorts.length),
        (d.eval (splitAssign k α (assignOf y)) : Int) * (if matchesRight y β = true then (1 : Int) else 0) =
        if y = y₀ then (d.eval (splitAssign k α (assignOf y₀)) : Int) else 0 := by
      intro y
      by_cases hy : y = y₀
      · subst hy
        rw [if_pos ((hmatch_iff y₀).mpr rfl), if_pos rfl, Int.mul_one]
      · have hf : matchesRight y β ≠ true := fun ht => hy ((hmatch_iff y).mp ht)
        rw [if_neg hf, if_neg hy, Int.mul_zero]
    rw [finSum_congr hc]
    exact finSum_delta y₀ _
  rw [hsum, hlocal]

/-- **General `CountDeriv` Factor-Rank / Port-Arity Lower Bound (Arbitrary Report Reuse Permitted):**
    If ANY `CountDeriv rs` (not restricted to read-once contractions!) computes `k`-wire exact
    equality across ports `0..k-1` vs `k..2k-1`, then it MUST retain at least `k` live ports on the
    left side AND at least `k` live ports on the right side, forcing `peakArity ≥ 2 * k` and
    `totalEntries ≥ 2 ^ (2 * k)`. -/
theorem parallel_eq_countDeriv_ports_ge {rs : List (Report Nat)} (k : Nat) (d : CountDeriv rs)
    (heq : ∀ α β : Fin k → Bool,
      d.eval (splitAssign k α β) = if eqAssign k α β then 1 else 0) :
    2 * k ≤ d.ports.length ∧ 2 * k ≤ d.peakArity ∧ 2 ^ (2 * k) ≤ d.totalEntries := by
  let leftPorts := dedupNat (d.ports.filter fun p => decide (p < k))
  let rightPorts := dedupNat (d.ports.filter fun p => decide (k ≤ p ∧ p < 2 * k))
  have hfn_eq : (fun (α β : Fin k → Bool) => (d.eval (splitAssign k α β) : Int)) =
      (fun α β => if eqAssign k α β then (1 : Int) else 0) := by
    funext α β
    rw [heq α β]
    cases eqAssign k α β <;> rfl
  have hL_rk : 2 ^ k ≤ 2 ^ leftPorts.length := by
    have hfr := countDeriv_factorRank_le_left k d
    rw [hfn_eq] at hfr
    exact parallel_eq_factor_rank_ge_two_pow k (2 ^ leftPorts.length) hfr
  have hR_rk : 2 ^ k ≤ 2 ^ rightPorts.length := by
    have hfr := countDeriv_factorRank_le_right k d
    rw [hfn_eq] at hfr
    exact parallel_eq_factor_rank_ge_two_pow k (2 ^ rightPorts.length) hfr
  have hpow_mono_inv : ∀ a b : Nat, 2 ^ a ≤ 2 ^ b → a ≤ b := by
    intro a b h
    by_cases hle : a ≤ b
    · exact hle
    · exfalso
      have hlt : b < a := by omega
      have hpow_lt : ∀ m n : Nat, m < n → 2 ^ m < 2 ^ n := by
        intro m n hmn
        induction n with
        | zero => exact False.elim (Nat.not_lt_zero m hmn)
        | succ n ih =>
          by_cases heq : m = n
          · subst heq; rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := m) (by decide); omega
          · have h1 := ih (by omega)
            rw [Nat.pow_succ]; omega
      have := hpow_lt b a hlt
      omega
  have hLk : k ≤ leftPorts.length := hpow_mono_inv k leftPorts.length hL_rk
  have hRk : k ≤ rightPorts.length := hpow_mono_inv k rightPorts.length hR_rk
  have hdisj_nd : (leftPorts ++ rightPorts).Nodup := by
    rw [List.nodup_append]
    refine ⟨dedupNat_nodup _, dedupNat_nodup _, fun a ha b hb hab => ?_⟩
    subst hab
    have h1 : a < k := of_decide_eq_true (List.mem_filter.mp (mem_dedupNat_iff.mp ha)).2
    have h2 : k ≤ a ∧ a < 2 * k := of_decide_eq_true (List.mem_filter.mp (mem_dedupNat_iff.mp hb)).2
    omega
  have hsub : ∀ p ∈ leftPorts ++ rightPorts, p ∈ d.ports := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact (List.mem_filter.mp (mem_dedupNat_iff.mp h1)).1
    · exact (List.mem_filter.mp (mem_dedupNat_iff.mp h2)).1
  have h2k_le : 2 * k ≤ d.ports.length := by
    have hlen := nodup_subset_length (leftPorts ++ rightPorts) d.ports hdisj_nd hsub
    rw [List.length_append] at hlen
    omega
  refine ⟨h2k_le, Nat.le_trans h2k_le (countDeriv_ports_le_peakArity d),
    Nat.le_trans (Nat.pow_le_pow_right (by decide) h2k_le) (countDeriv_pow_ports_le_totalEntries d)⟩

/-! ## Part 4. Boolean Shadow Semiring Homomorphism (`CountDeriv` ↔ `SupportDeriv`) -/

/-- Support indicator semiring map `σ : Nat → Bool` (`σ(n) = decide (0 < n)`). -/
def sigmaNat (n : Nat) : Bool :=
  decide (0 < n)

theorem sigmaNat_zero : sigmaNat 0 = false := rfl

theorem sigmaNat_eq_false_iff (n : Nat) : sigmaNat n = false ↔ n = 0 := by
  unfold sigmaNat
  by_cases hn : 0 < n
  · rw [decide_eq_true hn]
    exact ⟨fun h => Bool.noConfusion h, fun h => by omega⟩
  · rw [decide_eq_false hn]
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem sigmaNat_add (a b : Nat) : sigmaNat (a + b) = (sigmaNat a || sigmaNat b) := by
  unfold sigmaNat
  by_cases ha : 0 < a
  · rw [decide_eq_true ha, Bool.true_or]
    exact decide_eq_true (by omega)
  · rw [decide_eq_false ha, Bool.false_or]
    have ha0 : a = 0 := by omega
    subst ha0
    rw [Nat.zero_add]

theorem sigmaNat_mul (a b : Nat) : sigmaNat (a * b) = (sigmaNat a && sigmaNat b) := by
  unfold sigmaNat
  by_cases ha : 0 < a
  · rw [decide_eq_true ha, Bool.true_and]
    by_cases hb : 0 < b
    · rw [decide_eq_true hb]
      exact decide_eq_true (Nat.mul_pos ha hb)
    · rw [decide_eq_false hb]
      have hb0 : b = 0 := by omega
      subst hb0
      rw [Nat.mul_zero]
      rfl
  · rw [decide_eq_false ha, Bool.false_and]
    have ha0 : a = 0 := by omega
    subst ha0
    rw [Nat.zero_mul]
    rfl

/-- Forgetful Boolean-shadow tree map from `CountDeriv rs` to `SupportDeriv rs`. -/
def shadowDeriv {rs : List (Report Nat)} : CountDeriv rs → SupportDeriv rs
  | .init r hmem => .init r hmem
  | .combine d₁ d₂ => .combine (shadowDeriv d₁) (shadowDeriv d₂)
  | .project d x => .project (shadowDeriv d) x

/-- Canonical shape-preserving lift from `SupportDeriv rs` into `CountDeriv rs`. -/
def supportToCountDeriv {rs : List (Report Nat)} : SupportDeriv rs → CountDeriv rs
  | .init r hmem => .init r hmem
  | .combine d₁ d₂ => .combine (supportToCountDeriv d₁) (supportToCountDeriv d₂)
  | .project d x => .project (supportToCountDeriv d) x

theorem shadow_ports {rs : List (Report Nat)} (d : CountDeriv rs) :
    (shadowDeriv d).ports = d.ports := by
  induction d with
  | init _ _ => rfl
  | combine _ _ ih₁ ih₂ => simp [shadowDeriv, SupportDeriv.ports, CountDeriv.ports, ih₁, ih₂]
  | project _ _ ih => simp [shadowDeriv, SupportDeriv.ports, CountDeriv.ports, ih]

theorem shadow_peakArity {rs : List (Report Nat)} (d : CountDeriv rs) :
    (shadowDeriv d).peakArity = d.peakArity := by
  induction d with
  | init _ _ => rfl
  | combine d₁ d₂ ih₁ ih₂ =>
    simp [shadowDeriv, SupportDeriv.peakArity, CountDeriv.peakArity,
      shadow_ports d₁, shadow_ports d₂, ih₁, ih₂]
  | project d _ ih =>
    simp [shadowDeriv, SupportDeriv.peakArity, CountDeriv.peakArity, shadow_ports d, ih]

theorem shadow_totalEntries {rs : List (Report Nat)} (d : CountDeriv rs) :
    (shadowDeriv d).totalEntries = d.totalEntries := by
  induction d with
  | init _ _ => rfl
  | combine d₁ d₂ ih₁ ih₂ =>
    simp [shadowDeriv, SupportDeriv.totalEntries, CountDeriv.totalEntries,
      shadow_ports d₁, shadow_ports d₂, ih₁, ih₂]
  | project d _ ih =>
    simp [shadowDeriv, SupportDeriv.totalEntries, CountDeriv.totalEntries, shadow_ports d, ih]

theorem shadow_supportToCountDeriv {rs : List (Report Nat)} (d : SupportDeriv rs) :
    shadowDeriv (supportToCountDeriv d) = d := by
  induction d with
  | init _ _ => rfl
  | combine _ _ ih₁ ih₂ => simp [supportToCountDeriv, shadowDeriv, ih₁, ih₂]
  | project _ _ ih => simp [supportToCountDeriv, shadowDeriv, ih]

theorem supportToCountDeriv_costs {rs : List (Report Nat)} (d : SupportDeriv rs) :
    (supportToCountDeriv d).ports = d.ports ∧
    (supportToCountDeriv d).peakArity = d.peakArity ∧
    (supportToCountDeriv d).totalEntries = d.totalEntries := by
  have h1 := shadow_ports (supportToCountDeriv d)
  have h2 := shadow_peakArity (supportToCountDeriv d)
  have h3 := shadow_totalEntries (supportToCountDeriv d)
  rw [shadow_supportToCountDeriv] at h1 h2 h3
  exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- **Boolean Shadow Theorem (`CountDeriv` → `SupportDeriv`):**
    Even when a `CountDeriv` tree reuses reports or projects variables repeatedly, the positivity
    indicator `sigmaNat (d.eval ρ) = [d.eval ρ > 0]` coincides identically with `(shadowDeriv d).eval ρ`,
    with identical `ports`, `peakArity`, and `totalEntries`. -/
theorem countDeriv_shadow_eval {rs : List (Report Nat)} (d : CountDeriv rs) (ρ : Nat → Bool) :
    (shadowDeriv d).eval ρ = sigmaNat (d.eval ρ) := by
  induction d generalizing ρ with
  | init r _ =>
    simp only [shadowDeriv, SupportDeriv.eval, CountDeriv.eval]
    cases mixedBit (ρ r.anchor) (ρ r.left) (ρ r.right) <;> rfl
  | combine d₁ d₂ ih₁ ih₂ =>
    simp only [shadowDeriv, SupportDeriv.eval, CountDeriv.eval, sigmaNat_mul, ih₁, ih₂]
  | project d x ih =>
    simp only [shadowDeriv, SupportDeriv.eval, CountDeriv.eval, sigmaNat_add, ih]

/-- **Scalar Zero-Refutation Equivalence:**
    `rs` admits a `CountDeriv` zero-refutation (`∀ ρ, d.eval ρ = 0`) of peak arity `w` and total
    entries `S` if and only if `rs` admits a `SupportDeriv` refutation (`∀ ρ, s.eval ρ = false`)
    with identical `ports`, `peakArity = w`, and `totalEntries = S`. Consequently, every
    `SupportDeriv` refutation lower bound transfers immediately to `Nat`-weighted `CountDeriv`. -/
theorem countDeriv_zero_refutation_iff_support_refutation (rs : List (Report Nat))
    (P : List Nat) (w S : Nat) :
    (∃ d : CountDeriv rs, d.ports = P ∧ d.peakArity = w ∧ d.totalEntries = S ∧
      ∀ ρ, d.eval ρ = 0) ↔
    (∃ s : SupportDeriv rs, s.ports = P ∧ s.peakArity = w ∧ s.totalEntries = S ∧
      ∀ ρ, s.eval ρ = false) := by
  constructor
  · rintro ⟨d, hp, hw, hS, hzero⟩
    refine ⟨shadowDeriv d, ?_, ?_, ?_, ?_⟩
    · rw [shadow_ports, hp]
    · rw [shadow_peakArity, hw]
    · rw [shadow_totalEntries, hS]
    · intro ρ
      rw [countDeriv_shadow_eval, hzero ρ, sigmaNat_zero]
  · rintro ⟨s, hp, hw, hS, hfalse⟩
    have hc := supportToCountDeriv_costs s
    refine ⟨supportToCountDeriv s, hc.1.trans hp, hc.2.1.trans hw, hc.2.2.trans hS, ?_⟩
    intro ρ
    have hsh := countDeriv_shadow_eval (supportToCountDeriv s) ρ
    rw [shadow_supportToCountDeriv, hfalse ρ] at hsh
    exact (sigmaNat_eq_false_iff _).mp hsh.symm

/-- **Signed Cancellation Boundary:**
    Over `Int`, non-zero indicator `sigmaInt z = decide (z ≠ 0)` does NOT commute with addition:
    `1 + (-1) = 0` sends two supported summands (`true || true = true`) to `false`. This exact
    cancellation is where `CountDeriv` (`Nat`, zero-sum-free) separates from signed/matchgate/quantum
    summation (`Int` / `ℤ[i]`). -/
theorem signed_addition_breaks_shadow :
    let sigmaInt : Int → Bool := fun z => decide (z ≠ 0)
    sigmaInt ((1 : Int) + (-1 : Int)) = false ∧
    (sigmaInt 1 || sigmaInt (-1)) = true ∧
    sigmaInt ((1 : Int) + (-1 : Int)) ≠ (sigmaInt 1 || sigmaInt (-1)) := by
  decide

end OmegaCodex.Computation.CountDerivLowerBounds

