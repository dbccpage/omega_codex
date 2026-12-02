import Computation.DifferencePatchAlgebra
import Computation.LocalReplacementObstructions

/-!
# Arbitrary-Arity Strictly Linear Parsimonious (`×1`) Witnessed-Difference Patch Algebra (Track B, Part 1)

Slice 6 of the Witnessed-Difference Erasure campaign (`OWE-51`).
Upgrades the Boolean-support classification of `Computation.DifferencePatchAlgebra` (`DER-44978`)
to **strict 3-uniform linearity** (every triple has 3 distinct ports and any two distinct triples
share at most 1 port) and **exact `×1` parsimony** (every allowed boundary assignment has a
unique interior realization; every forbidden boundary assignment has zero):

1. **Exact 27-vertex, 30–34-triple ternary census (`ternaryPatch27`):**
   Formalizes the review companion's `27`-vertex construction using three disjoint copies of
   `ag23TenPatch` (`DER-44979`), checking all `16` pole-flip-invariant ternary relations for
   strict 3-uniformity, strict linearity, size `30..34`, and unique (`×1`) interior extension.
2. **Deterministic self-dual 3-to-1 gate (`relOr3`, `detGate_iff`):**
   Three width-3 signed NAE clauses on 4 distinct variables uniquely force
   `t = relOr3 u₁ u₂ u₃` (equal to `u₁` iff `u₁ = u₂ = u₃`, and `!u₁` otherwise) across all
   `16` Boolean inputs (`0` axioms). This splits any width-`k` (`k ≥ 3`) antipodal-pair exclusion
   into `3(k - 3) + 1` distinct-variable width-3 signed NAE clauses with uniquely determined
   auxiliary variables (`splitAnti_iff`).
3. **Variable-chain linear parsimonious compiler (`compileLinear`):**
   Replaces every variable by a chain of `ag23TenPatch` equality blocks so every clause occurrence
   uses a fresh never-reused non-junction port (`port 2` for positive, `port 4` for negative).
   Proves `compileLinear_strictlyLinear` and `compileLinear_unique_lift`.
4. **Main theorem (`arbitrary_arity_linear_parsimonious`):**
   For every arity `k : Nat` and every decidable `R : (Fin k → Bool) → Bool`, `R` is realized by
   a finite strictly 3-uniform, strictly linear monotone witnessed-difference patch with exact
   `×1` unique interior extension iff `∀ b, R (fun i => !(b i)) = R b`.

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.ParsimoniousPatchAlgebra

open OmegaCodex.Computation.WitnessedDifferenceErasure
open OmegaCodex.Computation.DifferencePatchAlgebra
open OmegaCodex.Computation.LocalReplacementObstructions

/-! ## Part 1. Strict 3-uniformity and strict linearity predicates -/

def Uniform3 {α : Type} (r : Report α) : Prop :=
  r.anchor ≠ r.left ∧ r.anchor ≠ r.right ∧ r.left ≠ r.right

def reportPorts {α : Type} (r : Report α) : List α :=
  [r.anchor, r.left, r.right]

def ShareAtMostOne {α : Type} [DecidableEq α] (r₁ r₂ : Report α) : Prop :=
  ((reportPorts r₁).filter fun x => decide (x ∈ reportPorts r₂)).length ≤ 1

/-- Every report has 3 distinct ports and any two distinct reports share at most 1 port. -/
def StrictlyLinear {α : Type} [DecidableEq α] (rs : List (Report α)) : Prop :=
  (∀ r ∈ rs, Uniform3 r) ∧ ∀ r₁ ∈ rs, ∀ r₂ ∈ rs, r₁ = r₂ ∨ ShareAtMostOne r₁ r₂

/-- Exact `×1` parsimonious strictly linear realization of a `k`-ary Boolean relation `R` over an
    explicitly enumerated finite port carrier `(P, allPorts)` with boundary embedding `bd : Fin k → P`. -/
def LinearParsimoniousRealized {k : Nat} (R : (Fin k → Bool) → Prop) : Prop :=
  ∃ (P : Type) (_ : DecidableEq P) (allPorts : List P) (bd : Fin k → P) (rs : List (Report P)),
    allPorts.Nodup ∧
    (∀ p : P, p ∈ allPorts) ∧
    Function.Injective bd ∧
    StrictlyLinear rs ∧
    (∀ b : Fin k → Bool,
      (R b → ∃ r : P → Bool, ((∀ i, r (bd i) = b i) ∧ AllMixed r rs) ∧
        ∀ r' : P → Bool, (∀ i, r' (bd i) = b i) → AllMixed r' rs → r' = r) ∧
      (¬ R b → ¬ ∃ r : P → Bool, (∀ i, r (bd i) = b i) ∧ AllMixed r rs))

/-- Canonical `Fin (k + m)` normal-form presentation of `LinearParsimoniousRealized`, placing the
    `k` boundary ports at `0..k-1` and `m` interior ports at `k..k+m-1`. -/
def LinearParsimoniousFin {k : Nat} (R : (Fin k → Bool) → Prop) : Prop :=
  ∃ (m : Nat) (rs : List (Report (Fin (k + m)))),
    let bd : Fin k → Fin (k + m) := fun i => ⟨i.val, by omega⟩
    StrictlyLinear rs ∧
    (∀ b : Fin k → Bool,
      (R b → ∃ r : Fin (k + m) → Bool, ((∀ i, r (bd i) = b i) ∧ AllMixed r rs) ∧
        ∀ r' : Fin (k + m) → Bool, (∀ i, r' (bd i) = b i) → AllMixed r' rs → r' = r) ∧
      (¬ R b → ¬ ∃ r : Fin (k + m) → Bool, (∀ i, r (bd i) = b i) ∧ AllMixed r rs))

/-- Helper: if two lists of distinct ports share at most 1 element, `ShareAtMostOne` holds. -/
theorem shareAtMostOne_of_subset_singleton {α : Type} [DecidableEq α]
    {r₁ r₂ : Report α} (hu : Uniform3 r₁) (p : α)
    (hsub : ∀ x ∈ reportPorts r₁, x ∈ reportPorts r₂ → x = p) :
    ShareAtMostOne r₁ r₂ := by
  change (([r₁.anchor, r₁.left, r₁.right]).filter fun x => decide (x ∈ reportPorts r₂)).length ≤ 1
  rcases hu with ⟨h12, h13, h23⟩
  have ha : r₁.anchor ∈ reportPorts r₁ := by simp [reportPorts]
  have hl : r₁.left ∈ reportPorts r₁ := by simp [reportPorts]
  have hr : r₁.right ∈ reportPorts r₁ := by simp [reportPorts]
  by_cases hA : r₁.anchor ∈ reportPorts r₂ <;>
  by_cases hL : r₁.left ∈ reportPorts r₂ <;>
  by_cases hR : r₁.right ∈ reportPorts r₂
  · exact absurd ((hsub _ ha hA).trans (hsub _ hl hL).symm) h12
  · exact absurd ((hsub _ ha hA).trans (hsub _ hl hL).symm) h12
  · exact absurd ((hsub _ ha hA).trans (hsub _ hr hR).symm) h13
  · simp [hA, hL, hR]
  · exact absurd ((hsub _ hl hL).trans (hsub _ hr hR).symm) h23
  · simp [hA, hL, hR]
  · simp [hA, hL, hR]
  · simp [hA, hL, hR]

theorem shareAtMostOne_of_disjoint {α : Type} [DecidableEq α]
    {r₁ r₂ : Report α}
    (hdisj : ∀ x ∈ reportPorts r₁, x ∉ reportPorts r₂) :
    ShareAtMostOne r₁ r₂ := by
  change (([r₁.anchor, r₁.left, r₁.right]).filter fun x => decide (x ∈ reportPorts r₂)).length ≤ 1
  have hA : r₁.anchor ∉ reportPorts r₂ := hdisj _ (by simp [reportPorts])
  have hL : r₁.left ∉ reportPorts r₂ := hdisj _ (by simp [reportPorts])
  have hR : r₁.right ∉ reportPorts r₂ := hdisj _ (by simp [reportPorts])
  simp [hA, hL, hR]

/-- Concrete 9-port `ag23TenPatch` on `Fin 9` is strictly 3-uniform and strictly linear. -/
def ag23TenFin : List (Report (Fin 9)) :=
  ag23TenPatch (0 : Fin 9) 1 2 3 4 5 6 7 8

private def uniform3Bool {α : Type} [DecidableEq α] (r : Report α) : Bool :=
  decide (r.anchor ≠ r.left) && decide (r.anchor ≠ r.right) && decide (r.left ≠ r.right)

private def shareAtMostOneBool {α : Type} [DecidableEq α] (r₁ r₂ : Report α) : Bool :=
  decide (((reportPorts r₁).filter fun x => decide (x ∈ reportPorts r₂)).length ≤ 1)

private def strictlyLinearBool {α : Type} [DecidableEq α] (rs : List (Report α)) : Bool :=
  rs.all uniform3Bool &&
  rs.all fun r₁ => rs.all fun r₂ => decide (r₁ = r₂) || shareAtMostOneBool r₁ r₂

private theorem strictlyLinear_of_bool {α : Type} [DecidableEq α] {rs : List (Report α)}
    (h : strictlyLinearBool rs = true) : StrictlyLinear rs := by
  unfold strictlyLinearBool at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨?_, ?_⟩
  · intro r hr
    have hu := h.1 r hr
    unfold uniform3Bool at hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
    exact ⟨hu.1.1, hu.1.2, hu.2⟩
  · intro r₁ hr₁ r₂ hr₂
    have hs := h.2 r₁ hr₁
    rw [List.all_eq_true] at hs
    have h12 := hs r₂ hr₂
    rw [Bool.or_eq_true, decide_eq_true_eq] at h12
    rcases h12 with heq | hsh
    · exact Or.inl heq
    · right
      unfold ShareAtMostOne
      unfold shareAtMostOneBool at hsh
      exact of_decide_eq_true hsh

theorem ag23TenFin_strictlyLinear : StrictlyLinear ag23TenFin :=
  strictlyLinear_of_bool (by decide)

/-- Mapping `ag23TenFin` along any injective port embedding preserves strict linearity. -/
def mapReport {α β : Type} (f : α → β) (r : Report α) : Report β :=
  ⟨f r.anchor, f r.left, f r.right⟩

theorem uniform3_mapReport {α β : Type} {f : α → β} (hinj : Function.Injective f)
    {r : Report α} (hu : Uniform3 r) : Uniform3 (mapReport f r) :=
  ⟨fun h => hu.1 (hinj h), fun h => hu.2.1 (hinj h), fun h => hu.2.2 (hinj h)⟩

private theorem mem_reportPorts_map {α β : Type} {f : α → β} (hinj : Function.Injective f)
    {r : Report α} {x : α} :
    f x ∈ reportPorts (mapReport f r) ↔ x ∈ reportPorts r := by
  simp only [reportPorts, mapReport, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (hinj h)
    · exact Or.inr (Or.inl (hinj h))
    · exact Or.inr (Or.inr (hinj h))
  · rintro (rfl | rfl | rfl) <;> simp

theorem shareAtMostOne_mapReport {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hinj : Function.Injective f) {r₁ r₂ : Report α}
    (hs : ShareAtMostOne r₁ r₂) : ShareAtMostOne (mapReport f r₁) (mapReport f r₂) := by
  unfold ShareAtMostOne at hs ⊢
  have hlen : ((reportPorts (mapReport f r₁)).filter fun y =>
      decide (y ∈ reportPorts (mapReport f r₂))).length =
      ((reportPorts r₁).filter fun x => decide (x ∈ reportPorts r₂)).length := by
    have hmap : reportPorts (mapReport f r₁) = (reportPorts r₁).map f := rfl
    rw [hmap, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp only [Function.comp, decide_eq_decide]
    exact mem_reportPorts_map hinj
  rw [hlen]
  exact hs

theorem strictlyLinear_map {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hinj : Function.Injective f) {rs : List (Report α)}
    (h : StrictlyLinear rs) : StrictlyLinear (rs.map (mapReport f)) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
    exact uniform3_mapReport hinj (h.1 r₀ hr₀)
  · intro r₁ hr₁ r₂ hr₂
    rcases List.mem_map.mp hr₁ with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hr₂ with ⟨b, hb, rfl⟩
    rcases h.2 a ha b hb with rfl | hsh
    · exact Or.inl rfl
    · exact Or.inr (shareAtMostOne_mapReport hinj hsh)

/-- Value of each port `0..8` of `ag23TenPatch` as a deterministic function of boundary pole `a`. -/
def tenPortVal (a : Bool) : Fin 9 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => a
  | ⟨3, _⟩ => a
  | ⟨4, _⟩ => !a
  | ⟨5, _⟩ => !a
  | ⟨6, _⟩ => a
  | ⟨7, _⟩ => !a
  | ⟨8, _⟩ => !a

theorem ag23TenFin_allMixed_iff (r : Fin 9 → Bool) :
    AllMixed r ag23TenFin ↔ ∀ j : Fin 9, r j = tenPortVal (r 0) j := by
  have hiff : AllMixed r ag23TenFin ↔
      ten (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) = true := by
    have hmb : ∀ a b c : Bool, (a ≠ b ∨ a ≠ c) ↔ mixedBit a b c = true := by
      intro a b c; cases a <;> cases b <;> cases c <;> decide
    unfold ag23TenFin ag23TenPatch ten AllMixed Mixed
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Bool.and_eq_true, hmb]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  rw [hiff]
  constructor
  · intro hten j
    rcases ten_interior_unique _ _ _ _ _ _ _ _ _ hten with ⟨h01, h12, h3, h4, h5, h6, h7, h8⟩
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact h01.symm
    | ⟨2, _⟩ => exact h12.symm.trans h01.symm
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact h4
    | ⟨5, _⟩ => exact h5
    | ⟨6, _⟩ => exact h6
    | ⟨7, _⟩ => exact h7
    | ⟨8, _⟩ => exact h8
  · intro hall
    rw [hall 1, hall 2, hall 3, hall 4, hall 5, hall 6, hall 7, hall 8]
    exact ten_realizes_agreement (r 0)

/-! ## Part 2. Exact 27-vertex, 30–34-triple strictly linear `×1` ternary census (all 16 masks) -/

private def samePortIdx : Fin 4 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 6

private def oppPortIdx : Fin 4 → Nat
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 7
  | ⟨3, _⟩ => 8

private def repTriple : Fin 4 → Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false)
  | ⟨1, _⟩ => (false, false, true)
  | ⟨2, _⟩ => (false, true, false)
  | ⟨3, _⟩ => (false, true, true)

def maskForbids (mask : Fin 16) (i : Fin 4) : Bool :=
  mask.val.testBit i.val

def ternaryExtraRow (i : Fin 4) : Report Nat :=
  let (s0, s1, s2) := repTriple i
  let p0 := if s0 then oppPortIdx i else samePortIdx i
  let p1 := 9 + if s1 then oppPortIdx i else samePortIdx i
  let p2 := 18 + if s2 then oppPortIdx i else samePortIdx i
  Report.mk p0 p1 p2

def ternaryPatch27 (mask : Fin 16) : List (Report Nat) :=
  ag23TenPatch 0 1 2 3 4 5 6 7 8 ++
  ag23TenPatch 9 10 11 12 13 14 15 16 17 ++
  ag23TenPatch 18 19 20 21 22 23 24 25 26 ++
  (([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] : List (Fin 4)).filter
    (maskForbids mask)).map ternaryExtraRow

def ternaryRelOfMask (mask : Fin 16) (a b c : Bool) : Bool :=
  let key : Fin 4 :=
    match a, b, c with
    | false, false, false | true, true, true => ⟨0, by decide⟩
    | false, false, true | true, true, false => ⟨1, by decide⟩
    | false, true, false | true, false, true => ⟨2, by decide⟩
    | false, true, true | true, false, false => ⟨3, by decide⟩
  !(maskForbids mask key)

/-- All 16 pole-flip-invariant ternary relations have strictly 3-uniform linear patches on
    27 vertices with 30–34 triples (`check_526.py` mechanized in core Lean). -/
theorem ternaryPatch27_strictlyLinear_all16 :
    ∀ mask : Fin 16,
      StrictlyLinear (ternaryPatch27 mask) ∧
      30 ≤ (ternaryPatch27 mask).length ∧ (ternaryPatch27 mask).length ≤ 34 := by
  intro mask
  have hok : ∀ m : Fin 16,
      strictlyLinearBool (ternaryPatch27 m) = true ∧
      30 ≤ (ternaryPatch27 m).length ∧ (ternaryPatch27 m).length ≤ 34 := by decide +kernel
  have hm := hok mask
  exact ⟨strictlyLinear_of_bool hm.1, hm.2.1, hm.2.2⟩

private def blockVal27 (a b c : Bool) (p : Nat) : Bool :=
  if h0 : p < 9 then tenPortVal a ⟨p, h0⟩
  else if h1 : p < 18 then tenPortVal b ⟨p - 9, by omega⟩
  else if h2 : p < 27 then tenPortVal c ⟨p - 18, by omega⟩
  else false

private def extraRowCheck (a b c : Bool) (i : Fin 4) : Bool :=
  let row := ternaryExtraRow i
  mixedBit (blockVal27 a b c row.anchor) (blockVal27 a b c row.left) (blockVal27 a b c row.right)

private theorem extraRowCheck_iff (mask : Fin 16) (a b c : Bool) :
    ((([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] : List (Fin 4)).filter
      (maskForbids mask)).all (extraRowCheck a b c)) = ternaryRelOfMask mask a b c := by
  revert mask a b c
  decide +kernel

/-- Exact `×1` unique interior extension for all 16 masks on the 27-vertex ternary patch. -/
theorem ternaryPatch27_exact_one (mask : Fin 16) (a b c : Bool) :
    (∀ r : Nat → Bool, r 0 = a → r 9 = b → r 18 = c →
      AllMixed r (ternaryPatch27 mask) →
        ternaryRelOfMask mask a b c = true ∧ ∀ p < 27, r p = blockVal27 a b c p) ∧
    (ternaryRelOfMask mask a b c = true → AllMixed (blockVal27 a b c) (ternaryPatch27 mask)) := by
  have hpatch_map : ∀ base : Nat,
      ag23TenPatch base (base + 1) (base + 2) (base + 3) (base + 4)
        (base + 5) (base + 6) (base + 7) (base + 8) =
      ag23TenFin.map (mapReport (fun k : Fin 9 => base + k.val)) := by
    intro base
    unfold ag23TenFin ag23TenPatch mapReport
    simp only [List.map_cons, List.map_nil]
    rfl
  have hblock : ∀ (base : Nat) (pole : Bool) (r : Nat → Bool),
      r base = pole →
      AllMixed r (ag23TenPatch base (base + 1) (base + 2) (base + 3) (base + 4)
        (base + 5) (base + 6) (base + 7) (base + 8)) →
      ∀ j : Fin 9, r (base + j.val) = tenPortVal pole j := by
    intro base pole r hr0 hall j
    rw [hpatch_map base] at hall
    let r' : Fin 9 → Bool := fun k => r (base + k.val)
    have hfin : AllMixed r' ag23TenFin := fun row hrow =>
      hall (mapReport (fun k : Fin 9 => base + k.val) row) (List.mem_map.mpr ⟨row, hrow, rfl⟩)
    have heq := (ag23TenFin_allMixed_iff r').mp hfin j
    have hr'0 : r' 0 = pole := by simpa [r'] using hr0
    rw [hr'0] at heq
    exact heq
  have hblock_sat : ∀ (base : Nat) (pole : Bool) (r : Nat → Bool),
      (∀ j : Fin 9, r (base + j.val) = tenPortVal pole j) →
      AllMixed r (ag23TenPatch base (base + 1) (base + 2) (base + 3) (base + 4)
        (base + 5) (base + 6) (base + 7) (base + 8)) := by
    intro base pole r hvals
    rw [hpatch_map base]
    let r' : Fin 9 → Bool := fun k => r (base + k.val)
    have hfin : AllMixed r' ag23TenFin := by
      rw [ag23TenFin_allMixed_iff]
      intro j
      have hr'0 : r' 0 = pole := by simpa [r', tenPortVal] using hvals 0
      rw [hr'0]; exact hvals j
    intro row hrow
    rcases List.mem_map.mp hrow with ⟨r₀, hr₀, rfl⟩
    exact hfin r₀ hr₀
  constructor
  · intro r hr0 hr9 hr18 hall
    have hall1 : AllMixed r (ag23TenPatch 0 1 2 3 4 5 6 7 8) := fun row hrow =>
      hall row (by unfold ternaryPatch27; simp [hrow])
    have hall2 : AllMixed r (ag23TenPatch 9 10 11 12 13 14 15 16 17) := fun row hrow =>
      hall row (by unfold ternaryPatch27; simp [hrow])
    have hall3 : AllMixed r (ag23TenPatch 18 19 20 21 22 23 24 25 26) := fun row hrow =>
      hall row (by unfold ternaryPatch27; simp [hrow])
    have hv1 := hblock 0 a r hr0 hall1
    have hv2 := hblock 9 b r hr9 hall2
    have hv3 := hblock 18 c r hr18 hall3
    have huniq : ∀ p < 27, r p = blockVal27 a b c p := by
      intro p hp
      unfold blockVal27
      by_cases h0 : p < 9
      · rw [dif_pos h0]; simpa using hv1 ⟨p, h0⟩
      · rw [dif_neg h0]
        by_cases h1 : p < 18
        · rw [dif_pos h1]
          have hsub : 9 + (p - 9) = p := by omega
          simpa [hsub] using hv2 ⟨p - 9, by omega⟩
        · rw [dif_neg h1, dif_pos hp]
          have hsub : 18 + (p - 18) = p := by omega
          simpa [hsub] using hv3 ⟨p - 18, by omega⟩
    refine ⟨?_, huniq⟩
    rw [← extraRowCheck_iff mask a b c, List.all_eq_true]
    intro i hi
    have hmem : ternaryExtraRow i ∈ ternaryPatch27 mask := by
      unfold ternaryPatch27
      simp only [List.mem_append, List.mem_map]
      exact Or.inr ⟨i, hi, rfl⟩
    have hm := (mixedBit_iff r (ternaryExtraRow i)).mpr (hall _ hmem)
    have hltAll : ∀ j : Fin 4, (ternaryExtraRow j).anchor < 27 ∧ (ternaryExtraRow j).left < 27 ∧
        (ternaryExtraRow j).right < 27 := by decide
    have hlt := hltAll i
    unfold extraRowCheck
    dsimp only
    rw [← huniq _ hlt.1, ← huniq _ hlt.2.1, ← huniq _ hlt.2.2]
    exact hm
  · intro hok row hrow
    unfold ternaryPatch27 at hrow
    simp only [List.mem_append, List.mem_map] at hrow
    rcases hrow with (((h1 | h2) | h3) | ⟨i, hi, rfl⟩)
    · exact hblock_sat 0 a (blockVal27 a b c) (fun j => by
        unfold blockVal27; simp only [Nat.zero_add]; rw [dif_pos j.isLt]) row h1
    · exact hblock_sat 9 b (blockVal27 a b c) (fun j => by
        unfold blockVal27
        have h1' : ¬ (9 + j.val < 9) := by omega
        have h2' : 9 + j.val < 18 := by omega
        rw [dif_neg h1', dif_pos h2']
        have hsub : 9 + j.val - 9 = j.val := by omega
        simp [hsub]) row h2
    · exact hblock_sat 18 c (blockVal27 a b c) (fun j => by
        unfold blockVal27
        have h1' : ¬ (18 + j.val < 9) := by omega
        have h2' : ¬ (18 + j.val < 18) := by omega
        have h3' : 18 + j.val < 27 := by omega
        rw [dif_neg h1', dif_neg h2', dif_pos h3']
        have hsub : 18 + j.val - 18 = j.val := by omega
        simp [hsub]) row h3
    · rw [← extraRowCheck_iff mask a b c, List.all_eq_true] at hok
      exact (mixedBit_iff (blockVal27 a b c) (ternaryExtraRow i)).mp (hok i hi)

/-! ## Part 3. Deterministic self-dual 3-to-1 gate and parsimonious width-`k` clause splitting -/

/-- Self-dual 3-to-1 gate relative to anchor pole `u₁`: equals `u₁` iff `u₁ = u₂ = u₃`,
    and `!u₁` otherwise. -/
def relOr3 (u₁ u₂ u₃ : Bool) : Bool :=
  if (u₂ == u₁) && (u₃ == u₁) then u₁ else !u₁

theorem relOr3_flip (u₁ u₂ u₃ : Bool) :
    relOr3 (!u₁) (!u₂) (!u₃) = !(relOr3 u₁ u₂ u₃) := by
  cases u₁ <;> cases u₂ <;> cases u₃ <;> decide

theorem relOr3_eq_anchor_iff (u₁ u₂ u₃ : Bool) :
    relOr3 u₁ u₂ u₃ = u₁ ↔ (u₂ = u₁ ∧ u₃ = u₁) := by
  cases u₁ <;> cases u₂ <;> cases u₃ <;> decide

/-- Three width-3 signed NAE clauses on 4 distinct variables uniquely determine `t = relOr3 u₁ u₂ u₃`
    across all 16 Boolean inputs (0 axioms). -/
theorem detGate_iff (u₁ u₂ u₃ t : Bool) :
    (mixedBit u₂ u₃ (!t) = true ∧ mixedBit u₁ (!u₂) t = true ∧ mixedBit u₁ (!u₃) t = true) ↔
      t = relOr3 u₁ u₂ u₃ := by
  cases u₁ <;> cases u₂ <;> cases u₃ <;> cases t <;> decide

/-- A signed 3-literal NAE clause whose three variable indices are carried alongside polarities
    (`true` = positive, `false` = negated). -/
structure SignedReport (V : Type) where
  v₁ : V
  s₁ : Bool
  v₂ : V
  s₂ : Bool
  v₃ : V
  s₃ : Bool
  deriving DecidableEq

def SignedReport.distinctVars {V : Type} (c : SignedReport V) : Prop :=
  c.v₁ ≠ c.v₂ ∧ c.v₁ ≠ c.v₃ ∧ c.v₂ ≠ c.v₃

def evalSignedLit {V : Type} (b : V → Bool) (v : V) (s : Bool) : Bool :=
  if s then b v else !(b v)

def SignedReport.holds {V : Type} (b : V → Bool) (c : SignedReport V) : Prop :=
  mixedBit (evalSignedLit b c.v₁ c.s₁) (evalSignedLit b c.v₂ c.s₂) (evalSignedLit b c.v₃ c.s₃) = true

/-! ## Part 4. Strictly linear `×1` compiler from distinct-variable signed NAE-3 to monotone `AllMixed` -/

/-- Port carrier for compiling a list of `L` distinct-variable signed NAE-3 clauses over variable
    type `V` into a strictly 3-uniform, strictly linear, exact `×1` parsimonious monotone patch. -/
inductive ChainPort (V : Type) (L : Nat) where
  | root (v : V)
  | link (v : V) (i : Fin L) (slot : Fin 8)
  deriving DecidableEq

/-- Entry port (port `0`) of link `i` on variable `v`'s `ag23TenPatch` chain. -/
def chainEntry {V : Type} {L : Nat} (v : V) (i : Fin L) : ChainPort V L :=
  if h : i.val = 0 then .root v
  else .link v ⟨i.val - 1, by omega⟩ ⟨0, by decide⟩

/-- The 9 ports of link `i` on variable `v`'s chain: port `0` is `chainEntry v i`,
    ports `1..8` are `.link v i 0 .. .link v i 7`. -/
def chainPortMap {V : Type} {L : Nat} (v : V) (i : Fin L) : Fin 9 → ChainPort V L
  | ⟨0, _⟩ => chainEntry v i
  | ⟨k + 1, hk⟩ => .link v i ⟨k, by omega⟩

theorem chainPortMap_injective {V : Type} {L : Nat} (v : V) (i : Fin L) :
    Function.Injective (chainPortMap v i) := by
  intro a b hab
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨k + 1, hk⟩ =>
    unfold chainPortMap chainEntry at hab
    by_cases h0 : i.val = 0
    · rw [dif_pos h0] at hab; exact nomatch hab
    · rw [dif_neg h0] at hab
      injection hab with _ hi _
      have hval : i.val - 1 = i.val := congrArg Fin.val hi
      omega
  | ⟨k + 1, hk⟩, ⟨0, _⟩ =>
    unfold chainPortMap chainEntry at hab
    by_cases h0 : i.val = 0
    · rw [dif_pos h0] at hab; exact nomatch hab
    · rw [dif_neg h0] at hab
      injection hab with _ hi _
      have hval : i.val = i.val - 1 := congrArg Fin.val hi
      omega
  | ⟨a + 1, ha⟩, ⟨b + 1, hb⟩ =>
    unfold chainPortMap at hab
    injection hab with _ _ hs
    have hval : a = b := congrArg Fin.val hs
    exact Fin.ext (by dsimp only; omega)

def chainBlockReports {V : Type} {L : Nat} (v : V) (i : Fin L) : List (Report (ChainPort V L)) :=
  ag23TenFin.map (mapReport (chainPortMap v i))

/-- Non-junction fresh signed port on link `i` of variable `v`:
    `slot 1` (port `2` of `ag23TenPatch`) carries `v`; `slot 3` (port `4`) carries `!v`. -/
def clauseLitPort {V : Type} {L : Nat} (v : V) (s : Bool) (i : Fin L) : ChainPort V L :=
  if s then .link v i ⟨1, by decide⟩ else .link v i ⟨3, by decide⟩

def clauseMonoReport {V : Type} {L : Nat} (c : SignedReport V) (i : Fin L) : Report (ChainPort V L) :=
  Report.mk (clauseLitPort c.v₁ c.s₁ i) (clauseLitPort c.v₂ c.s₂ i) (clauseLitPort c.v₃ c.s₃ i)

def allLinksOfVar {V : Type} (L : Nat) (v : V) : List (Report (ChainPort V L)) :=
  (List.finRange L).flatMap (chainBlockReports v)

def compileBlocks {V : Type} (vars : List V) (L : Nat) : List (Report (ChainPort V L)) :=
  vars.flatMap (allLinksOfVar L)

def compileClauses {V : Type} (cs : List (SignedReport V)) : List (Report (ChainPort V cs.length)) :=
  (List.finRange cs.length).map fun i => clauseMonoReport (cs.get i) i

def compileLinear {V : Type} (vars : List V) (cs : List (SignedReport V)) :
    List (Report (ChainPort V cs.length)) :=
  compileBlocks vars cs.length ++ compileClauses cs

/-- Canonical deterministic lift of a variable assignment `b : V → Bool` to every `ChainPort V L`. -/
def liftChainVal {V : Type} {L : Nat} (b : V → Bool) : ChainPort V L → Bool
  | .root v => b v
  | .link v _ s => tenPortVal (b v) ⟨s.val + 1, by omega⟩

private theorem liftChainVal_chainPortMap {V : Type} {L : Nat} (b : V → Bool)
    (v : V) (i : Fin L) (j : Fin 9) :
    liftChainVal b (chainPortMap v i j) = tenPortVal (b v) j := by
  match j with
  | ⟨0, _⟩ =>
    unfold chainPortMap chainEntry
    by_cases h0 : i.val = 0
    · rw [dif_pos h0]; rfl
    · rw [dif_neg h0]; rfl
  | ⟨k + 1, hk⟩ => rfl

private theorem liftChainVal_clauseLitPort {V : Type} {L : Nat} (b : V → Bool)
    (v : V) (s : Bool) (i : Fin L) :
    liftChainVal b (clauseLitPort v s i) = evalSignedLit b v s := by
  cases s <;> rfl

/-- Which variable owns a `ChainPort`. -/
def portVar {V : Type} {L : Nat} : ChainPort V L → V
  | .root v => v
  | .link v _ _ => v

private theorem mem_chainBlockReports_portVar {V : Type} {L : Nat} {v : V} {i : Fin L}
    {r : Report (ChainPort V L)} (hr : r ∈ chainBlockReports v i)
    {x : ChainPort V L} (hx : x ∈ reportPorts r) :
    portVar x = v ∧ (x = chainEntry v i ∨ ∃ s : Fin 8, x = .link v i s) := by
  rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
  simp only [reportPorts, mapReport, List.mem_cons, List.not_mem_nil, or_false] at hx
  have hcase : ∀ j : Fin 9, portVar (chainPortMap v i j) = v ∧
      (chainPortMap v i j = chainEntry v i ∨ ∃ s : Fin 8, chainPortMap v i j = .link v i s) := by
    intro j
    match j with
    | ⟨0, _⟩ =>
      refine ⟨?_, Or.inl rfl⟩
      unfold chainPortMap chainEntry
      by_cases h0 : i.val = 0
      · rw [dif_pos h0]; rfl
      · rw [dif_neg h0]; rfl
    | ⟨k + 1, hk⟩ =>
      exact ⟨rfl, Or.inr ⟨⟨k, by omega⟩, rfl⟩⟩
  rcases hx with rfl | rfl | rfl
  · exact hcase r₀.anchor
  · exact hcase r₀.left
  · exact hcase r₀.right

/-- Any compiled system from distinct-variable signed NAE-3 clauses is strictly 3-uniform and
    strictly linear (every triple has 3 distinct ports; any two distinct triples share ≤ 1 port). -/
theorem compileLinear_strictlyLinear {V : Type} [DecidableEq V]
    (vars : List V) (cs : List (SignedReport V))
    (hdist : ∀ i : Fin cs.length, (cs.get i).distinctVars) :
    StrictlyLinear (compileLinear vars cs) := by
  have hmem_compile : ∀ r, r ∈ compileLinear vars cs ↔
      (∃ v ∈ vars, ∃ i : Fin cs.length, r ∈ chainBlockReports v i) ∨
      (∃ i : Fin cs.length, r = clauseMonoReport (cs.get i) i) := by
    intro r
    unfold compileLinear compileBlocks allLinksOfVar compileClauses
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro (⟨v, hv, i, hr⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨v, hv, i, hr⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨v, hv, i, hr⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨v, hv, i, hr⟩
      · exact Or.inr ⟨i, rfl⟩
  have hclause_unif : ∀ i : Fin cs.length, Uniform3 (clauseMonoReport (cs.get i) i) := by
    intro i
    rcases hdist i with ⟨h12, h13, h23⟩
    have hpvLit : ∀ (v : V) (s : Bool), portVar (clauseLitPort (L := cs.length) v s i) = v := fun v s => by
      cases s <;> rfl
    refine ⟨fun h => h12 ?_, fun h => h13 ?_, fun h => h23 ?_⟩
    · unfold clauseMonoReport at h; have := congrArg portVar h; rwa [hpvLit, hpvLit] at this
    · unfold clauseMonoReport at h; have := congrArg portVar h; rwa [hpvLit, hpvLit] at this
    · unfold clauseMonoReport at h; have := congrArg portVar h; rwa [hpvLit, hpvLit] at this
  have hblock_unif : ∀ (v : V) (i : Fin cs.length), ∀ r ∈ chainBlockReports v i, Uniform3 r := by
    intro v i r hr
    exact (strictlyLinear_map (chainPortMap_injective v i) ag23TenFin_strictlyLinear).1 r hr
  have hclause_ports : ∀ (i : Fin cs.length) (x : ChainPort V cs.length),
      x ∈ reportPorts (clauseMonoReport (cs.get i) i) →
      ∃ v s, x = clauseLitPort v s i := by
    intro i x hx
    simp only [reportPorts, clauseMonoReport, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  have hclause_var_unique : ∀ (i : Fin cs.length) (x y : ChainPort V cs.length),
      x ∈ reportPorts (clauseMonoReport (cs.get i) i) →
      y ∈ reportPorts (clauseMonoReport (cs.get i) i) →
      portVar x = portVar y → x = y := by
    intro i x y hx hy hpv
    rcases hdist i with ⟨h12, h13, h23⟩
    have hpvLit : ∀ (v : V) (s : Bool), portVar (clauseLitPort (L := cs.length) v s i) = v := by
      intro v s; cases s <;> rfl
    simp only [reportPorts, clauseMonoReport, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · rfl
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv h12
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv h13
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv.symm h12
    · rfl
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv h23
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv.symm h13
    · rw [hpvLit, hpvLit] at hpv; exact absurd hpv.symm h23
    · rfl
  have hclause_hit : ∀ (i : Fin cs.length) (v : V),
      (∃ p ∈ reportPorts (clauseMonoReport (cs.get i) i), portVar p = v) ∨
      (∀ p ∈ reportPorts (clauseMonoReport (cs.get i) i), portVar p ≠ v) := by
    intro i v
    have hpv : ∀ (w : V) (s : Bool), portVar (clauseLitPort (L := cs.length) w s i) = w :=
      fun w s => by cases s <;> rfl
    by_cases h1 : (cs.get i).v₁ = v
    · exact Or.inl ⟨clauseLitPort (cs.get i).v₁ (cs.get i).s₁ i,
        by simp [reportPorts, clauseMonoReport], by rw [hpv, h1]⟩
    · by_cases h2 : (cs.get i).v₂ = v
      · exact Or.inl ⟨clauseLitPort (cs.get i).v₂ (cs.get i).s₂ i,
          by simp [reportPorts, clauseMonoReport], by rw [hpv, h2]⟩
      · by_cases h3 : (cs.get i).v₃ = v
        · exact Or.inl ⟨clauseLitPort (cs.get i).v₃ (cs.get i).s₃ i,
            by simp [reportPorts, clauseMonoReport], by rw [hpv, h3]⟩
        · refine Or.inr fun p hp => ?_
          simp only [reportPorts, clauseMonoReport, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> rw [hpv]
          · exact h1
          · exact h2
          · exact h3
  refine ⟨?_, ?_⟩
  · intro r hr
    rcases (hmem_compile r).mp hr with ⟨v, _, i, hrb⟩ | ⟨i, rfl⟩
    · exact hblock_unif v i r hrb
    · exact hclause_unif i
  · intro r₁ hr₁ r₂ hr₂
    rcases (hmem_compile r₁).mp hr₁ with ⟨v₁, _, i₁, hrb₁⟩ | ⟨i₁, rfl⟩
    · rcases (hmem_compile r₂).mp hr₂ with ⟨v₂, _, i₂, hrb₂⟩ | ⟨i₂, rfl⟩
      · -- Block vs Block
        by_cases hv : v₁ = v₂
        · subst hv
          by_cases hi : i₁ = i₂
          · subst hi
            exact (strictlyLinear_map (chainPortMap_injective v₁ i₁) ag23TenFin_strictlyLinear).2
              r₁ hrb₁ r₂ hrb₂
          · right
            by_cases hadj1 : i₂.val = i₁.val + 1
            · apply shareAtMostOne_of_subset_singleton (hblock_unif v₁ i₁ r₁ hrb₁)
                (.link v₁ i₁ ⟨0, by decide⟩)
              intro x hx1 hx2
              obtain ⟨_, h1⟩ := mem_chainBlockReports_portVar hrb₁ hx1
              obtain ⟨_, h2⟩ := mem_chainBlockReports_portVar hrb₂ hx2
              have hce2 : chainEntry v₁ i₂ = .link v₁ i₁ ⟨0, by decide⟩ := by
                unfold chainEntry
                have hne : i₂.val ≠ 0 := by omega
                rw [dif_neg hne]
                congr 1; exact Fin.ext (by dsimp only; omega)
              rcases h2 with h2e | ⟨s₂, rfl⟩
              · rw [hce2] at h2e; exact h2e
              · rcases h1 with h1e | ⟨s₁, h1s⟩
                · unfold chainEntry at h1e
                  by_cases h0 : i₁.val = 0
                  · rw [dif_pos h0] at h1e; exact nomatch h1e
                  · rw [dif_neg h0] at h1e
                    injection h1e with _ hidx _
                    have hval : i₂.val = i₁.val - 1 := congrArg Fin.val hidx
                    omega
                · injection h1s with _ hidx _
                  exact absurd hidx (Ne.symm hi)
            · by_cases hadj2 : i₁.val = i₂.val + 1
              · apply shareAtMostOne_of_subset_singleton (hblock_unif v₁ i₁ r₁ hrb₁)
                  (.link v₁ i₂ ⟨0, by decide⟩)
                intro x hx1 hx2
                obtain ⟨_, h1⟩ := mem_chainBlockReports_portVar hrb₁ hx1
                obtain ⟨_, h2⟩ := mem_chainBlockReports_portVar hrb₂ hx2
                have hce1 : chainEntry v₁ i₁ = .link v₁ i₂ ⟨0, by decide⟩ := by
                  unfold chainEntry
                  have hne : i₁.val ≠ 0 := by omega
                  rw [dif_neg hne]
                  congr 1; exact Fin.ext (by dsimp only; omega)
                rcases h1 with h1e | ⟨s₁, rfl⟩
                · rw [hce1] at h1e; exact h1e
                · rcases h2 with h2e | ⟨s₂, h2s⟩
                  · unfold chainEntry at h2e
                    by_cases h0 : i₂.val = 0
                    · rw [dif_pos h0] at h2e; exact nomatch h2e
                    · rw [dif_neg h0] at h2e
                      injection h2e with _ hidx _
                      have hval : i₁.val = i₂.val - 1 := congrArg Fin.val hidx
                      omega
                  · injection h2s with _ hidx _
                    exact absurd hidx hi
              · apply shareAtMostOne_of_disjoint
                intro x hx1 hx2
                obtain ⟨_, h1⟩ := mem_chainBlockReports_portVar hrb₁ hx1
                obtain ⟨_, h2⟩ := mem_chainBlockReports_portVar hrb₂ hx2
                rcases h1 with rfl | ⟨s₁, rfl⟩ <;> rcases h2 with h2e | ⟨s₂, h2s⟩
                · unfold chainEntry at h2e
                  by_cases h01 : i₁.val = 0 <;> by_cases h02 : i₂.val = 0
                  · exact hi (Fin.ext (by omega))
                  · rw [dif_pos h01, dif_neg h02] at h2e; exact nomatch h2e
                  · rw [dif_neg h01, dif_pos h02] at h2e; exact nomatch h2e
                  · rw [dif_neg h01, dif_neg h02] at h2e
                    injection h2e with _ hidx _
                    have hval : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val hidx
                    exact hi (Fin.ext (by omega))
                · unfold chainEntry at h2s
                  by_cases h01 : i₁.val = 0
                  · rw [dif_pos h01] at h2s; exact nomatch h2s
                  · rw [dif_neg h01] at h2s
                    injection h2s with _ hidx _
                    have hval : i₁.val - 1 = i₂.val := congrArg Fin.val hidx
                    exact hadj2 (by omega)
                · unfold chainEntry at h2e
                  by_cases h02 : i₂.val = 0
                  · rw [dif_pos h02] at h2e; exact nomatch h2e
                  · rw [dif_neg h02] at h2e
                    injection h2e with _ hidx _
                    have hval : i₁.val = i₂.val - 1 := congrArg Fin.val hidx
                    exact hadj1 (by omega)
                · injection h2s with _ hidx _
                  exact hi hidx
        · right
          apply shareAtMostOne_of_disjoint
          intro x hx1 hx2
          exact hv ((mem_chainBlockReports_portVar hrb₁ hx1).1.symm.trans
            (mem_chainBlockReports_portVar hrb₂ hx2).1)
      · -- Block vs Clause: clause `i₂` hits variable `v₁` at most once
        right
        rcases hclause_hit i₂ v₁ with ⟨p, hp, hpv⟩ | hno
        · apply shareAtMostOne_of_subset_singleton (hblock_unif v₁ i₁ r₁ hrb₁) p
          intro x hx1 hx2
          have hxv := (mem_chainBlockReports_portVar hrb₁ hx1).1
          exact hclause_var_unique i₂ x p hx2 hp (hxv.trans hpv.symm)
        · apply shareAtMostOne_of_disjoint
          intro x hx1 hx2
          exact hno x hx2 (mem_chainBlockReports_portVar hrb₁ hx1).1
    · rcases (hmem_compile r₂).mp hr₂ with ⟨v₂, _, i₂, hrb₂⟩ | ⟨i₂, rfl⟩
      · -- Clause vs Block: clause `i₁` hits variable `v₂` at most once
        right
        rcases hclause_hit i₁ v₂ with ⟨p, hp, hpv⟩ | hno
        · apply shareAtMostOne_of_subset_singleton (hclause_unif i₁) p
          intro x hx1 hx2
          have hxv := (mem_chainBlockReports_portVar hrb₂ hx2).1
          exact hclause_var_unique i₁ x p hx1 hp (hxv.trans hpv.symm)
        · apply shareAtMostOne_of_disjoint
          intro x hx1 hx2
          exact hno x hx1 (mem_chainBlockReports_portVar hrb₂ hx2).1
      · -- Clause vs Clause
        by_cases hi : i₁ = i₂
        · subst hi; exact Or.inl rfl
        · right
          apply shareAtMostOne_of_disjoint
          intro x hx1 hx2
          obtain ⟨v₁, s₁, rfl⟩ := hclause_ports i₁ x hx1
          obtain ⟨v₂, s₂, heq⟩ := hclause_ports i₂ _ hx2
          cases s₁ <;> cases s₂ <;> simp only [clauseLitPort] at heq <;>
            injection heq with _ hidx _ <;> exact hi hidx

/-- Exact `×1` unique-lift theorem for `compileLinear`: an assignment `r` satisfies all compiled
    reports iff `r` equals `liftChainVal (fun v => r (.root v))` and its root values satisfy every
    signed NAE-3 clause. -/
theorem compileLinear_allMixed_iff {V : Type} [DecidableEq V]
    (vars : List V) (hvars : ∀ v : V, v ∈ vars) (cs : List (SignedReport V))
    (r : ChainPort V cs.length → Bool) :
    AllMixed r (compileLinear vars cs) ↔
      (r = liftChainVal (fun v => r (.root v))) ∧
      (∀ c ∈ cs, c.holds (fun v => r (.root v))) := by
  have hmem_compile : ∀ row, row ∈ compileLinear vars cs ↔
      (∃ v ∈ vars, ∃ i : Fin cs.length, row ∈ chainBlockReports v i) ∨
      (∃ i : Fin cs.length, row = clauseMonoReport (cs.get i) i) := by
    intro row
    unfold compileLinear compileBlocks allLinksOfVar compileClauses
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro (⟨v, hv, i, hr⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨v, hv, i, hr⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨v, hv, i, hr⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨v, hv, i, hr⟩
      · exact Or.inr ⟨i, rfl⟩
  constructor
  · intro hall
    have hlink_step : ∀ (v : V) (n : Nat) (hn : n < cs.length),
        ∀ s : Fin 8, r (.link v ⟨n, hn⟩ s) = tenPortVal (r (.root v)) ⟨s.val + 1, by omega⟩ := by
      intro v n
      induction n with
      | zero =>
        intro hn s
        let i : Fin cs.length := ⟨0, hn⟩
        have hfin : AllMixed (fun j => r (chainPortMap v i j)) ag23TenFin := by
          intro row hrow
          exact hall (mapReport (chainPortMap v i) row)
            ((hmem_compile _).mpr (Or.inl ⟨v, hvars v, i, List.mem_map.mpr ⟨row, hrow, rfl⟩⟩))
        have heq := (ag23TenFin_allMixed_iff _).mp hfin ⟨s.val + 1, by omega⟩
        simpa [chainPortMap, chainEntry, i] using heq
      | succ m ih =>
        intro hn s
        let i : Fin cs.length := ⟨m + 1, hn⟩
        have hfin : AllMixed (fun j => r (chainPortMap v i j)) ag23TenFin := by
          intro row hrow
          exact hall (mapReport (chainPortMap v i) row)
            ((hmem_compile _).mpr (Or.inl ⟨v, hvars v, i, List.mem_map.mpr ⟨row, hrow, rfl⟩⟩))
        have heq := (ag23TenFin_allMixed_iff _).mp hfin ⟨s.val + 1, by omega⟩
        have hentry : r (chainPortMap v i 0) = r (.root v) := by
          have hprev := ih (by omega) ⟨0, by decide⟩
          simpa [chainPortMap, chainEntry, i, tenPortVal] using hprev
        rw [hentry] at heq
        simpa [chainPortMap, i] using heq
    have hreq : r = liftChainVal (fun v => r (.root v)) := by
      funext p
      cases p with
      | root v => rfl
      | link v i s => exact hlink_step v i.val i.isLt s
    refine ⟨hreq, ?_⟩
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    have hcl := hall (clauseMonoReport (cs.get i) i) ((hmem_compile _).mpr (Or.inr ⟨i, rfl⟩))
    have hmb := (mixedBit_iff r (clauseMonoReport (cs.get i) i)).mpr hcl
    rw [hreq] at hmb
    unfold SignedReport.holds
    unfold clauseMonoReport at hmb
    simpa only [liftChainVal_clauseLitPort] using hmb
  · rintro ⟨hreq, hcl⟩ row hrow
    rcases (hmem_compile row).mp hrow with ⟨v, _, i, hrb⟩ | ⟨i, rfl⟩
    · rcases List.mem_map.mp hrb with ⟨r₀, hr₀, rfl⟩
      have hfin : AllMixed (fun j => r (chainPortMap v i j)) ag23TenFin := by
        rw [ag23TenFin_allMixed_iff]
        intro j
        rw [hreq, liftChainVal_chainPortMap, liftChainVal_chainPortMap]
        rfl
      exact hfin r₀ hr₀
    · have hc := hcl (cs.get i) (List.get_mem cs i)
      apply (mixedBit_iff r (clauseMonoReport (cs.get i) i)).mp
      rw [hreq]
      unfold SignedReport.holds at hc
      simpa only [clauseMonoReport, liftChainVal_clauseLitPort] using hc

/-! ## Part 5. Arbitrary-arity strictly linear `×1` parsimonious realization (`k : Nat`) -/

/-- Variable carrier for realizing any pole-flip-invariant relation of arity `k = m + 3` with `C`
    forbidden antipodal pairs: `m + 3` boundary variables plus `m` deterministic auxiliaries per
    forbidden antipodal pair. -/
inductive SplitVar (m C : Nat) where
  | bd (j : Fin (m + 3))
  | aux (c : Fin C) (s : Fin m)
  deriving DecidableEq

def allSplitVars (m C : Nat) : List (SplitVar m C) :=
  (List.finRange (m + 3)).map SplitVar.bd ++
  (List.finRange C).flatMap fun c => (List.finRange m).map (SplitVar.aux c)

theorem mem_allSplitVars {m C : Nat} (v : SplitVar m C) : v ∈ allSplitVars m C := by
  unfold allSplitVars
  cases v with
  | bd j => simp
  | aux c s => simp

/-- Exact deterministic value of auxiliary `s` for forbidden antipodal representative `rep`
    evaluated on boundary assignment `b`. -/
def auxTarget {m : Nat} (rep b : Fin (m + 3) → Bool) : (s : Nat) → s < m → Bool
  | 0, _ =>
    let u0 := Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩)
    let u1 := Bool.xor (b ⟨1, by omega⟩) (rep ⟨1, by omega⟩)
    let u2 := Bool.xor (b ⟨2, by omega⟩) (rep ⟨2, by omega⟩)
    relOr3 u0 u1 u2
  | s + 1, hs =>
    let u0 := Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩)
    let prev := auxTarget rep b s (by omega)
    let uNext := Bool.xor (b ⟨s + 3, by omega⟩) (rep ⟨s + 3, by omega⟩)
    relOr3 u0 prev uNext

private theorem auxTarget_eq_u0_iff {m : Nat} (rep b : Fin (m + 3) → Bool) :
    ∀ (s : Nat) (hs : s < m),
      auxTarget rep b s hs = Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩) ↔
        ∀ (j : Nat) (hj : j ≤ s + 2),
          Bool.xor (b ⟨j, by omega⟩) (rep ⟨j, by omega⟩) =
            Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩) := by
  intro s
  induction s with
  | zero =>
    intro hs
    unfold auxTarget
    rw [relOr3_eq_anchor_iff]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      match j with
      | 0 => rfl
      | 1 => exact h1
      | 2 => exact h2
      | j + 3 => omega
    · intro hall
      exact ⟨hall 1 (by omega), hall 2 (by omega)⟩
  | succ s ih =>
    intro hs
    unfold auxTarget
    rw [relOr3_eq_anchor_iff, ih (by omega)]
    constructor
    · rintro ⟨hprev, hlast⟩ j hj
      by_cases hle : j ≤ s + 2
      · exact hprev j hle
      · have heq : j = s + 3 := by omega
        subst heq; exact hlast
    · intro hall
      exact ⟨fun j hj => hall j (by omega), hall (s + 3) (by omega)⟩

/-- Three deterministic-gate signed NAE-3 clauses forcing `t = relOr3 u₁ u₂ u₃` on distinct
    variables `(v₁, v₂, v₃, vt)` with polarities `(s₁, s₂, s₃)` (where `true` = positive). -/
def detGateClauses {V : Type} (v₁ : V) (s₁ : Bool) (v₂ : V) (s₂ : Bool)
    (v₃ : V) (s₃ : Bool) (vt : V) : List (SignedReport V) :=
  [ ⟨v₂, s₂, v₃, s₃, vt, false⟩,
    ⟨v₁, s₁, v₂, !s₂, vt, true⟩,
    ⟨v₁, s₁, v₃, !s₃, vt, true⟩ ]

/-- Polarity for `u_j = xor (b j) (rep j)`: `true` (positive `b j`) when `rep j = false`,
    `false` (negated `!b j`) when `rep j = true`. -/
def repPol (r : Bool) : Bool := !r

private theorem evalSignedLit_repPol {V : Type} (f : V → Bool) (v : V) (r : Bool) :
    evalSignedLit f v (repPol r) = Bool.xor (f v) r := by
  unfold evalSignedLit repPol
  cases f v <;> cases r <;> rfl

/-- Distinct-variable signed NAE-3 clauses excluding exactly the antipodal pair `{rep, !rep}`
    on `Fin (m + 3)` while uniquely determining all `m` auxiliary variables `.aux c s`. -/
def antipodalSplitClauses {m C : Nat} (c : Fin C) (rep : Fin (m + 3) → Bool) :
    List (SignedReport (SplitVar m C)) :=
  match m with
  | 0 =>
    [ ⟨.bd ⟨0, by decide⟩, repPol (rep ⟨0, by decide⟩),
       .bd ⟨1, by decide⟩, repPol (rep ⟨1, by decide⟩),
       .bd ⟨2, by decide⟩, repPol (rep ⟨2, by decide⟩)⟩ ]
  | m' + 1 =>
    let step0 := detGateClauses
      (.bd ⟨0, by omega⟩) (repPol (rep ⟨0, by omega⟩))
      (.bd ⟨1, by omega⟩) (repPol (rep ⟨1, by omega⟩))
      (.bd ⟨2, by omega⟩) (repPol (rep ⟨2, by omega⟩))
      (.aux c ⟨0, by omega⟩)
    let restSteps := (List.finRange m').flatMap fun s =>
      detGateClauses
        (.bd ⟨0, by omega⟩) (repPol (rep ⟨0, by omega⟩))
        (.aux c ⟨s.val, by omega⟩) true
        (.bd ⟨s.val + 3, by omega⟩) (repPol (rep ⟨s.val + 3, by omega⟩))
        (.aux c ⟨s.val + 1, by omega⟩)
    let finalClause :=
      ⟨.bd ⟨0, by omega⟩, repPol (rep ⟨0, by omega⟩),
       .aux c ⟨m', by omega⟩, true,
       .bd ⟨m' + 3, by omega⟩, repPol (rep ⟨m' + 3, by omega⟩)⟩
    step0 ++ restSteps ++ [finalClause]

theorem antipodalSplitClauses_distinct {m C : Nat} (c : Fin C) (rep : Fin (m + 3) → Bool) :
    ∀ cl ∈ antipodalSplitClauses c rep, cl.distinctVars := by
  intro cl hcl
  cases m with
  | zero =>
    unfold antipodalSplitClauses at hcl
    simp only [List.mem_singleton] at hcl
    subst hcl
    unfold SignedReport.distinctVars; dsimp only
    refine ⟨?_, ?_, ?_⟩ <;>
      (intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide))
  | succ m' =>
    unfold antipodalSplitClauses at hcl
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_singleton] at hcl
    rcases hcl with ((h0 | ⟨s, hs⟩) | rfl)
    · unfold detGateClauses at h0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
      rcases h0 with rfl | rfl | rfl <;> (unfold SignedReport.distinctVars; dsimp only)
      · refine ⟨?_, ?_, ?_⟩
        · intro h; injection h with h'; have hv := congrArg Fin.val h'; dsimp only at hv; omega
        · intro h; exact nomatch h
        · intro h; exact nomatch h
      · refine ⟨?_, ?_, ?_⟩
        · intro h; injection h with h'; have hv := congrArg Fin.val h'; dsimp only at hv; omega
        · intro h; exact nomatch h
        · intro h; exact nomatch h
      · refine ⟨?_, ?_, ?_⟩
        · intro h; injection h with h'; have hv := congrArg Fin.val h'; dsimp only at hv; omega
        · intro h; exact nomatch h
        · intro h; exact nomatch h
    · unfold detGateClauses at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> (unfold SignedReport.distinctVars; dsimp only)
      · refine ⟨?_, ?_, ?_⟩
        · intro h; exact nomatch h
        · intro h; injection h with _ h'; have hv := congrArg Fin.val h'; dsimp only at hv; omega
        · intro h; exact nomatch h
      · refine ⟨?_, ?_, ?_⟩
        · intro h; exact nomatch h
        · intro h; exact nomatch h
        · intro h; injection h with _ h'; have hv := congrArg Fin.val h'; dsimp only at hv; omega
      · refine ⟨?_, ?_, ?_⟩
        · intro h; injection h with h'; have hv := congrArg Fin.val h'; dsimp only at hv; omega
        · intro h; exact nomatch h
        · intro h; exact nomatch h
    · unfold SignedReport.distinctVars; dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro h; exact nomatch h
      · intro h; injection h with h'; have hv := congrArg Fin.val h'; dsimp only at hv; omega
      · intro h; exact nomatch h

private theorem evalSignedLit_not {V : Type} (f : V → Bool) (v : V) (s : Bool) :
    evalSignedLit f v (!s) = !(evalSignedLit f v s) := by
  unfold evalSignedLit
  cases s <;> cases f v <;> rfl

theorem antipodalSplitClauses_iff {m C : Nat} (c : Fin C) (rep : Fin (m + 3) → Bool)
    (f : SplitVar m C → Bool) :
    (∀ cl ∈ antipodalSplitClauses c rep, cl.holds f) ↔
      (∀ s : Fin m, f (.aux c s) = auxTarget rep (fun j => f (.bd j)) s.val s.isLt) ∧
      ((fun j => f (.bd j)) ≠ rep ∧ (fun j => f (.bd j)) ≠ fun j => !(rep j)) := by
  let b : Fin (m + 3) → Bool := fun j => f (.bd j)
  have hnotBoth :
      (¬ ∀ j : Fin (m + 3), Bool.xor (b j) (rep j) = Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩)) ↔
      (b ≠ rep ∧ b ≠ fun j => !(rep j)) := by
    have hxor_same : ∀ x : Bool, Bool.xor x x = false := by intro x; cases x <;> rfl
    have hxor_not : ∀ x : Bool, Bool.xor (!x) x = true := by intro x; cases x <;> rfl
    constructor
    · intro hnot
      refine ⟨fun heq => hnot (fun j => by rw [heq, hxor_same, hxor_same]),
              fun heq => hnot (fun j => by rw [heq]; dsimp only; rw [hxor_not, hxor_not])⟩
    · rintro ⟨hne1, hne2⟩ hall
      cases h0 : Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩) with
      | false =>
        apply hne1
        funext j
        have hj := hall j; rw [h0] at hj
        cases hbj : b j <;> cases hrj : rep j <;> simp_all
      | true =>
        apply hne2
        funext j
        have hj := hall j; rw [h0] at hj
        cases hbj : b j <;> cases hrj : rep j <;> simp_all
  cases m with
  | zero =>
    unfold antipodalSplitClauses
    simp only [List.mem_singleton, forall_eq, SignedReport.holds, evalSignedLit_repPol]
    have hvac : ∀ s : Fin 0, f (.aux c s) = auxTarget rep b s.val s.isLt := fun s => Fin.elim0 s
    rw [← hnotBoth]
    constructor
    · intro hm
      refine ⟨hvac, fun hall => ?_⟩
      have h1 := hall ⟨1, by decide⟩
      have h2 := hall ⟨2, by decide⟩
      change mixedBit (Bool.xor (b ⟨0, by decide⟩) (rep ⟨0, by decide⟩))
        (Bool.xor (b ⟨1, by decide⟩) (rep ⟨1, by decide⟩))
        (Bool.xor (b ⟨2, by decide⟩) (rep ⟨2, by decide⟩)) = true at hm
      rw [h1, h2] at hm
      cases Bool.xor (b ⟨0, by decide⟩) (rep ⟨0, by decide⟩) <;> simp [mixedBit] at hm
    · rintro ⟨_, hnot⟩
      change mixedBit (Bool.xor (b ⟨0, by decide⟩) (rep ⟨0, by decide⟩))
        (Bool.xor (b ⟨1, by decide⟩) (rep ⟨1, by decide⟩))
        (Bool.xor (b ⟨2, by decide⟩) (rep ⟨2, by decide⟩)) = true
      cases h0 : Bool.xor (b ⟨0, by decide⟩) (rep ⟨0, by decide⟩) <;>
      cases h1 : Bool.xor (b ⟨1, by decide⟩) (rep ⟨1, by decide⟩) <;>
      cases h2 : Bool.xor (b ⟨2, by decide⟩) (rep ⟨2, by decide⟩)
      · exfalso; apply hnot; intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rw [h1, h0] | ⟨2, _⟩ => rw [h2, h0]
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exfalso; apply hnot; intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rw [h1, h0] | ⟨2, _⟩ => rw [h2, h0]
  | succ m' =>
    have hgate : ∀ {v₁ v₂ v₃ vt : SplitVar (m' + 1) C} {s₁ s₂ s₃ : Bool},
        (∀ cl ∈ detGateClauses v₁ s₁ v₂ s₂ v₃ s₃ vt, cl.holds f) ↔
        f vt = relOr3 (evalSignedLit f v₁ s₁) (evalSignedLit f v₂ s₂) (evalSignedLit f v₃ s₃) := by
      intro v₁ v₂ v₃ vt s₁ s₂ s₃
      unfold detGateClauses
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        SignedReport.holds, evalSignedLit_not]
      have hf : evalSignedLit f vt false = !(f vt) := rfl
      have ht : evalSignedLit f vt true = f vt := rfl
      rw [hf, ht]
      exact detGate_iff _ _ _ _
    have hsplit : (∀ cl ∈ antipodalSplitClauses c rep, cl.holds f) ↔
        (f (.aux c ⟨0, by omega⟩) = auxTarget rep b 0 (by omega)) ∧
        (∀ s : Fin m', f (.aux c ⟨s.val + 1, by omega⟩) =
          relOr3 (Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩))
            (f (.aux c ⟨s.val, by omega⟩))
            (Bool.xor (b ⟨s.val + 3, by omega⟩) (rep ⟨s.val + 3, by omega⟩))) ∧
        (mixedBit (Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩))
          (f (.aux c ⟨m', by omega⟩))
          (Bool.xor (b ⟨m' + 3, by omega⟩) (rep ⟨m' + 3, by omega⟩)) = true) := by
      unfold antipodalSplitClauses
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_singleton]
      have heval_true : ∀ v : SplitVar (m' + 1) C, evalSignedLit f v true = f v := fun _ => rfl
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_⟩
        · have h0 := hgate.mp (fun cl hcl => hall cl (Or.inl (Or.inl hcl)))
          simpa only [evalSignedLit_repPol, auxTarget, b] using h0
        · intro s
          have hs := hgate.mp (fun cl hcl => hall cl (Or.inl (Or.inr ⟨s, hcl⟩)))
          simpa only [evalSignedLit_repPol, heval_true, b] using hs
        · have hf := hall _ (Or.inr rfl)
          unfold SignedReport.holds at hf
          simpa only [evalSignedLit_repPol, heval_true, b] using hf
      · rintro ⟨h0, hsteps, hfin⟩ cl hcl
        rcases hcl with ((hc0 | ⟨s, hcs⟩) | rfl)
        · exact hgate.mpr (by simpa only [evalSignedLit_repPol, auxTarget, b] using h0) cl hc0
        · exact hgate.mpr (by simpa only [evalSignedLit_repPol, heval_true, b] using hsteps s) cl hcs
        · unfold SignedReport.holds
          simpa only [evalSignedLit_repPol, heval_true, b] using hfin
    rw [hsplit, ← hnotBoth]
    constructor
    · rintro ⟨h0, hsteps, hfin⟩
      have haux : ∀ (s : Nat) (hs : s < m' + 1),
          f (.aux c ⟨s, hs⟩) = auxTarget rep b s hs := by
        intro s
        induction s with
        | zero => intro _; exact h0
        | succ s ih =>
          intro hs
          rw [hsteps ⟨s, by omega⟩, ih (by omega)]
          rfl
      refine ⟨fun s => haux s.val s.isLt, ?_⟩
      intro hall
      have hlast : f (.aux c ⟨m', by omega⟩) = Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩) := by
        rw [haux m' (by omega), auxTarget_eq_u0_iff]
        intro j hj; exact hall ⟨j, by omega⟩
      have huLast := hall ⟨m' + 3, by omega⟩
      rw [hlast, huLast] at hfin
      cases Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩) <;> simp [mixedBit] at hfin
    · rintro ⟨haux, hnot⟩
      refine ⟨haux ⟨0, by omega⟩, ?_, ?_⟩
      · intro s
        rw [haux ⟨s.val + 1, by omega⟩, haux ⟨s.val, by omega⟩]; rfl
      · rw [haux ⟨m', by omega⟩]
        cases hmix : mixedBit (Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩))
            (auxTarget rep b m' (by omega))
            (Bool.xor (b ⟨m' + 3, by omega⟩) (rep ⟨m' + 3, by omega⟩)) with
        | true => rfl
        | false =>
          exfalso
          have heq : auxTarget rep b m' (by omega) =
              Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩) ∧
              Bool.xor (b ⟨m' + 3, by omega⟩) (rep ⟨m' + 3, by omega⟩) =
              Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩) := by
            revert hmix
            cases Bool.xor (b ⟨0, by omega⟩) (rep ⟨0, by omega⟩) <;>
            cases auxTarget rep b m' (by omega) <;>
            cases Bool.xor (b ⟨m' + 3, by omega⟩) (rep ⟨m' + 3, by omega⟩) <;> decide
          have hallPrev := (auxTarget_eq_u0_iff rep b m' (by omega)).mp heq.1
          apply hnot
          intro j
          by_cases hle : j.val ≤ m' + 2
          · exact hallPrev j.val hle
          · have hjv : j.val = m' + 3 := by omega
            have hj : j = ⟨m' + 3, by omega⟩ := Fin.ext hjv
            rw [hj]; exact heq.2

/-- Enumerate all Boolean vectors of length `n` as functions `Fin n → Bool`. -/
def allVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (allVecs n).map (fun v i => if h : i.val = 0 then false else v ⟨i.val - 1, by omega⟩) ++
    (allVecs n).map (fun v i => if h : i.val = 0 then true else v ⟨i.val - 1, by omega⟩)

theorem mem_allVecs : ∀ (n : Nat) (v : Fin n → Bool), v ∈ allVecs n := by
  intro n
  induction n with
  | zero =>
    intro v
    simp only [allVecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    intro v
    let tail : Fin n → Bool := fun j => v ⟨j.val + 1, by omega⟩
    have ht := ih tail
    unfold allVecs
    simp only [List.mem_append, List.mem_map]
    cases hv0 : v ⟨0, by omega⟩ with
    | false =>
      left
      refine ⟨tail, ht, ?_⟩
      funext i
      by_cases h0 : i.val = 0
      · rw [dif_pos h0]; have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi, hv0]
      · rw [dif_neg h0]; dsimp only [tail]; congr 1
        have hsub : i.val - 1 + 1 = i.val := by omega
        exact Fin.ext hsub
    | true =>
      right
      refine ⟨tail, ht, ?_⟩
      funext i
      by_cases h0 : i.val = 0
      · rw [dif_pos h0]; have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi, hv0]
      · rw [dif_neg h0]; dsimp only [tail]; congr 1
        have hsub : i.val - 1 + 1 = i.val := by omega
        exact Fin.ext hsub

/-- **Main Track B Theorem (Arbitrary-Arity Strictly Linear `×1` Parsimonious Realization):**
    For every arity `k : Nat` and every decidable `R : (Fin k → Bool) → Bool`, `R` is realized
    by a finite strictly 3-uniform, strictly linear monotone witnessed-difference patch with
    exact `×1` unique interior extension on every allowed tuple and `0` on every forbidden tuple
    if and only if `R` is invariant under global pole flip `b ↦ !b`. -/
private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : Function.Injective f)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hm
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj heq ▸ hb)

private theorem nodup_flatMap_disj {α β : Type} {xs : List α} (hnd : xs.Nodup)
    (g : α → List β) (hgnd : ∀ x ∈ xs, (g x).Nodup)
    (hdisj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ ≠ x₂ → ∀ y, y ∈ g x₁ → y ∉ g x₂) :
    (xs.flatMap g).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hgnd a (List.mem_cons_self ..),
      ih hnd.2 (fun x hx => hgnd x (List.mem_cons_of_mem a hx))
        (fun x₁ hx₁ x₂ hx₂ hne => hdisj x₁ (List.mem_cons_of_mem a hx₁) x₂ (List.mem_cons_of_mem a hx₂) hne),
      fun y₁ hy₁ y₂ hy₂ heq => ?_⟩
    subst heq
    obtain ⟨x₂, hx₂, hyx₂⟩ := List.mem_flatMap.mp hy₂
    exact hdisj a (List.mem_cons_self ..) x₂ (List.mem_cons_of_mem a hx₂)
      (fun heq => hnd.1 (heq ▸ hx₂)) y₁ hy₁ hyx₂

def allSumPorts (k' m' : Nat) : List (Sum (Fin k') (Fin m')) :=
  (List.finRange k').map Sum.inl ++ (List.finRange m').map Sum.inr

theorem allSumPorts_nodup (k' m' : Nat) : (allSumPorts k' m').Nodup := by
  unfold allSumPorts
  rw [List.nodup_append]
  refine ⟨nodup_map_inj (fun _ _ h => Sum.inl.inj h) (List.nodup_finRange k'),
    nodup_map_inj (fun _ _ h => Sum.inr.inj h) (List.nodup_finRange m'),
    fun a ha b hb hab => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  exact nomatch hab

theorem mem_allSumPorts (k' m' : Nat) (p : Sum (Fin k') (Fin m')) : p ∈ allSumPorts k' m' := by
  unfold allSumPorts
  cases p with
  | inl i => simp
  | inr j => simp

theorem allSplitVars_nodup (m C : Nat) : (allSplitVars m C).Nodup := by
  unfold allSplitVars
  rw [List.nodup_append]
  refine ⟨nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange (m + 3)),
    nodup_flatMap_disj (List.nodup_finRange C) (fun c => (List.finRange m).map (SplitVar.aux c))
      (fun c _ => nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange m))
      (fun c₁ _ c₂ _ hne y hy₁ hy₂ => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy₁
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hy₂
        injection heq with hc _
        exact hne hc.symm),
    fun a ha b hb hab => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
  exact nomatch hab

def allChainPorts {V : Type} (vars : List V) (L : Nat) : List (ChainPort V L) :=
  vars.map ChainPort.root ++
  vars.flatMap fun v =>
    (List.finRange L).flatMap fun i =>
      (List.finRange 8).map (ChainPort.link v i)

theorem allChainPorts_nodup {V : Type} {vars : List V} (hvnd : vars.Nodup) (L : Nat) :
    (allChainPorts vars L).Nodup := by
  unfold allChainPorts
  rw [List.nodup_append]
  refine ⟨nodup_map_inj (fun _ _ h => by injection h) hvnd,
    nodup_flatMap_disj hvnd _ (fun v _ =>
      nodup_flatMap_disj (List.nodup_finRange L) _
        (fun i _ => nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange 8))
        (fun i₁ _ i₂ _ hne y hy₁ hy₂ => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy₁
          obtain ⟨_, _, heq⟩ := List.mem_map.mp hy₂
          injection heq with _ hi _
          exact hne hi.symm))
      (fun v₁ _ v₂ _ hne y hy₁ hy₂ => by
        obtain ⟨_, _, hm₁⟩ := List.mem_flatMap.mp hy₁
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm₁
        obtain ⟨_, _, hm₂⟩ := List.mem_flatMap.mp hy₂
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hm₂
        injection heq with hv _ _
        exact hne hv.symm),
    fun a ha b hb hab => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, hm₁⟩ := List.mem_flatMap.mp hb
  obtain ⟨_, _, hm₂⟩ := List.mem_flatMap.mp hm₁
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm₂
  exact nomatch hab

theorem mem_allChainPorts {V : Type} {vars : List V} (hvars : ∀ v : V, v ∈ vars)
    {L : Nat} (p : ChainPort V L) : p ∈ allChainPorts vars L := by
  unfold allChainPorts
  cases p with
  | root v => exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hvars v, rfl⟩)
  | link v i s =>
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨v, hvars v,
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩⟩⟩

/-- **Main Track B Theorem (Arbitrary-Arity Strictly Linear `×1` Parsimonious Realization):**
    For every arity `k : Nat` and every decidable `R : (Fin k → Bool) → Bool`, `R` is realized
    by a finite strictly 3-uniform, strictly linear monotone witnessed-difference patch with
    exact `×1` unique interior extension on every allowed tuple and `0` on every forbidden tuple
    if and only if `R` is invariant under global pole flip `b ↦ !b`. -/
theorem arbitrary_arity_linear_parsimonious {k : Nat} (R : (Fin k → Bool) → Bool) :
    LinearParsimoniousRealized (fun b => R b = true) ↔
      ∀ b : Fin k → Bool, R (fun i => !(b i)) = R b := by
  constructor
  · rintro ⟨P, _, _, bd, rs, _, _, _, _, hreal⟩ b
    cases hRb : R b with
    | true =>
      obtain ⟨r, ⟨hbd, hall⟩, _⟩ := (hreal b).1 hRb
      have hflip : AllMixed (fun p => !(r p)) rs := (allMixed_flip r rs).mpr hall
      cases hRf : R (fun i => !(b i)) with
      | true => rfl
      | false =>
        exfalso
        exact (hreal (fun i => !(b i))).2 (by dsimp only; rw [hRf]; exact Bool.noConfusion)
          ⟨fun p => !(r p), fun i => congrArg (!·) (hbd i), hflip⟩
    | false =>
      cases hRf : R (fun i => !(b i)) with
      | false => rfl
      | true =>
        obtain ⟨r, ⟨hbd, hall⟩, _⟩ := (hreal (fun i => !(b i))).1 hRf
        have hflip : AllMixed (fun p => !(r p)) rs := (allMixed_flip r rs).mpr hall
        exfalso
        exact (hreal b).2 (by dsimp only; rw [hRb]; exact Bool.noConfusion)
          ⟨fun p => !(r p), fun i => by dsimp only; rw [hbd i, Bool.not_not], hflip⟩
  · intro hinv
    -- Helper for `R = false` everywhere: `ag23Complete` on `Fin 9` (0 solutions, strictly linear)
    have hunsat : ∀ (k' : Nat), LinearParsimoniousRealized (k := k') (fun _ => False) := by
      intro k'
      refine ⟨Sum (Fin k') (Fin 9), inferInstance, allSumPorts k' 9, Sum.inl,
        ag23Lines.map (mapReport Sum.inr), allSumPorts_nodup k' 9, mem_allSumPorts k' 9,
        fun _ _ h => Sum.inl.inj h, ?_, ?_⟩
      · exact strictlyLinear_map (fun _ _ h => Sum.inr.inj h) (strictlyLinear_of_bool (by decide))
      · intro b
        refine ⟨fun h => False.elim h, fun _ => ?_⟩
        rintro ⟨r, _, hall⟩
        have h9 : AllMixed (fun j => r (Sum.inr j)) ag23Lines := fun row hrow =>
          hall (mapReport Sum.inr row) (List.mem_map.mpr ⟨row, hrow, rfl⟩)
        exact ag23_unsat ⟨fun j => r (Sum.inr j), h9⟩
    -- Helper for `R = true` everywhere: empty report list on `Fin k'` (unique completion = `b`)
    have htrue : ∀ (k' : Nat), LinearParsimoniousRealized (k := k') (fun _ => True) := by
      intro k'
      refine ⟨Fin k', inferInstance, List.finRange k', id, [],
        List.nodup_finRange k', List.mem_finRange, fun _ _ h => h,
        ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, fun b => ?_⟩
      exact ⟨fun _ => ⟨b, ⟨fun _ => rfl, fun _ h => nomatch h⟩, fun r hbd _ => funext hbd⟩,
             fun h => False.elim (h trivial)⟩
    match k with
    | 0 =>
      cases hR : R (fun i => Fin.elim0 i) with
      | true =>
        have heq : (fun b => R b = true) = (fun _ => True) := by
          funext b; have : b = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
          rw [this, hR]; exact propext ⟨fun _ => trivial, fun _ => rfl⟩
        rw [heq]; exact htrue 0
      | false =>
        have heq : (fun b => R b = true) = (fun _ => False) := by
          funext b; have : b = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
          rw [this, hR]; exact propext ⟨Bool.noConfusion, False.elim⟩
        rw [heq]; exact hunsat 0
    | 1 =>
      let b0 : Fin 1 → Bool := fun _ => false
      have hallR : ∀ b : Fin 1 → Bool, R b = R b0 := by
        intro b
        cases hb : b 0 with
        | false =>
          have : b = b0 := funext fun i => by have hi : i = 0 := Fin.ext (by omega); rw [hi, hb]
          rw [this]
        | true =>
          have : b = fun i => !(b0 i) := funext fun i => by have hi : i = 0 := Fin.ext (by omega); rw [hi, hb]; rfl
          rw [this, hinv]
      cases hR : R b0 with
      | true =>
        have heq : (fun b => R b = true) = (fun _ => True) := by
          funext b; rw [hallR b, hR]; exact propext ⟨fun _ => trivial, fun _ => rfl⟩
        rw [heq]; exact htrue 1
      | false =>
        have heq : (fun b => R b = true) = (fun _ => False) := by
          funext b; rw [hallR b, hR]; exact propext ⟨Bool.noConfusion, False.elim⟩
        rw [heq]; exact hunsat 1
    | 2 =>
      let b00 : Fin 2 → Bool := fun _ => false
      let b01 : Fin 2 → Bool := fun i => if i.val = 0 then false else true
      have hcase2 : ∀ b : Fin 2 → Bool,
          (b = b00 ∨ b = fun i => !(b00 i)) ∨ (b = b01 ∨ b = fun i => !(b01 i)) := by
        intro b
        cases h0 : b ⟨0, by decide⟩ <;> cases h1 : b ⟨1, by decide⟩
        · left; left; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
        · right; left; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
        · right; right; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
        · left; right; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
      cases h00 : R b00 <;> cases h01 : R b01
      · -- (false, false): empty relation
        have heq : (fun b => R b = true) = (fun _ => False) := by
          funext b
          have hRb : R b = false := by
            rcases hcase2 b with (rfl | rfl) | (rfl | rfl)
            · exact h00
            · rw [hinv]; exact h00
            · exact h01
            · rw [hinv]; exact h01
          rw [hRb]; exact propext ⟨Bool.noConfusion, False.elim⟩
        rw [heq]; exact hunsat 2
      · -- (false, true): `a ≠ b` -> single `ag23TenFin` with boundary ports `(0, 4)`!
        let bd : Fin 2 → Fin 9 := fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
        refine ⟨Fin 9, inferInstance, List.finRange 9, bd, ag23TenFin,
          List.nodup_finRange 9, List.mem_finRange, ?_, ag23TenFin_strictlyLinear, fun b => ?_⟩
        · intro i j hij
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
          | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => simp [bd] at hij
        · have hRb_iff : R b = true ↔ b ⟨1, by decide⟩ = !(b ⟨0, by decide⟩) := by
            rcases hcase2 b with (rfl | rfl) | (rfl | rfl)
            · rw [h00]; simp [b00]
            · rw [hinv, h00]; simp [b00]
            · rw [h01]; simp [b01]
            · rw [hinv, h01]; simp [b01]
          constructor
          · intro hRb
            have hne := hRb_iff.mp hRb
            refine ⟨tenPortVal (b ⟨0, by decide⟩), ⟨?_, ?_⟩, ?_⟩
            · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => simpa [bd, tenPortVal] using hne.symm
            · exact (ag23TenFin_allMixed_iff _).mpr (fun _ => rfl)
            · intro r hbd hall
              have hr0 : r 0 = b ⟨0, by decide⟩ := hbd ⟨0, by decide⟩
              funext j; rw [(ag23TenFin_allMixed_iff r).mp hall j, hr0]
          · intro hnot
            rintro ⟨r, hbd, hall⟩
            have hr0 : r 0 = b ⟨0, by decide⟩ := hbd ⟨0, by decide⟩
            have hr4 : r 4 = b ⟨1, by decide⟩ := hbd ⟨1, by decide⟩
            have h4eq := (ag23TenFin_allMixed_iff r).mp hall 4
            rw [hr0, hr4] at h4eq
            exact hnot (hRb_iff.mpr h4eq)
      · -- (true, false): `a = b` -> single `ag23TenFin` with boundary ports `(0, 1)`!
        let bd : Fin 2 → Fin 9 := fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
        refine ⟨Fin 9, inferInstance, List.finRange 9, bd, ag23TenFin,
          List.nodup_finRange 9, List.mem_finRange, ?_, ag23TenFin_strictlyLinear, fun b => ?_⟩
        · intro i j hij
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
          | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => simp [bd] at hij
        · have hRb_iff : R b = true ↔ b ⟨1, by decide⟩ = b ⟨0, by decide⟩ := by
            rcases hcase2 b with (rfl | rfl) | (rfl | rfl)
            · rw [h00]; simp [b00]
            · rw [hinv, h00]; simp [b00]
            · rw [h01]; simp [b01]
            · rw [hinv, h01]; simp [b01]
          constructor
          · intro hRb
            have heq := hRb_iff.mp hRb
            refine ⟨tenPortVal (b ⟨0, by decide⟩), ⟨?_, ?_⟩, ?_⟩
            · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => simpa [bd, tenPortVal] using heq.symm
            · exact (ag23TenFin_allMixed_iff _).mpr (fun _ => rfl)
            · intro r hbd hall
              have hr0 : r 0 = b ⟨0, by decide⟩ := hbd ⟨0, by decide⟩
              funext j; rw [(ag23TenFin_allMixed_iff r).mp hall j, hr0]
          · intro hnot
            rintro ⟨r, hbd, hall⟩
            have hr0 : r 0 = b ⟨0, by decide⟩ := hbd ⟨0, by decide⟩
            have hr1 : r 1 = b ⟨1, by decide⟩ := hbd ⟨1, by decide⟩
            have h1eq := (ag23TenFin_allMixed_iff r).mp hall 1
            rw [hr0, hr1] at h1eq
            exact hnot (hRb_iff.mpr h1eq)
      · -- (true, true): full relation
        have heq : (fun b => R b = true) = (fun _ => True) := by
          funext b
          have hRb : R b = true := by
            rcases hcase2 b with (rfl | rfl) | (rfl | rfl)
            · exact h00
            · rw [hinv]; exact h00
            · exact h01
            · rw [hinv]; exact h01
          rw [hRb]; exact propext ⟨fun _ => trivial, fun _ => rfl⟩
        rw [heq]; exact htrue 2
    | m + 3 =>
      -- General arbitrary arity `k = m + 3`!
      let forb : List (Fin (m + 3) → Bool) :=
        (allVecs (m + 3)).filter fun v => !(v ⟨0, by omega⟩) && !(R v)
      let C := forb.length
      let cs : List (SignedReport (SplitVar m C)) :=
        (List.finRange C).flatMap fun c => antipodalSplitClauses c (forb.get c)
      let rs := compileLinear (allSplitVars m C) cs
      let bd : Fin (m + 3) → ChainPort (SplitVar m C) cs.length :=
        fun j => ChainPort.root (SplitVar.bd j)
      have hdist : ∀ i : Fin cs.length, (cs.get i).distinctVars := by
        intro i
        have hmem : cs.get i ∈ cs := List.get_mem cs i
        simp only [cs, List.mem_flatMap, List.mem_finRange, true_and] at hmem
        rcases hmem with ⟨c, hc⟩
        exact antipodalSplitClauses_distinct c (forb.get c) (cs.get i) hc
      refine ⟨ChainPort (SplitVar m C) cs.length, inferInstance,
        allChainPorts (allSplitVars m C) cs.length, bd, rs,
        allChainPorts_nodup (allSplitVars_nodup m C) cs.length,
        mem_allChainPorts mem_allSplitVars, ?_,
        compileLinear_strictlyLinear (allSplitVars m C) cs hdist, fun b => ?_⟩
      · intro i j hij; injection hij with h'; injection h'
      · have hcs_iff : ∀ f : SplitVar m C → Bool,
            (∀ cl ∈ cs, cl.holds f) ↔
            (∀ c : Fin C, ∀ s : Fin m,
              f (.aux c s) = auxTarget (forb.get c) (fun j => f (.bd j)) s.val s.isLt) ∧
            R (fun j => f (.bd j)) = true := by
          intro f
          let b' : Fin (m + 3) → Bool := fun j => f (.bd j)
          have hstep : (∀ cl ∈ cs, cl.holds f) ↔
              ∀ c : Fin C, ∀ cl ∈ antipodalSplitClauses c (forb.get c), cl.holds f := by
            simp only [cs, List.mem_flatMap, List.mem_finRange, true_and]
            constructor
            · intro h c cl hcl; exact h cl ⟨c, hcl⟩
            · rintro h cl ⟨c, hcl⟩; exact h c cl hcl
          rw [hstep]
          constructor
          · intro hall
            refine ⟨fun c => ((antipodalSplitClauses_iff c (forb.get c) f).mp (hall c)).1, ?_⟩
            cases hRb' : R b' with
            | true => rfl
            | false =>
              exfalso
              cases hb0 : b' ⟨0, by omega⟩ with
              | false =>
                have hmem : b' ∈ forb := by
                  simp only [forb, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
                  exact ⟨mem_allVecs (m + 3) b', hb0, hRb'⟩
                obtain ⟨c, hc⟩ := List.mem_iff_get.mp hmem
                have hne := ((antipodalSplitClauses_iff c (forb.get c) f).mp (hall c)).2.1
                exact hne hc.symm
              | true =>
                let nb' : Fin (m + 3) → Bool := fun j => !(b' j)
                have hmem : nb' ∈ forb := by
                  simp only [forb, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
                  refine ⟨mem_allVecs (m + 3) nb', ?_, ?_⟩
                  · simp only [nb', Bool.not_eq_false']; exact hb0
                  · simpa [nb', hinv] using hRb'
                obtain ⟨c, hc⟩ := List.mem_iff_get.mp hmem
                have hne := ((antipodalSplitClauses_iff c (forb.get c) f).mp (hall c)).2.2
                apply hne
                funext j
                rw [hc]; change b' j = !(!(b' j)); rw [Bool.not_not]
          · rintro ⟨haux, hRb'⟩ c
            rw [antipodalSplitClauses_iff]
            refine ⟨haux c, ?_, ?_⟩
            · intro heq
              have hmem := List.get_mem forb c
              simp only [forb, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hmem
              have : R (fun j => f (.bd j)) = false := by rw [heq]; exact hmem.2.2
              rw [this] at hRb'; exact Bool.noConfusion hRb'
            · intro heq
              have hmem := List.get_mem forb c
              simp only [forb, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hmem
              have : R (fun j => f (.bd j)) = false := by
                have h1 : R (fun j => !(forb.get c j)) = R (forb.get c) := hinv (forb.get c)
                rw [heq, h1]; exact hmem.2.2
              rw [this] at hRb'; exact Bool.noConfusion hRb'
        let targetVar : SplitVar m C → Bool
          | .bd j => b j
          | .aux c s => auxTarget (forb.get c) b s.val s.isLt
        constructor
        · intro hRb
          refine ⟨liftChainVal targetVar, ⟨fun _ => rfl, ?_⟩, ?_⟩
          · rw [compileLinear_allMixed_iff (allSplitVars m C) mem_allSplitVars cs]
            refine ⟨rfl, (hcs_iff targetVar).mpr ⟨fun _ _ => rfl, hRb⟩⟩
          · intro r hbd hall
            obtain ⟨hreq, hcl⟩ := (compileLinear_allMixed_iff (allSplitVars m C) mem_allSplitVars cs r).mp hall
            obtain ⟨haux, _⟩ := (hcs_iff (fun v => r (.root v))).mp hcl
            have hroot : (fun v => r (.root v)) = targetVar := by
              funext v
              cases v with
              | bd j => exact hbd j
              | aux c s =>
                rw [haux c s]
                have hfeq : (fun j => r (.root (.bd j))) = b := funext hbd
                rw [hfeq]
            rw [hreq, hroot]
        · intro hnot
          rintro ⟨r, hbd, hall⟩
          obtain ⟨_, hcl⟩ := (compileLinear_allMixed_iff (allSplitVars m C) mem_allSplitVars cs r).mp hall
          obtain ⟨_, hRb'⟩ := (hcs_iff (fun v => r (.root v))).mp hcl
          have hfeq : (fun j => r (.root (.bd j))) = b := funext hbd
          rw [hfeq] at hRb'
          exact hnot hRb'

/-! ## Part 6. Canonical `Fin (k + m)` Carrier Reindexing Equivalence -/

private theorem nodup_filter_local {α : Type} (p : α → Bool) {xs : List α} (hnd : xs.Nodup) :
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

private def indexInList {α : Type} [DecidableEq α] (x : α) :
    (xs : List α) → (∃ a ∈ xs, a = x) → Fin xs.length
  | [], h => False.elim (by rcases h with ⟨_, hm, _⟩; exact nomatch hm)
  | y :: ys, h =>
    if hyx : y = x then ⟨0, Nat.zero_lt_succ _⟩
    else
      let sub := indexInList x ys (by
        rcases h with ⟨a, hm, rfl⟩
        rcases List.mem_cons.mp hm with rfl | htail
        · exact absurd rfl hyx
        · exact ⟨a, htail, rfl⟩)
      ⟨sub.val + 1, Nat.succ_lt_succ sub.isLt⟩

private theorem get_indexInList {α : Type} [DecidableEq α] (x : α) :
    ∀ (xs : List α) (h : ∃ a ∈ xs, a = x), xs.get (indexInList x xs h) = x
  | [], h => False.elim (by rcases h with ⟨_, hm, _⟩; exact nomatch hm)
  | y :: ys, h => by
    unfold indexInList
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [dif_neg hyx]
      exact get_indexInList x ys _

private theorem indexInList_get_of_nodup {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (i : Fin xs.length)
      (h : ∃ a ∈ xs, a = xs.get i), indexInList (xs.get i) xs h = i
  | [], _, i, _ => Fin.elim0 i
  | y :: ys, _hnd, ⟨0, _⟩, _ => by
    unfold indexInList
    simp
  | y :: ys, hnd, ⟨i + 1, hi⟩, h => by
    rw [List.nodup_cons] at hnd
    have hne : y ≠ (y :: ys).get ⟨i + 1, hi⟩ := by
      intro heq
      exact hnd.1 (heq ▸ List.get_mem ys ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
    unfold indexInList
    rw [dif_neg hne]
    exact Fin.ext (by
      dsimp only
      have ih := indexInList_get_of_nodup ys hnd.2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        ⟨ys.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩, List.get_mem ys _, rfl⟩
      exact congrArg (· + 1) (congrArg Fin.val ih))

private theorem get_append_left_local {α : Type} (xs ys : List α) (i : Nat)
    (hi : i < xs.length) (h : i < (xs ++ ys).length) :
    (xs ++ ys).get ⟨i, h⟩ = xs.get ⟨i, hi⟩ := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi) _

private theorem get_finRange_local (n i : Nat) (hi : i < (List.finRange n).length) :
    ((List.finRange n).get ⟨i, hi⟩).val = i := by
  simp [List.finRange]

/-- **Canonical `Fin (k + m)` Carrier Equivalence:**
    `LinearParsimoniousRealized R` (over any finite type `P` with duplicate-free exhaustive carrier
    `allPorts`) is equivalent to `LinearParsimoniousFin R` on `Fin (k + m)`. -/
theorem linearParsimoniousRealized_iff_fin {k : Nat} (R : (Fin k → Bool) → Prop) :
    LinearParsimoniousRealized R ↔ LinearParsimoniousFin R := by
  constructor
  · rintro ⟨P, instDec, allPorts, bd, rs, hnd, hallP, hinj, hsl, hreal⟩
    let bdList : List P := (List.finRange k).map bd
    let intPorts : List P := allPorts.filter fun p => !(bdList.contains p)
    let m := intPorts.length
    let vecP : List P := bdList ++ intPorts
    have hbd_nd : bdList.Nodup := nodup_map_inj hinj (List.nodup_finRange k)
    have hint_nd : intPorts.Nodup := nodup_filter_local _ hnd
    have hvec_nd : vecP.Nodup := by
      rw [List.nodup_append]
      refine ⟨hbd_nd, hint_nd, fun a ha b hb hab => ?_⟩
      subst hab
      obtain ⟨_, hnot⟩ := List.mem_filter.mp hb
      rw [List.contains_iff_mem.mpr ha] at hnot
      exact Bool.noConfusion hnot
    have hvec_mem : ∀ p : P, ∃ a ∈ vecP, a = p := by
      intro p
      refine ⟨p, ?_, rfl⟩
      by_cases hc : bdList.contains p = true
      · exact List.mem_append_left _ (List.contains_iff_mem.mp hc)
      · apply List.mem_append_right
        rw [List.mem_filter]
        refine ⟨hallP p, ?_⟩
        cases hcb : bdList.contains p with
        | false => rfl
        | true => exact absurd hcb hc
    have hvec_len : vecP.length = k + m := by
      simp [vecP, bdList, m]
    let fromP : P → Fin (k + m) := fun p =>
      let idx := indexInList p vecP (hvec_mem p)
      ⟨idx.val, hvec_len ▸ idx.isLt⟩
    let toP : Fin (k + m) → P := fun j =>
      vecP.get ⟨j.val, hvec_len.symm ▸ j.isLt⟩
    have hto_from : ∀ p : P, toP (fromP p) = p := fun p =>
      get_indexInList p vecP (hvec_mem p)
    have hfrom_to : ∀ j : Fin (k + m), fromP (toP j) = j := by
      intro j
      let j' : Fin vecP.length := ⟨j.val, hvec_len.symm ▸ j.isLt⟩
      have heq := indexInList_get_of_nodup vecP hvec_nd j' (hvec_mem (vecP.get j'))
      exact Fin.ext (by dsimp only [fromP, toP]; exact congrArg Fin.val heq)
    have hfrom_inj : Function.Injective fromP := by
      intro p₁ p₂ heq
      rw [← hto_from p₁, ← hto_from p₂, heq]
    have hbd_eq : ∀ i : Fin k, fromP (bd i) = ⟨i.val, by omega⟩ := by
      intro i
      have hto_i : toP ⟨i.val, by omega⟩ = bd i := by
        have hlt : i.val < bdList.length := by simp [bdList, i.isLt]
        dsimp only [toP, vecP]
        rw [get_append_left_local bdList intPorts i.val hlt _]
        simp only [bdList, List.get_eq_getElem, List.getElem_map]
        congr 1
        exact Fin.ext (get_finRange_local k i.val (by simp [i.isLt]))
      rw [← hto_i, hfrom_to]
    let rsFin : List (Report (Fin (k + m))) := rs.map (mapReport fromP)
    have hall_iff : ∀ rFin : Fin (k + m) → Bool,
        AllMixed rFin rsFin ↔ AllMixed (fun p => rFin (fromP p)) rs := by
      intro rFin
      constructor
      · intro h row hrow
        exact h (mapReport fromP row) (List.mem_map.mpr ⟨row, hrow, rfl⟩)
      · intro h rowFin hrowFin
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hrowFin
        exact h row hrow
    refine ⟨m, rsFin, strictlyLinear_map hfrom_inj hsl, fun b => ?_⟩
    constructor
    · intro hRb
      obtain ⟨r, ⟨hbd, hall⟩, huniq⟩ := (hreal b).1 hRb
      refine ⟨fun j => r (toP j), ⟨?_, ?_⟩, ?_⟩
      · intro i
        have hi : (⟨i.val, by omega⟩ : Fin (k + m)) = fromP (bd i) := (hbd_eq i).symm
        change r (toP ⟨i.val, by omega⟩) = b i
        rw [hi, hto_from, hbd i]
      · rw [hall_iff]
        have hcomp : (fun p => r (toP (fromP p))) = r := funext fun p => congrArg r (hto_from p)
        rwa [hcomp]
      · intro rFin hbdFin hallFin
        have hr_eq : (fun p => rFin (fromP p)) = r :=
          huniq (fun p => rFin (fromP p))
            (fun i => by change rFin (fromP (bd i)) = b i; rw [hbd_eq i]; exact hbdFin i)
            ((hall_iff rFin).mp hallFin)
        funext j
        have hj := congrFun hr_eq (toP j)
        rwa [hfrom_to] at hj
    · intro hnot ⟨rFin, hbdFin, hallFin⟩
      exact (hreal b).2 hnot
        ⟨fun p => rFin (fromP p),
          fun i => by change rFin (fromP (bd i)) = b i; rw [hbd_eq i]; exact hbdFin i,
          (hall_iff rFin).mp hallFin⟩
  · rintro ⟨m, rs, hsl, hreal⟩
    refine ⟨Fin (k + m), inferInstance, List.finRange (k + m),
      fun i => ⟨i.val, by omega⟩, rs, List.nodup_finRange _, List.mem_finRange,
      fun i j hij => Fin.ext (by injection hij), hsl, hreal⟩

theorem arbitrary_arity_linear_parsimonious_fin {k : Nat} (R : (Fin k → Bool) → Bool) :
    LinearParsimoniousFin (fun b => R b = true) ↔
      ∀ b : Fin k → Bool, R (fun i => !(b i)) = R b :=
  (linearParsimoniousRealized_iff_fin (fun b => R b = true)).symm.trans
    (arbitrary_arity_linear_parsimonious R)

end OmegaCodex.Computation.ParsimoniousPatchAlgebra
