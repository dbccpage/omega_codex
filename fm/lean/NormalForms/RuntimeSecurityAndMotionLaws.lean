import CochainHodgeAndFsp
import DerivationAndRuntimeContracts

/-!
# RuntimeSecurityAndMotionLaws — Runtime, Security, Motion, Sheaf & Exact-Rational LP Obligations

AuthorityEffect: None. `certified_implies_authorized: false`.

ANA-057 v0.8.0 slice 4. Discharges, against the contracts in
`atlas/ANA-057-NORMAL-FORMS/normal_forms/`:

- `obl.efnf.typed_commutation_square` (`nf.security.efnf`): single-step and
  multi-step trace commutation for a sound typed epistemic projection, with an
  explicit unsound projection as negative control, plus a non-tautological
  permission-masking derivation (`efnf_noninterference_derives_sound_projection`
  and `efnf_noninterference_multistep_commutation`).
- `obl.ascnf.sheaf_gluing_exactness` (`nf.ai.ascnf`, Bucket C — finite cover):
  a compatible family of local sections over a finite indexed cover glues to a
  unique global section; a nonzero pairwise overlap residual blocks gluing.
  Sections are functions on a finite index type; restrictions are evaluation
  on the patch, so the glued section is constructed, not restated.
- `obl.mssn.split_extension_retraction` (`nf.mssn.mssnf` §13.1): the
  chain-retraction shape `retract ∘ embed = id`, off-image characterization
  `mssn_off_image_iff_retract_fails`, and the genuine report-collapse
  obstruction `mssn_zero_cost_report_section_blocks_obstruction_resolution`
  (a zero-cost report section `embRep ∘ forget = id` forces `rep' a = rep' b`
  for any prior obstruction `(a, b)`, preventing resolution).
- `obl.mssn.rent_rule_diagonal_avoidance` (`nf.mssn.mssnf` §15, Bucket C —
  scoped to the §15 repair obligations): bounded stage-capacity accounting
  `G(n) = G(0) + ∑_{i<n} added i`, monotonicity of `G`, and a per-stage
  capacity bound. No general diagonal-avoidance theorem is stated; an
  explicit diagonal stage schedule is exhibited that escapes every fixed
  per-stage capacity bound, marking it outside the scope of the bound.
- `obl.mssn.syntactic_firewall_soundness` (`nf.mssn.mssnf` §14, Bucket C —
  grammar recognition plus semantic limits): a syntactic recognizer over the
  declared alphabet; accepted wires satisfy the declared grammar, wires with
  an undeclared terminal are refused, and a negative control exhibits one
  accepted wire with two distinct semantic interpretations.
- `obl.mssn.radical_void_container_refusal` (`nf.mssn.mssnf` §1): extension of
  `mssn_level_neg1_refuses_empty_string` from
  `DerivationAndRuntimeContracts` to arbitrary void containers — a container
  on an empty carrier carries zero distinctions, and the Level `-1` firewall
  refuses every wire presented at that level, including the encoding of any
  void container.
- `obl.henf.exterior_authority_soundness` (`nf.motion.horizon_emission`): an
  exterior transition is accepted only for an emitted packet or a declared
  finite lift; every route carries `AuthorityEffect = None` by type
  construction, so internal packets do not mint exterior authority.
- `obl.lrbnf.finite_locality_bound` (`nf.motion.locality_lrb`, Bucket C —
  finite graph-metric propagation): for a finite graph given by neighbour
  lists and a 1-hop local update rule, changing the initial state strictly
  outside hop-radius `t` from `v` leaves the state at `v` after `t` steps
  unchanged, by induction on `t`.
- `obl.zfnf.zero_float_optimality` (`nf.runtime.zfnf` §1, Bucket C — exact-
  rational weak duality plus zero-gap certificate): over `ExactRat` from
  `CochainHodgeAndFsp`, with vectors and matrices as lists (finite sums are
  list folds; no `Finset`/`Fin` sum infrastructure is used, since that is not
  available in Init-only Lean), weak duality `dot c x ≤ dot b y` for
  `A x ≤ b`, `x ≥ 0`, `Aᵀ y ≥ c`, `y ≥ 0`, and a zero gap certifies primal
  and dual optimality. This follows the obligation's stated convention
  (maximization primal, minimization dual); the `nf.runtime.zfnf` contract
  text records the dual convention (minimization primal), under which the
  same argument runs with the inequalities reversed. Strong duality and
  Farkas-type existence statements are out of scope and are not stated.

No Mathlib, no `sorry`, no `admit`, no custom `axiom`, no `native_decide`,
no `Classical.choice`. `ExactRat`, `AuthorityEffect` (`ContractAuthority`),
the MSSN level `-1` router and the `RouteMSSNF` routes are imported from
`CochainHodgeAndFsp` / `DerivationAndRuntimeContracts`, not redefined.
-/

set_option autoImplicit false

namespace NormalForms.RuntimeSecurityAndMotionLaws

open NormalForms.RelationalDecompositions
open NormalForms.CochainHodgeAndFsp
open NormalForms.DerivationAndRuntimeContracts


/-! ## 0. List membership helpers (from the imported `memB`/`memP` pair) -/

theorem memP_of_mem {α : Type} (a : α) (xs : List α) (h : a ∈ xs) :
    memP a xs := by
  induction xs with
  | nil => exact absurd h (by simp)
  | cons x xs ih =>
    cases h with
    | head => exact Or.inl rfl
    | tail _ hm => exact Or.inr (ih hm)

theorem mem_of_memP {α : Type} (a : α) (xs : List α) (h : memP a xs) :
    a ∈ xs := by
  induction xs with
  | nil => exact False.elim h
  | cons x xs ih =>
    cases h with
    | inl he => exact he ▸ List.Mem.head xs
    | inr hm => exact List.Mem.tail x (ih hm)

theorem memP_of_memB {α : Type} [DecidableEq α] (a : α) (xs : List α)
    (h : memB a xs = true) : a ∈ xs :=
  mem_of_memP a xs ((memB_eq_true_iff a xs).mp h)

theorem memB_of_memP {α : Type} [DecidableEq α] (a : α) (xs : List α)
    (h : a ∈ xs) : memB a xs = true :=
  (memB_eq_true_iff a xs).mpr (memP_of_mem a xs h)

/-! ## 1. EFNF typed commutation square (`obl.efnf.typed_commutation_square`) -/

/-- A typed epistemic projection family: `pi t` is the projection
`π_{U,t}` from world states to the represented view at time `t`, `step` is
the world transition `Δ`, and `projStep` is the projected transition `Δ_U`.
The sound-projection hypothesis is a field of the bundle only in the sense
that a caller supplies it per use; the theorems below take it as a named
hypothesis argument, not as a structure field. -/
structure TypedProjection (State View : Type) where
  pi : Nat → State → View
  step : State → State
  projStep : View → View

/-- The sound-projection hypothesis: one projected step after one world step
equals one world step after projection, at every time index. -/
def SoundProjection {State View : Type} (P : TypedProjection State View) : Prop :=
  ∀ t : Nat, ∀ s : State, P.pi (t + 1) (P.step s) = P.projStep (P.pi t s)

/-- Iterated world transition `Δ^k`. -/
def stepN {State : Type} (step : State → State) : Nat → State → State
  | 0, s => s
  | k + 1, s => step (stepN step k s)

/-- Iterated projected transition `Δ_U^k`. -/
def projStepN {View : Type} (projStep : View → View) : Nat → View → View
  | 0, v => v
  | k + 1, v => projStep (projStepN projStep k v)

/-- Single-step commutation: `π_{U,t+1} ∘ Δ = Δ_U ∘ π_{U,t}`. -/
theorem efnf_typed_commutation_square_single {State View : Type}
    (P : TypedProjection State View) (hsound : SoundProjection P)
    (t : Nat) (s : State) :
    P.pi (t + 1) (P.step s) = P.projStep (P.pi t s) :=
  hsound t s

/-- Multi-step trace commutation: `π_{U,t+k} ∘ Δ^k = Δ_U^k ∘ π_{U,t}`,
by induction on `k`. -/
theorem efnf_typed_commutation_square_multi {State View : Type}
    (P : TypedProjection State View) (hsound : SoundProjection P) :
    ∀ k t : Nat, ∀ s : State,
      P.pi (t + k) (stepN P.step k s) = projStepN P.projStep k (P.pi t s) := by
  intro k
  induction k with
  | zero =>
    intro t s
    simp [stepN, projStepN]
  | succ k ih =>
    intro t s
    have h1 : t + (k + 1) = (t + k) + 1 := by omega
    have h2 : stepN P.step (k + 1) s = P.step (stepN P.step k s) := rfl
    have h3 : projStepN P.projStep (k + 1) (P.pi t s)
        = P.projStep (projStepN P.projStep k (P.pi t s)) := rfl
    rw [h1, h2, h3, hsound (t + k) (stepN P.step k s), ih t s]

/-- Negative control: the constant-zero projection on `Nat` with successor
transitions is not sound — the single-step square fails at `t = 0`, `s = 0`,
and the multi-step square fails at `k = 1`. -/
def badProjection : TypedProjection Nat Nat where
  pi := fun _ _ => 0
  step := Nat.succ
  projStep := Nat.succ

theorem efnf_unsound_projection_square_fails :
    ¬ SoundProjection badProjection := by
  intro h
  have h0 := h 0 0
  simp [badProjection] at h0

theorem efnf_unsound_projection_multistep_fails :
    badProjection.pi (0 + 1) (stepN badProjection.step 1 0)
      ≠ projStepN badProjection.projStep 1 (badProjection.pi 0 0) := by
  decide

/-- Concrete permission-masked view: hides values at keys where `U k = false`. -/
def maskView {Key Val : Type} (U : Key → Bool) (s : Key → Val) : Key → Option Val :=
  fun k => if U k then some (s k) else none

/-- Non-interference: stepping two states with identical authorized views
    produces states with identical authorized views. -/
def NonInterfering {Key Val : Type} (U : Key → Bool)
    (step : (Key → Val) → Key → Val) : Prop :=
  ∀ s1 s2 : Key → Val, maskView U s1 = maskView U s2 →
    maskView U (step s1) = maskView U (step s2)

/-- Induced view transition constructed by filling unauthorized keys with a
    fixed baseline state `s0`, stepping, and re-masking. -/
def inducedProjStep {Key Val : Type} (U : Key → Bool) (s0 : Key → Val)
    (step : (Key → Val) → Key → Val) (v : Key → Option Val) : Key → Option Val :=
  maskView U (step (fun k => match v k with | some val => val | none => s0 k))

/-- Bundle a permission-masked projection using the induced view transition. -/
def maskedProjection {Key Val : Type} (U : Key → Bool) (s0 : Key → Val)
    (step : (Key → Val) → Key → Val) : TypedProjection (Key → Val) (Key → Option Val) where
  pi := fun _ => maskView U
  step := step
  projStep := inducedProjStep U s0 step

/-- Non-tautological derivation: `NonInterfering` derives `SoundProjection`
    for `maskedProjection` (rather than assuming it as a hypothesis). -/
theorem efnf_noninterference_derives_sound_projection {Key Val : Type}
    (U : Key → Bool) (s0 : Key → Val) (step : (Key → Val) → Key → Val)
    (hni : NonInterfering U step) :
    SoundProjection (maskedProjection U s0 step) := by
  intro _ s
  apply hni
  funext k
  dsimp only [maskedProjection, maskView]
  cases hUk : U k with
  | true => rfl
  | false => rfl

/-- Multi-step commutation derived directly from `NonInterfering`. -/
theorem efnf_noninterference_multistep_commutation {Key Val : Type}
    (U : Key → Bool) (s0 : Key → Val) (step : (Key → Val) → Key → Val)
    (hni : NonInterfering U step) (k t : Nat) (s : Key → Val) :
    maskView U (stepN step k s) =
      projStepN (inducedProjStep U s0 step) k (maskView U s) :=
  efnf_typed_commutation_square_multi (maskedProjection U s0 step)
    (efnf_noninterference_derives_sound_projection U s0 step hni) k t s

/-! ## 2. ASCNF sheaf gluing on a finite cover
(`obl.ascnf.sheaf_gluing_exactness`, Bucket C — finite cover) -/

/-- A finite indexed cover of an index type `U`: patches are indexed by
`Fin m`, `mem i u` records that point `u` lies in patch `i`, and `assign`
selects a patch for every point, with the coverage field recording that the
selected patch contains the point. -/
structure FiniteCover (U : Type) (m : Nat) where
  mem : Fin m → U → Prop
  assign : U → Fin m
  covers : ∀ u : U, mem (assign u) u

/-- A family of local sections: `local i` is a section over patch `i`,
modelled as a function on the whole index type; its restriction to patch
`i` is evaluation at points of patch `i`, and its restriction to the
overlap of patches `i` and `j` is evaluation at points of both. -/
def CompatibleFamily {U V : Type} {m : Nat} (C : FiniteCover U m)
    (loc : Fin m → U → V) : Prop :=
  ∀ i j : Fin m, ∀ u : U, C.mem i u → C.mem j u → loc i u = loc j u

/-- Pairwise overlap residual: `0` when the two local sections agree at `u`,
`1` when they differ. -/
def overlapResidual {U V : Type} {m : Nat} [DecidableEq V] (loc : Fin m → U → V)
    (i j : Fin m) (u : U) : Nat :=
  if loc i u = loc j u then 0 else 1

theorem overlapResidual_eq_zero_iff {U V : Type} {m : Nat} [DecidableEq V]
    (loc : Fin m → U → V) (i j : Fin m) (u : U) :
    overlapResidual loc i j u = 0 ↔ loc i u = loc j u := by
  unfold overlapResidual
  constructor
  · intro h
    by_cases he : loc i u = loc j u
    · exact he
    · rw [ite_eq_right he] at h
      exact absurd h (by decide)
  · intro h
    rw [ite_eq_left h]

/-- Compatibility is exactly the vanishing of every pairwise overlap
residual on every overlap point. -/
theorem compatible_iff_residuals_vanish {U V : Type} [DecidableEq V] {m : Nat}
    (C : FiniteCover U m) (loc : Fin m → U → V) :
    CompatibleFamily C loc ↔
      ∀ i j : Fin m, ∀ u : U, C.mem i u → C.mem j u →
        overlapResidual loc i j u = 0 := by
  constructor
  · intro h i j u hi hj
    exact (overlapResidual_eq_zero_iff loc i j u).mpr (h i j u hi hj)
  · intro h i j u hi hj
    exact (overlapResidual_eq_zero_iff loc i j u).mp (h i j u hi hj)

/-- The glued global section, constructed from the patch assignment:
at point `u`, take the value of the local section of the assigned patch. -/
def glueSection {U V : Type} {m : Nat} (C : FiniteCover U m)
    (loc : Fin m → U → V) : U → V :=
  fun u => loc (C.assign u) u

/-- Gluing: a compatible family glues to a unique global section whose
restriction to every patch is the local section of that patch. -/
theorem ascnf_sheaf_gluing_unique {U V : Type} {m : Nat}
    (C : FiniteCover U m) (loc : Fin m → U → V)
    (hcompat : CompatibleFamily C loc) :
    ∃ g : U → V, (∀ i : Fin m, ∀ u : U, C.mem i u → g u = loc i u)
      ∧ ∀ g' : U → V, (∀ i : Fin m, ∀ u : U, C.mem i u → g' u = loc i u)
        → g' = g := by
  refine ⟨glueSection C loc, ?_, ?_⟩
  · intro i u hi
    unfold glueSection
    exact hcompat (C.assign u) i u (C.covers u) hi
  · intro g hg
    funext u
    have h1 : g u = loc (C.assign u) u := hg (C.assign u) u (C.covers u)
    unfold glueSection
    exact h1

/-- A nonzero overlap residual blocks gluing: if two patches disagree at a
shared point, no global section restricts to both local sections. -/
theorem ascnf_nonzero_residual_blocks_gluing {U V : Type} {m : Nat}
    (C : FiniteCover U m) (loc : Fin m → U → V)
    (i j : Fin m) (u : U) (hi : C.mem i u) (hj : C.mem j u)
    (hne : loc i u ≠ loc j u) :
    ¬ ∃ g : U → V, (∀ u' : U, C.mem i u' → g u' = loc i u')
        ∧ (∀ u' : U, C.mem j u' → g u' = loc j u') := by
  rintro ⟨g, hgi, hgj⟩
  exact hne ((hgi u hi).symm.trans (hgj u hj))

theorem ascnf_residual_one_blocks_gluing {U V : Type} [DecidableEq V] {m : Nat}
    (C : FiniteCover U m) (loc : Fin m → U → V)
    (i j : Fin m) (u : U) (hi : C.mem i u) (hj : C.mem j u)
    (hres : overlapResidual loc i j u = 1) :
    ¬ ∃ g : U → V, (∀ u' : U, C.mem i u' → g u' = loc i u')
        ∧ (∀ u' : U, C.mem j u' → g u' = loc j u') := by
  have hne : loc i u ≠ loc j u := by
    intro he
    rw [(overlapResidual_eq_zero_iff loc i j u).mpr he] at hres
    exact absurd hres (by decide)
  exact ascnf_nonzero_residual_blocks_gluing C loc i j u hi hj hne

/-! ## 3. MSSN split extension retraction
(`obl.mssn.split_extension_retraction`, §13.1) -/

/-- A split extension in the §13.1 chain-retraction shape: an embedding
`embed` (the language inclusion `ℓ_N`) and a retraction `retract` (the
restriction `r_N`) with `retract ∘ embed = id`. -/
structure SplitExtension (A B : Type) where
  embed : A → B
  retract : B → A
  retract_embed : ∀ a : A, retract (embed a) = a

/-- `ForgetEmbedCompat`: a forgetful map `forget : B → A` composed with the
embedding is the identity on `A`. -/
def ForgetEmbedCompat {A B : Type} (E : SplitExtension A B)
    (forget : B → A) : Prop :=
  ∀ a : A, forget (E.embed a) = a

/-- The retraction itself is a forgetful map satisfying
`ForgetEmbedCompat`. -/
theorem forgetEmbedCompat_of_retract {A B : Type} (E : SplitExtension A B) :
    ForgetEmbedCompat E E.retract :=
  E.retract_embed

/-- The embedding of a split extension is injective. -/
theorem split_embed_injective {A B : Type} (E : SplitExtension A B) :
    ∀ a₁ a₂ : A, E.embed a₁ = E.embed a₂ → a₁ = a₂ := by
  intro a₁ a₂ h
  have h1 := E.retract_embed a₁
  have h2 := E.retract_embed a₂
  rw [← h1, ← h2, h]

/-- Global zero-cost condition: forgetting and then re-embedding loses
nothing at any point of the extension carrier `B`, not only on the
embedded image. -/
def ZeroCostForgetEmbed {A B : Type} (E : SplitExtension A B)
    (forget : B → A) : Prop :=
  ∀ b : B, E.embed (forget b) = b

/-- An element `b` lies outside the embedded image iff the retraction
    section fails to recover it. -/
theorem mssn_off_image_iff_retract_fails {A B : Type}
    (E : SplitExtension A B) (b : B) :
    (∀ a : A, E.embed a ≠ b) ↔ E.embed (E.retract b) ≠ b := by
  constructor
  · intro h; exact h (E.retract b)
  · intro hne a heq
    apply hne
    rw [← heq, E.retract_embed a]

/-- Report-collapse obstruction: if a lift `forget : R' → R` preserves prior
    reports (`forget (rep' x) = rep x`) and admits a zero-cost report section
    `embRep : R → R'` recovering every lifted report (`embRep (forget r') = r'`),
    then no prior obstruction `(a, b)` with `rep a = rep b` and `need a ≠ need b`
    can be resolved by `rep'`: `rep' a = rep' b` is forced. -/
theorem mssn_zero_cost_report_section_blocks_obstruction_resolution
    {X R R' Y : Type}
    (rep : X → R) (rep' : X → R') (need : X → Y)
    (forget : R' → R) (embRep : R → R')
    (hForgetRep : ∀ x : X, forget (rep' x) = rep x)
    (hSec : ∀ r' : R', embRep (forget r') = r')
    {a b : X} (hCol : rep a = rep b) (_hDiff : need a ≠ need b) :
    rep' a = rep' b := by
  calc rep' a
      = embRep (forget (rep' a)) := (hSec (rep' a)).symm
    _ = embRep (rep a) := congrArg embRep (hForgetRep a)
    _ = embRep (rep b) := congrArg embRep hCol
    _ = embRep (forget (rep' b)) := congrArg embRep (hForgetRep b).symm
    _ = rep' b := hSec (rep' b)

/-- §13.1 chain-retraction obstruction: under a global zero-cost
forget/embed round trip, every point of `B` lies in the embedded image. -/
theorem mssn_zero_cost_blocks_outside_image_obstruction {A B : Type}
    (E : SplitExtension A B) (forget : B → A)
    (hzero : ZeroCostForgetEmbed E forget) :
    ¬ ∃ b : B, ∀ a : A, E.embed a ≠ b := by
  rintro ⟨b, hb⟩
  exact hb (forget b) (hzero b)

/-- The positive content of the same statement: global zero-cost
forget/embed makes the embedding surjective. -/
theorem mssn_zero_cost_embed_surjective {A B : Type}
    (E : SplitExtension A B) (forget : B → A)
    (hzero : ZeroCostForgetEmbed E forget) :
    ∀ b : B, ∃ a : A, E.embed a = b :=
  fun b => ⟨forget b, hzero b⟩

/-! ## 4. MSSN rent rule accounting
(`obl.mssn.rent_rule_diagonal_avoidance`, §15, Bucket C — scoped) -/

/-- Fresh-symbol accounting: `stageSum added n = ∑_{i<n} added i`, defined
by recursion on the stage count. -/
def stageSum (added : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => stageSum added n + added n

/-- Stage growth: `growthFrom g0 added n = G(n)` with `G(0) = g0` and
`G(n+1) = G(n) + added n`. -/
def growthFrom (g0 : Nat) (added : Nat → Nat) : Nat → Nat
  | 0 => g0
  | n + 1 => growthFrom g0 added n + added n

/-- The accounting identity `G(n) = G(0) + ∑_{i<n} added i`. -/
theorem mssn_rent_rule_accounting (g0 : Nat) (added : Nat → Nat) :
    ∀ n : Nat, growthFrom g0 added n = g0 + stageSum added n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show growthFrom g0 added n + added n = g0 + (stageSum added n + added n)
    rw [ih]
    omega

/-- The recursive stage sum is the `List.sum` of the additions over
`List.range n`. -/
theorem stageSum_eq_list_sum (added : Nat → Nat) :
    ∀ n : Nat, stageSum added n = ((List.range n).map added).sum := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ← ih]
    rfl

/-- Rent-rule monotonicity: growth never decreases from one stage to the
next, and is monotone in the stage count. -/
theorem mssn_rent_rule_monotone_step (g0 : Nat) (added : Nat → Nat) (n : Nat) :
    growthFrom g0 added n ≤ growthFrom g0 added (n + 1) := by
  show growthFrom g0 added n ≤ growthFrom g0 added n + added n
  exact Nat.le_add_right _ _

theorem mssn_rent_rule_monotone (g0 : Nat) (added : Nat → Nat) :
    ∀ k n : Nat, growthFrom g0 added n ≤ growthFrom g0 added (n + k) := by
  intro k
  induction k with
  | zero => intro n; exact Nat.le_refl _
  | succ k ih =>
    intro n
    have h1 : growthFrom g0 added (n + (k + 1))
        = growthFrom g0 added (n + k) + added (n + k) := by
      have : n + (k + 1) = (n + k) + 1 := by omega
      rw [this]
      rfl
    rw [h1]
    exact Nat.le_trans (ih n) (Nat.le_add_right _ _)

/-- Bounded stage capacity: if every stage adds at most `B` fresh symbols,
then `G(n) ≤ G(0) + n * B`. -/
theorem mssn_rent_rule_capacity_bound (g0 B : Nat) (added : Nat → Nat)
    (hcap : ∀ i : Nat, added i ≤ B) :
    ∀ n : Nat, growthFrom g0 added n ≤ g0 + n * B := by
  intro n
  induction n with
  | zero =>
    show g0 ≤ g0 + 0 * B
    rw [Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  | succ n ih =>
    have h1 : growthFrom g0 added (n + 1)
        = growthFrom g0 added n + added n := rfl
    have key := Nat.add_le_add ih (hcap n)
    have e : (n + 1) * B = n * B + B := Nat.succ_mul n B
    rw [h1]
    omega

/-- Negative control, marking the scope boundary: the diagonal stage
schedule `addedDiag n = n + 1` escapes every fixed per-stage capacity
bound. The capacity theorem above therefore does not apply to it, and no
general diagonal-avoidance statement is claimed here. -/
def addedDiag (n : Nat) : Nat := n + 1

theorem mssn_diagonal_schedule_escapes_capacity :
    ¬ ∃ B : Nat, ∀ n : Nat, addedDiag n ≤ B := by
  rintro ⟨B, hB⟩
  have h := hB B
  unfold addedDiag at h
  omega

/-! ## 5. MSSN syntactic firewall
(`obl.mssn.syntactic_firewall_soundness`, §14, Bucket C — scoped) -/

/-- The declared syntactic grammar for a wire over a declared alphabet:
nonempty, every glyph in the declared alphabet, and length within the
declared budget of `65536`. -/
def WireGrammar (alphabet : List Char) (w : List Char) : Prop :=
  w ≠ [] ∧ (∀ c : Char, c ∈ w → c ∈ alphabet) ∧ w.length ≤ 65536

/-- Recursive syntactic recognizer over the declared alphabet. -/
def recognizeFrom (alphabet : List Char) : List Char → Bool
  | [] => true
  | c :: cs => memB c alphabet && recognizeFrom alphabet cs

/-- The firewall gate: a wire is recognized when it is nonempty, every
glyph passes `recognizeFrom`, and the length budget holds. -/
def recognizeWire (alphabet : List Char) (w : List Char) : Bool :=
  (!w.isEmpty) && recognizeFrom alphabet w && decide (w.length ≤ 65536)

def routeWire (alphabet : List Char) (w : List Char) : RouteMSSNF :=
  if recognizeWire alphabet w then RouteMSSNF.AcceptMSSN
  else RouteMSSNF.RejectParseFailure

theorem recognizeFrom_eq_true_iff (alphabet : List Char) :
    ∀ w : List Char, recognizeFrom alphabet w = true ↔
      ∀ c : Char, c ∈ w → memB c alphabet = true := by
  intro w
  induction w with
  | nil =>
    constructor
    · intro _ c hc
      exact absurd hc (by simp)
    · intro _
      rfl
  | cons c cs ih =>
    constructor
    · intro h x hx
      have h1 : memB c alphabet = true ∧ recognizeFrom alphabet cs = true := by
        unfold recognizeFrom at h
        exact Bool.and_eq_true_iff.mp h
      cases hx with
      | head => exact h1.1
      | tail _ hmem => exact ih.mp h1.2 x hmem
    · intro h
      have h1 : memB c alphabet = true := h c (by simp)
      have h2 : recognizeFrom alphabet cs = true :=
        ih.mpr (fun x hx => h x (List.Mem.tail c hx))
      unfold recognizeFrom
      rw [h1, h2]
      rfl

/-- Firewall soundness, recognition half: every recognized wire satisfies
the declared syntactic grammar. -/
theorem mssn_firewall_recognized_satisfies_grammar (alphabet : List Char)
    (w : List Char) (h : recognizeWire alphabet w = true) :
    WireGrammar alphabet w := by
  unfold recognizeWire at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hempty, hrec⟩, hlen⟩ := h
  have hne : w ≠ [] := by
    intro hw
    rw [hw] at hempty
    simp at hempty
  refine ⟨hne, ?_, hlen⟩
  intro c hc
  have hmem : memB c alphabet = true :=
    (recognizeFrom_eq_true_iff alphabet w).mp hrec c hc
  exact memP_of_memB c alphabet hmem

/-- Firewall soundness, refusal half: a wire containing an undeclared
terminal is not recognized and is routed to `RejectParseFailure`. -/
theorem mssn_firewall_refuses_undeclared_terminal (alphabet : List Char)
    (w : List Char) (c : Char) (hcw : c ∈ w) (hc : c ∉ alphabet) :
    routeWire alphabet w = RouteMSSNF.RejectParseFailure := by
  have hmem : memB c alphabet = false := by
    cases hb : memB c alphabet with
    | false => rfl
    | true => exact absurd (memP_of_memB c alphabet hb) hc
  have hrec : recognizeFrom alphabet w = false := by
    induction w with
    | nil => exact absurd hcw (by simp)
    | cons x xs ih =>
      cases hcw with
      | head =>
        unfold recognizeFrom
        rw [hmem]
        rfl
      | tail _ hmem' =>
        unfold recognizeFrom
        cases hb : memB x alphabet with
        | false => rfl
        | true =>
          rw [ih hmem']
          rfl
  have hwire : recognizeWire alphabet w = false := by
    unfold recognizeWire
    rw [hrec]
    simp
  unfold routeWire
  rw [hwire]
  exact ite_eq_right (by decide)

/-- Two semantic interpretations of wires of the shape `d > d`: the
standard reading compares the digit values in the written order; the
reversed reading compares them in the opposite order. -/
def interpStandard : List Char → Bool
  | [a, '>', b] => decide ((a.toNat - '0'.toNat) > (b.toNat - '0'.toNat))
  | _ => false

def interpReversed : List Char → Bool
  | [a, '>', b] => decide ((a.toNat - '0'.toNat) < (b.toNat - '0'.toNat))
  | _ => false

/-- Negative control for the semantic limit of the firewall: the wire
`1 > 2` is recognized by the firewall over the 38-glyph alphabet, yet its
two interpretations disagree. Syntactic recognition therefore does not
fix a semantic interpretation. -/
theorem mssn_firewall_semantic_limit_negative_control :
    recognizeWire tbnfAlphabet ['1', '>', '2'] = true
      ∧ interpStandard ['1', '>', '2'] = false
      ∧ interpReversed ['1', '>', '2'] = true := by
  refine ⟨?_, rfl, rfl⟩
  unfold recognizeWire recognizeFrom tbnfAlphabet
  rfl

/-! ## 6. MSSN radical void container refusal
(`obl.mssn.radical_void_container_refusal`, §1) -/

/-- A void container: a carrier list together with the recorded fact that
the carrier is empty. -/
structure VoidContainer (α : Type) where
  elems : List α
  isEmpty : elems = []

/-- The pairwise distinctions carried by a container: ordered pairs of
carrier elements. -/
def containerDistinctions {α : Type} (c : VoidContainer α) : List (α × α) :=
  c.elems.flatMap (fun x => c.elems.map (fun y => (x, y)))

/-- A void container carries no elements. -/
theorem void_container_no_elements {α : Type} (c : VoidContainer α) :
    ∀ x : α, x ∉ c.elems := by
  intro x hx
  rw [c.isEmpty] at hx
  exact absurd hx (by simp)

/-- A void container carries zero distinctions. -/
theorem void_container_zero_distinctions {α : Type} (c : VoidContainer α) :
    containerDistinctions c = [] ∧ (containerDistinctions c).length = 0 := by
  unfold containerDistinctions
  rw [c.isEmpty]
  exact ⟨rfl, rfl⟩

/-- The Level `-1` firewall refuses every wire presented at that level,
for arbitrary wire content, node count, depth, and retraction flag. This
extends `mssn_level_neg1_refuses_empty_string` from the single empty
string to all presented wires. -/
theorem mssn_level_neg1_refuses_every_wire (cs : List Char)
    (nodes depth : Nat) (retractionOk : Bool) :
    routeMSSNFChars (-1) (some cs) nodes depth retractionOk
      = RouteMSSNF.RejectSmuggledContainer := by
  unfold routeMSSNFChars
  rw [ite_eq_left rfl]

/-- Every void container, presented at Level `-1` under any encoding of its
(empty) carrier as a wire, is refused by the firewall. -/
theorem mssn_level_neg1_refuses_void_container {α : Type}
    (c : VoidContainer α) (encode : α → List Char)
    (nodes depth : Nat) (retractionOk : Bool) :
    routeMSSNFChars (-1) (some (c.elems.flatMap encode)) nodes depth retractionOk
      = RouteMSSNF.RejectSmuggledContainer :=
  mssn_level_neg1_refuses_every_wire _ nodes depth retractionOk

/-! ## 7. HENF exterior authority soundness
(`obl.henf.exterior_authority_soundness`) -/

inductive ExteriorRoute where
  | AcceptPacket
  | AcceptDeclaredLift
  | RefuseExterior
  deriving DecidableEq, Repr

/-- An exterior gate: the emitted packets and the declared finite lifts.
Acceptance is membership in one of these two lists; there is no other
acceptance path. -/
structure ExteriorGate (Packet Lift : Type) [DecidableEq Packet] [DecidableEq Lift] where
  emitted : List Packet
  declaredLifts : List Lift

def routePacket {Packet Lift : Type} [DecidableEq Packet] [DecidableEq Lift]
    (g : ExteriorGate Packet Lift) (p : Packet) : ExteriorRoute :=
  if memB p g.emitted then ExteriorRoute.AcceptPacket
  else ExteriorRoute.RefuseExterior

def routeLift {Packet Lift : Type} [DecidableEq Packet] [DecidableEq Lift]
    (g : ExteriorGate Packet Lift) (l : Lift) : ExteriorRoute :=
  if memB l g.declaredLifts then ExteriorRoute.AcceptDeclaredLift
  else ExteriorRoute.RefuseExterior

/-- No transition outside the emitted packets is accepted as a packet
transition: acceptance of `p` holds exactly when `p` was emitted. -/
theorem henf_packet_acceptance_iff_emitted {Packet Lift : Type}
    [DecidableEq Packet] [DecidableEq Lift]
    (g : ExteriorGate Packet Lift) (p : Packet) :
    routePacket g p = ExteriorRoute.AcceptPacket ↔ p ∈ g.emitted := by
  unfold routePacket
  constructor
  · intro h
    by_cases hm : memB p g.emitted = true
    · exact memP_of_memB p g.emitted hm
    · have hf : memB p g.emitted = false := by
        cases hb : memB p g.emitted with
        | true => exact absurd hb hm
        | false => rfl
      rw [ite_eq_right (show ¬(memB p g.emitted = true) by rw [hf]; decide)] at h
      exact absurd h (by decide)
  · intro h
    rw [ite_eq_left (memB_of_memP p g.emitted h)]

/-- No transition outside the declared finite lifts is accepted as a lift
transition: acceptance of `l` holds exactly when `l` was declared. -/
theorem henf_lift_acceptance_iff_declared {Packet Lift : Type}
    [DecidableEq Packet] [DecidableEq Lift]
    (g : ExteriorGate Packet Lift) (l : Lift) :
    routeLift g l = ExteriorRoute.AcceptDeclaredLift ↔ l ∈ g.declaredLifts := by
  unfold routeLift
  constructor
  · intro h
    by_cases hm : memB l g.declaredLifts = true
    · exact memP_of_memB l g.declaredLifts hm
    · have hf : memB l g.declaredLifts = false := by
        cases hb : memB l g.declaredLifts with
        | true => exact absurd hb hm
        | false => rfl
      rw [ite_eq_right (show ¬(memB l g.declaredLifts = true) by rw [hf]; decide)] at h
      exact absurd h (by decide)
  · intro h
    rw [ite_eq_left (memB_of_memP l g.declaredLifts h)]

/-- The authority carried by any exterior route is `None`: the route type
is mapped to `ContractAuthority` by the constant `None` map, and the
contract authority firewall from `DerivationAndRuntimeContracts` records
the same for every contract meta record. Internal packets therefore do
not mint exterior authority. -/
def exteriorAuthorityOf : ExteriorRoute → ContractAuthority :=
  fun _ => ContractAuthority.None

theorem henf_no_exterior_authority_minted (r : ExteriorRoute) :
    exteriorAuthorityOf r = ContractAuthority.None := rfl

theorem henf_accepted_packet_authority_none {Packet Lift : Type}
    [DecidableEq Packet] [DecidableEq Lift]
    (g : ExteriorGate Packet Lift) (p : Packet)
    (_h : routePacket g p = ExteriorRoute.AcceptPacket) :
    exteriorAuthorityOf (routePacket g p) = ContractAuthority.None := rfl

theorem henf_contract_meta_authority_none (m : ContractMeta) :
    m.authorityEffect = ContractAuthority.None :=
  authority_firewall m

/-! ## 8. LRBNF finite locality bound
(`obl.lrbnf.finite_locality_bound`, Bucket C — finite graph-metric) -/

/-- Hop-radius predicate on a finite graph given by neighbour lists:
`Near neighbours t v u` holds when `u` is reachable from `v` in at most
`t` hops. -/
def Near {V : Type} (neighbours : V → List V) : Nat → V → V → Prop
  | 0, v, u => u = v
  | t + 1, v, u => Near neighbours t v u
      ∨ ∃ w : V, w ∈ neighbours v ∧ Near neighbours t w u

/-- Iteration of a one-step update rule. -/
def iterSteps {V S : Type} (F : (V → S) → V → S) : Nat → (V → S) → V → S
  | 0, s => s
  | t + 1, s => F (iterSteps F t s)

/-- The defining property of a 1-hop local update rule: the new value at
`v` depends only on the current values at the neighbours of `v`. -/
def LocalRule {V S : Type} (neighbours : V → List V)
    (F : (V → S) → V → S) : Prop :=
  ∀ s₁ s₂ : V → S, ∀ v : V,
    (∀ u : V, u ∈ neighbours v → s₁ u = s₂ u) → F s₁ v = F s₂ v

/-- Finite locality bound: if two initial states agree on the hop-radius
`t` ball around `v`, then after `t` steps of a 1-hop local rule the
states at `v` agree. Equivalently, modifying the initial state strictly
outside hop-radius `t` from `v` leaves the state at `v` after `t` steps
identical. Proof by induction on `t`. -/
theorem lrbnf_finite_locality_bound {V S : Type} (neighbours : V → List V)
    (F : (V → S) → V → S) (hlocal : LocalRule neighbours F) :
    ∀ t : Nat, ∀ s₁ s₂ : V → S, ∀ v : V,
      (∀ u : V, Near neighbours t v u → s₁ u = s₂ u) →
      iterSteps F t s₁ v = iterSteps F t s₂ v := by
  intro t
  induction t with
  | zero =>
    intro s₁ s₂ v h
    exact h v rfl
  | succ t ih =>
    intro s₁ s₂ v h
    have hstep : iterSteps F (t + 1) s₁ v = F (iterSteps F t s₁) v := rfl
    have hstep' : iterSteps F (t + 1) s₂ v = F (iterSteps F t s₂) v := rfl
    rw [hstep, hstep']
    apply hlocal
    intro u hu
    apply ih
    intro w hw
    exact h w (Or.inr ⟨u, hu, hw⟩)

/-! ## 9. ZFNF exact-rational LP duality
(`obl.zfnf.zero_float_optimality`, Bucket C — weak duality + zero gap)

Representation choice: vectors are `List ExactRat` and matrices are
`List (List ExactRat)` (row lists). Finite sums are list folds through
`erDot`; no `Finset`/`Fin` sum infrastructure is used, since it is not
available in Init-only Lean. Equalities between `ExactRat` expressions are
stated with `ExactRat.equiv` (cross-multiplied equality), because `add` and
`erMul` are associative and distributive up to `equiv`, not on the nose.
-/

/-- Multiplication of exact rationals, as a local operation on the imported
`ExactRat` type (the imported module supplies `add`, `neg`, `sub`, `le`,
and `equiv`, but no multiplication). -/
def erMul (p q : ExactRat) : ExactRat :=
  ⟨p.num * q.num, p.den * q.den, Nat.mul_pos p.denPos q.denPos⟩

/-- Nonnegativity of an exact rational. -/
def erNonneg (p : ExactRat) : Prop :=
  ExactRat.le ExactRat.zero p

private theorem ofNatOne : Int.ofNat 1 = 1 := rfl

private theorem ofNatMul (m n : Nat) :
    Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl

private theorem denNonneg (p : ExactRat) : (0 : Int) ≤ Int.ofNat p.den :=
  Int.natCast_nonneg p.den

private theorem denPos (p : ExactRat) : (0 : Int) < Int.ofNat p.den :=
  Int.natCast_pos.mpr p.denPos

theorem erLe_refl (p : ExactRat) : ExactRat.le p p :=
  Int.le_refl _

theorem erEquiv_le {p q : ExactRat} (h : ExactRat.equiv p q) :
    ExactRat.le p q := by
  unfold ExactRat.equiv at h
  unfold ExactRat.le
  omega

theorem erEquiv_of_le_of_le {p q : ExactRat}
    (h1 : ExactRat.le p q) (h2 : ExactRat.le q p) : ExactRat.equiv p q :=
  Int.le_antisymm h1 h2

/-- Transport of `≤` across an `equiv` on the left argument. -/
theorem erLe_of_equiv_left {p p' q : ExactRat}
    (he : ExactRat.equiv p p') (h : ExactRat.le p q) : ExactRat.le p' q := by
  unfold ExactRat.equiv at he
  unfold ExactRat.le at h ⊢
  have hmul := Int.mul_le_mul_of_nonneg_right h (denNonneg p')
  have e1 : (p.num * Int.ofNat q.den) * Int.ofNat p'.den
      = (p'.num * Int.ofNat q.den) * Int.ofNat p.den := by
    calc (p.num * Int.ofNat q.den) * Int.ofNat p'.den
        = (p.num * Int.ofNat p'.den) * Int.ofNat q.den := by ac_rfl
      _ = (p'.num * Int.ofNat p.den) * Int.ofNat q.den := by rw [he]
      _ = (p'.num * Int.ofNat q.den) * Int.ofNat p.den := by ac_rfl
  have e2 : (q.num * Int.ofNat p.den) * Int.ofNat p'.den
      = (q.num * Int.ofNat p'.den) * Int.ofNat p.den := by ac_rfl
  rw [e1, e2] at hmul
  exact Int.le_of_mul_le_mul_right hmul (denPos p)

/-- Transport of `≤` across an `equiv` on the right argument. -/
theorem erLe_of_equiv_right {p q q' : ExactRat}
    (he : ExactRat.equiv q q') (h : ExactRat.le p q) : ExactRat.le p q' := by
  unfold ExactRat.equiv at he
  unfold ExactRat.le at h ⊢
  have hmul := Int.mul_le_mul_of_nonneg_right h (denNonneg q')
  have e1 : (p.num * Int.ofNat q.den) * Int.ofNat q'.den
      = (p.num * Int.ofNat q'.den) * Int.ofNat q.den := by ac_rfl
  have e2 : (q.num * Int.ofNat p.den) * Int.ofNat q'.den
      = (q'.num * Int.ofNat p.den) * Int.ofNat q.den := by
    calc (q.num * Int.ofNat p.den) * Int.ofNat q'.den
        = (q.num * Int.ofNat q'.den) * Int.ofNat p.den := by ac_rfl
      _ = (q'.num * Int.ofNat q.den) * Int.ofNat p.den := by rw [he]
      _ = (q'.num * Int.ofNat p.den) * Int.ofNat q.den := by ac_rfl
  rw [e1, e2] at hmul
  exact Int.le_of_mul_le_mul_right hmul (denPos q)

/-- Transitivity of the exact-rational order. -/
theorem erLe_trans {p q r : ExactRat}
    (h1 : ExactRat.le p q) (h2 : ExactRat.le q r) : ExactRat.le p r := by
  unfold ExactRat.le at h1 h2 ⊢
  have hm1 := Int.mul_le_mul_of_nonneg_right h1 (denNonneg r)
  have hm2 := Int.mul_le_mul_of_nonneg_right h2 (denNonneg p)
  have e1 : (p.num * Int.ofNat q.den) * Int.ofNat r.den
      = (p.num * Int.ofNat r.den) * Int.ofNat q.den := by ac_rfl
  have e2 : (q.num * Int.ofNat p.den) * Int.ofNat r.den
      = (q.num * Int.ofNat r.den) * Int.ofNat p.den := by ac_rfl
  have e4 : (r.num * Int.ofNat q.den) * Int.ofNat p.den
      = (r.num * Int.ofNat p.den) * Int.ofNat q.den := by ac_rfl
  rw [e1, e2] at hm1
  rw [e4] at hm2
  have hchain : (p.num * Int.ofNat r.den) * Int.ofNat q.den
      ≤ (r.num * Int.ofNat p.den) * Int.ofNat q.den :=
    Int.le_trans hm1 hm2
  exact Int.le_of_mul_le_mul_right hchain (denPos q)

/-- `add` is monotone in both arguments for the exact-rational order. -/
theorem erAdd_le_add {a b c d : ExactRat}
    (hab : ExactRat.le a b) (hcd : ExactRat.le c d) :
    ExactRat.le (ExactRat.add a c) (ExactRat.add b d) := by
  unfold ExactRat.le at hab hcd ⊢
  unfold ExactRat.add
  have t1 : (a.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat d.den)
      ≤ (b.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat d.den) :=
    Int.mul_le_mul_of_nonneg_right hab
      (Int.mul_nonneg (denNonneg c) (denNonneg d))
  have t2 : (c.num * Int.ofNat d.den) * (Int.ofNat a.den * Int.ofNat b.den)
      ≤ (d.num * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den) :=
    Int.mul_le_mul_of_nonneg_right hcd
      (Int.mul_nonneg (denNonneg a) (denNonneg b))
  have eL : (a.num * Int.ofNat c.den + c.num * Int.ofNat a.den)
        * Int.ofNat (b.den * d.den)
      = (a.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat d.den)
        + (c.num * Int.ofNat d.den) * (Int.ofNat a.den * Int.ofNat b.den) := by
    simp only [ofNatMul, Int.add_mul]
    ac_rfl
  have eR : (b.num * Int.ofNat d.den + d.num * Int.ofNat b.den)
        * Int.ofNat (a.den * c.den)
      = (b.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat d.den)
        + (d.num * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den) := by
    simp only [ofNatMul, Int.add_mul]
    ac_rfl
  rw [eL, eR]
  exact Int.add_le_add t1 t2

theorem erNonneg_num {p : ExactRat} (h : erNonneg p) : 0 ≤ p.num := by
  unfold erNonneg ExactRat.le ExactRat.zero at h
  simpa using h

/-- Multiplication by a nonnegative exact rational on the left is monotone. -/
theorem erMul_le_mul_of_nonneg_left {c a b : ExactRat}
    (hc : erNonneg c) (hab : ExactRat.le a b) :
    ExactRat.le (erMul c a) (erMul c b) := by
  unfold ExactRat.le at hab ⊢
  unfold erMul
  show (c.num * a.num) * Int.ofNat (c.den * b.den)
    ≤ (c.num * b.num) * Int.ofNat (c.den * a.den)
  have t : (a.num * Int.ofNat b.den) * (c.num * Int.ofNat c.den)
      ≤ (b.num * Int.ofNat a.den) * (c.num * Int.ofNat c.den) :=
    Int.mul_le_mul_of_nonneg_right hab
      (Int.mul_nonneg (erNonneg_num hc) (denNonneg c))
  have eL : (c.num * a.num) * Int.ofNat (c.den * b.den)
      = (a.num * Int.ofNat b.den) * (c.num * Int.ofNat c.den) := by
    simp only [ofNatMul]
    ac_rfl
  have eR : (c.num * b.num) * Int.ofNat (c.den * a.den)
      = (b.num * Int.ofNat a.den) * (c.num * Int.ofNat c.den) := by
    simp only [ofNatMul]
    ac_rfl
  rw [eL, eR]
  exact t

/-- Multiplication by a nonnegative exact rational on the right is monotone. -/
theorem erMul_le_mul_of_nonneg_right {c a b : ExactRat}
    (hc : erNonneg c) (hab : ExactRat.le a b) :
    ExactRat.le (erMul a c) (erMul b c) := by
  unfold ExactRat.le at hab ⊢
  unfold erMul
  show (a.num * c.num) * Int.ofNat (b.den * c.den)
    ≤ (b.num * c.num) * Int.ofNat (a.den * c.den)
  have t : (a.num * Int.ofNat b.den) * (Int.ofNat c.den * c.num)
      ≤ (b.num * Int.ofNat a.den) * (Int.ofNat c.den * c.num) :=
    Int.mul_le_mul_of_nonneg_right hab
      (Int.mul_nonneg (denNonneg c) (erNonneg_num hc))
  have eL : (a.num * c.num) * Int.ofNat (b.den * c.den)
      = (a.num * Int.ofNat b.den) * (Int.ofNat c.den * c.num) := by
    simp only [ofNatMul]
    ac_rfl
  have eR : (b.num * c.num) * Int.ofNat (a.den * c.den)
      = (b.num * Int.ofNat a.den) * (Int.ofNat c.den * c.num) := by
    simp only [ofNatMul]
    ac_rfl
  rw [eL, eR]
  exact t

/-- Identity lemmas for `add`/`erMul`, stated with `ExactRat.equiv`. -/
theorem erAdd_comm_equiv (a b : ExactRat) :
    ExactRat.equiv (ExactRat.add a b) (ExactRat.add b a) := by
  unfold ExactRat.equiv ExactRat.add
  simp only [ofNatMul, Int.add_mul]
  ac_rfl

theorem erAdd_assoc_equiv (a b c : ExactRat) :
    ExactRat.equiv (ExactRat.add (ExactRat.add a b) c)
      (ExactRat.add a (ExactRat.add b c)) := by
  unfold ExactRat.equiv ExactRat.add
  simp only [ofNatMul, Int.add_mul]
  ac_rfl

theorem erAdd_zero_equiv (a : ExactRat) :
    ExactRat.equiv (ExactRat.add a ExactRat.zero) a := by
  unfold ExactRat.equiv ExactRat.add ExactRat.zero
  simp only [ofNatMul, Int.add_mul]
  ac_rfl

theorem erZero_add_equiv (a : ExactRat) :
    ExactRat.equiv (ExactRat.add ExactRat.zero a) a := by
  unfold ExactRat.equiv ExactRat.add ExactRat.zero
  simp only [ofNatMul, Int.add_mul]
  ac_rfl

theorem erMul_comm_equiv (a b : ExactRat) :
    ExactRat.equiv (erMul a b) (erMul b a) := by
  unfold ExactRat.equiv erMul
  simp only [ofNatMul]
  ac_rfl

theorem erMul_assoc_equiv (a b c : ExactRat) :
    ExactRat.equiv (erMul (erMul a b) c) (erMul a (erMul b c)) := by
  unfold ExactRat.equiv erMul
  simp only [ofNatMul]
  ac_rfl

theorem erMul_add_equiv (a b c : ExactRat) :
    ExactRat.equiv (erMul a (ExactRat.add b c))
      (ExactRat.add (erMul a b) (erMul a c)) := by
  unfold ExactRat.equiv erMul ExactRat.add
  simp only [ofNatMul, Int.add_mul, Int.mul_add]
  ac_rfl

theorem erAdd_mul_equiv (a b c : ExactRat) :
    ExactRat.equiv (erMul (ExactRat.add a b) c)
      (ExactRat.add (erMul a c) (erMul b c)) := by
  unfold ExactRat.equiv erMul ExactRat.add
  simp only [ofNatMul, Int.add_mul]
  ac_rfl

theorem erMul_zero_equiv (a : ExactRat) :
    ExactRat.equiv (erMul a ExactRat.zero) ExactRat.zero := by
  unfold ExactRat.equiv erMul ExactRat.zero
  simp only [ofNatMul, Int.mul_zero, Int.zero_mul]

theorem erAdd_congr_equiv {a a' b b' : ExactRat}
    (ha : ExactRat.equiv a a') (hb : ExactRat.equiv b b') :
    ExactRat.equiv (ExactRat.add a b) (ExactRat.add a' b') :=
  erEquiv_of_le_of_le
    (erAdd_le_add (erEquiv_le ha) (erEquiv_le hb))
    (erAdd_le_add (erEquiv_le (ExactRat.equiv_symm ha))
      (erEquiv_le (ExactRat.equiv_symm hb)))

theorem erAdd_left_congr_equiv {a b b' : ExactRat}
    (hb : ExactRat.equiv b b') :
    ExactRat.equiv (ExactRat.add a b) (ExactRat.add a b') :=
  erAdd_congr_equiv (ExactRat.equiv_refl a) hb

theorem erAdd_right_congr_equiv {a a' b : ExactRat}
    (ha : ExactRat.equiv a a') :
    ExactRat.equiv (ExactRat.add a b) (ExactRat.add a' b) :=
  erAdd_congr_equiv ha (ExactRat.equiv_refl b)

/-- The four-term shuffle `(p+q)+(r+s) ≃ (p+r)+(q+s)` under `equiv`. -/
theorem erAdd_shuffle_equiv (p q r s : ExactRat) :
    ExactRat.equiv
      (ExactRat.add (ExactRat.add p q) (ExactRat.add r s))
      (ExactRat.add (ExactRat.add p r) (ExactRat.add q s)) :=
  ExactRat.equiv_trans
    (ExactRat.equiv_trans
      (ExactRat.equiv_trans
        (ExactRat.equiv_trans
          (ExactRat.equiv_symm (erAdd_assoc_equiv _ _ _))
          (erAdd_right_congr_equiv (erAdd_assoc_equiv p q r)))
        (erAdd_right_congr_equiv
          (erAdd_left_congr_equiv (erAdd_comm_equiv q r))))
      (erAdd_right_congr_equiv
        (ExactRat.equiv_symm (erAdd_assoc_equiv p r q))))
    (erAdd_assoc_equiv _ _ _)


/-- Dot product of exact-rational vectors, as a list fold. Vectors of
mismatched length are truncated at the shorter length. -/
def erDot : List ExactRat → List ExactRat → ExactRat
  | [], _ => ExactRat.zero
  | _, [] => ExactRat.zero
  | a :: as, b :: bs => ExactRat.add (erMul a b) (erDot as bs)

/-- Pointwise addition of exact-rational vectors; the shorter vector is
padded by the tail of the longer one, which acts as padding by zeros in
every `erDot` identity below. -/
def erZipAdd : List ExactRat → List ExactRat → List ExactRat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => ExactRat.add a b :: erZipAdd as bs

/-- Scaling of an exact-rational vector. -/
def erScale (a : ExactRat) (row : List ExactRat) : List ExactRat :=
  row.map (erMul a)

/-- The transpose-times-vector product `Aᵀ y`, built row by row: for rows
`A = [r₁, …, rₘ]` and `y = [y₁, …, yₘ]`, `erCombine A y` is the pointwise
sum `y₁ • r₁ + … + yₘ • rₘ`, whose `j`-th component is `∑ᵢ yᵢ Aᵢⱼ`. -/
def erCombine : List (List ExactRat) → List ExactRat → List ExactRat
  | [], _ => []
  | _, [] => []
  | row :: rows, y :: ys => erZipAdd (erScale y row) (erCombine rows ys)

/-- Pointwise `≤` on exact-rational vectors of equal length. -/
def erLeList : List ExactRat → List ExactRat → Prop
  | [], [] => True
  | a :: as, b :: bs => ExactRat.le a b ∧ erLeList as bs
  | _, _ => False

/-- Pointwise nonnegativity of an exact-rational vector. -/
def erNonnegList : List ExactRat → Prop
  | [] => True
  | a :: as => erNonneg a ∧ erNonnegList as

theorem erDot_nil_left (w : List ExactRat) : erDot [] w = ExactRat.zero := rfl

theorem erDot_nil_right : ∀ w : List ExactRat, erDot w [] = ExactRat.zero
  | [] => rfl
  | _ :: _ => rfl

/-- `erDot` over a pointwise sum, under `equiv`. -/
theorem erDot_zipAdd_equiv :
    ∀ u v w : List ExactRat,
      ExactRat.equiv (erDot (erZipAdd u v) w)
        (ExactRat.add (erDot u w) (erDot v w)) := by
  intro u
  induction u with
  | nil =>
    intro v w
    show ExactRat.equiv (erDot v w)
      (ExactRat.add (erDot [] w) (erDot v w))
    rw [erDot_nil_left]
    exact ExactRat.equiv_symm (erZero_add_equiv _)
  | cons a as ih =>
    intro v w
    cases v with
    | nil =>
      show ExactRat.equiv (erDot (a :: as) w)
        (ExactRat.add (erDot (a :: as) w) (erDot [] w))
      rw [erDot_nil_left]
      exact ExactRat.equiv_symm (erAdd_zero_equiv _)
    | cons b bs =>
      cases w with
      | nil =>
        show ExactRat.equiv (erDot (erZipAdd (a :: as) (b :: bs)) [])
          (ExactRat.add (erDot (a :: as) []) (erDot (b :: bs) []))
        rw [erDot_nil_right, erDot_nil_right, erDot_nil_right]
        exact ExactRat.equiv_symm (erAdd_zero_equiv _)
      | cons x xs =>
        show ExactRat.equiv
          (ExactRat.add (erMul (ExactRat.add a b) x)
            (erDot (erZipAdd as bs) xs))
          (ExactRat.add (ExactRat.add (erMul a x) (erDot as xs))
            (ExactRat.add (erMul b x) (erDot bs xs)))
        exact ExactRat.equiv_trans
          (erAdd_congr_equiv (erAdd_mul_equiv a b x) (ih bs xs))
          (erAdd_shuffle_equiv _ _ _ _)

/-- `erDot` over a scaled vector, under `equiv`. -/
theorem erDot_scale_equiv (a : ExactRat) :
    ∀ row x : List ExactRat,
      ExactRat.equiv (erDot (erScale a row) x) (erMul a (erDot row x)) := by
  intro row
  induction row with
  | nil =>
    intro x
    show ExactRat.equiv (erDot [] x) (erMul a (erDot [] x))
    exact ExactRat.equiv_symm (erMul_zero_equiv a)
  | cons r rs ih =>
    intro x
    cases x with
    | nil =>
      show ExactRat.equiv (erDot (erScale a (r :: rs)) [])
        (erMul a (erDot (r :: rs) []))
      exact ExactRat.equiv_symm (erMul_zero_equiv a)
    | cons x xs =>
      show ExactRat.equiv
        (ExactRat.add (erMul (erMul a r) x) (erDot (erScale a rs) xs))
        (erMul a (ExactRat.add (erMul r x) (erDot rs xs)))
      exact ExactRat.equiv_trans
        (erAdd_congr_equiv (erMul_assoc_equiv a r x) (ih xs))
        (ExactRat.equiv_symm (erMul_add_equiv a _ _))

/-- Transpose identity: `(Aᵀ y) • x ≃ y • (A x)`, under `equiv`, where
`A x` is the list of row dot products. -/
theorem erTranspose_equiv :
    ∀ (A : List (List ExactRat)) (y x : List ExactRat),
      ExactRat.equiv (erDot (erCombine A y) x)
        (erDot y (A.map (fun row => erDot row x))) := by
  intro A
  induction A with
  | nil =>
    intro y x
    show ExactRat.equiv (erDot [] x) (erDot y [])
    rw [erDot_nil_left, erDot_nil_right]
    exact ExactRat.equiv_refl _
  | cons row rows ih =>
    intro y x
    cases y with
    | nil =>
      show ExactRat.equiv (erDot [] x) (erDot [] _)
      rw [erDot_nil_left, erDot_nil_left]
      exact ExactRat.equiv_refl _
    | cons y ys =>
      show ExactRat.equiv
        (erDot (erZipAdd (erScale y row) (erCombine rows ys)) x)
        (ExactRat.add (erMul y (erDot row x))
          (erDot ys (rows.map (fun r => erDot r x))))
      exact ExactRat.equiv_trans (erDot_zipAdd_equiv _ _ _)
        (erAdd_congr_equiv (erDot_scale_equiv y row x) (ih ys x))

/-- Symmetry of `erDot`, under `equiv`. -/
theorem erDot_comm_equiv :
    ∀ u v : List ExactRat,
      ExactRat.equiv (erDot u v) (erDot v u) := by
  intro u
  induction u with
  | nil =>
    intro v
    rw [erDot_nil_left, erDot_nil_right]
    exact ExactRat.equiv_refl _
  | cons a as ih =>
    intro v
    cases v with
    | nil =>
      rw [erDot_nil_right, erDot_nil_left]
      exact ExactRat.equiv_refl _
    | cons b bs =>
      show ExactRat.equiv
        (ExactRat.add (erMul a b) (erDot as bs))
        (ExactRat.add (erMul b a) (erDot bs as))
      exact erAdd_congr_equiv (erMul_comm_equiv a b) (ih bs)

/-- Pointwise `≤` of vectors transports through `erDot` against a
nonnegative vector. -/
theorem erDot_le_of_leList :
    ∀ u v w : List ExactRat,
      erLeList u v → erNonnegList w →
      ExactRat.le (erDot u w) (erDot v w) := by
  intro u
  induction u with
  | nil =>
    intro v w h hw
    cases v with
    | nil => exact erLe_refl _
    | cons b bs => exact False.elim h
  | cons a as ih =>
    intro v w h hw
    cases v with
    | nil => exact False.elim h
    | cons b bs =>
      cases w with
      | nil =>
        rw [erDot_nil_right, erDot_nil_right]
        exact erLe_refl _
      | cons x xs =>
        have h1 : ExactRat.le a b := h.1
        have h2 : erLeList as bs := h.2
        have hw1 : erNonneg x := hw.1
        have hw2 : erNonnegList xs := hw.2
        show ExactRat.le (ExactRat.add (erMul a x) (erDot as xs))
          (ExactRat.add (erMul b x) (erDot bs xs))
        exact erAdd_le_add (erMul_le_mul_of_nonneg_right hw1 h1) (ih bs xs h2 hw2)

/-- Primal feasibility for the maximization primal: `A x ≤ b` pointwise
and `x ≥ 0`. -/
def PrimalFeasible (A : List (List ExactRat)) (b x : List ExactRat) : Prop :=
  erLeList (A.map (fun row => erDot row x)) b ∧ erNonnegList x

/-- Dual feasibility for the minimization dual: `Aᵀ y ≥ c` pointwise
and `y ≥ 0`. -/
def DualFeasible (A : List (List ExactRat)) (c y : List ExactRat) : Prop :=
  erLeList c (erCombine A y) ∧ erNonnegList y

/-- Weak duality over exact rationals: for every primal-feasible `x` and
dual-feasible `y`, `dot c x ≤ dot b y`. -/
theorem zfnf_weak_duality (A : List (List ExactRat))
    (b c x y : List ExactRat)
    (hprimal : PrimalFeasible A b x) (hdual : DualFeasible A c y) :
    ExactRat.le (erDot c x) (erDot b y) := by
  have step1 : ExactRat.le (erDot c x) (erDot (erCombine A y) x) :=
    erDot_le_of_leList c (erCombine A y) x hdual.1 hprimal.2
  have step2 : ExactRat.le (erDot (erCombine A y) x) (erDot b y) := by
    have hle : ExactRat.le (erDot (A.map (fun row => erDot row x)) y)
        (erDot b y) :=
      erDot_le_of_leList _ b y hprimal.1 hdual.2
    have htrans : ExactRat.le (erDot (erCombine A y) x)
        (erDot (A.map (fun row => erDot row x)) y) :=
      erEquiv_le (ExactRat.equiv_trans (erTranspose_equiv A y x)
        (erDot_comm_equiv y _))
    exact erLe_trans htrans hle
  exact erLe_trans step1 step2

/-- The exact-rational duality gap `gap = (dot b y) - (dot c x)`, computed
with the imported `ExactRat.sub`. -/
def erGap (b c x y : List ExactRat) : ExactRat :=
  ExactRat.sub (erDot b y) (erDot c x)

/-- If `p ≤ q` then `q - p` is nonnegative, over exact rationals. -/
theorem erLe_zero_sub {p q : ExactRat} (h : ExactRat.le p q) :
    ExactRat.le ExactRat.zero (ExactRat.sub q p) := by
  show (0 : Int) * Int.ofNat (q.den * p.den)
      ≤ (q.num * Int.ofNat p.den + (-p.num) * Int.ofNat q.den) * Int.ofNat 1
  have h1 : p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den := h
  simp only [ofNatOne, Int.mul_one, Int.zero_mul, Int.neg_mul]
  omega

/-- The gap is nonnegative for every feasible pair: this is weak duality
restated through the imported subtraction. -/
theorem zfnf_gap_nonneg (A : List (List ExactRat))
    (b c x y : List ExactRat)
    (hprimal : PrimalFeasible A b x) (hdual : DualFeasible A c y) :
    ExactRat.le ExactRat.zero (erGap b c x y) :=
  erLe_zero_sub (zfnf_weak_duality A b c x y hprimal hdual)

/-- Zero gap, stated as `equiv` of the two objective values. -/
def ZeroGap (b c x y : List ExactRat) : Prop :=
  ExactRat.equiv (erDot c x) (erDot b y)

/-- The zero-gap condition is the same as the computed gap being `equiv`
to zero. -/
theorem zfnf_gap_equiv_zero_iff (_A : List (List ExactRat))
    (b c x y : List ExactRat) :
    ExactRat.equiv (erGap b c x y) ExactRat.zero ↔ ZeroGap b c x y := by
  constructor
  · intro h
    have hh : ((erDot b y).num * Int.ofNat (erDot c x).den
        + (-(erDot c x).num) * Int.ofNat (erDot b y).den) * Int.ofNat 1
        = 0 * Int.ofNat ((erDot b y).den * (erDot c x).den) := h
    simp only [ofNatOne, Int.mul_one, Int.zero_mul, Int.neg_mul] at hh
    show (erDot c x).num * Int.ofNat (erDot b y).den
      = (erDot b y).num * Int.ofNat (erDot c x).den
    omega
  · intro h
    have hh : (erDot c x).num * Int.ofNat (erDot b y).den
        = (erDot b y).num * Int.ofNat (erDot c x).den := h
    show ((erDot b y).num * Int.ofNat (erDot c x).den
        + (-(erDot c x).num) * Int.ofNat (erDot b y).den) * Int.ofNat 1
        = 0 * Int.ofNat ((erDot b y).den * (erDot c x).den)
    simp only [ofNatOne, Int.mul_one, Int.zero_mul, Int.neg_mul]
    omega

/-- Zero-gap certificate, primal half: a feasible pair with zero gap has
`x` primal-optimal — every other primal-feasible `x'` satisfies
`dot c x' ≤ dot c x`. -/
theorem zfnf_zero_gap_primal_optimal (A : List (List ExactRat))
    (b c x y : List ExactRat)
    (_hprimal : PrimalFeasible A b x) (hdual : DualFeasible A c y)
    (hgap : ZeroGap b c x y)
    (x' : List ExactRat) (hprimal' : PrimalFeasible A b x') :
    ExactRat.le (erDot c x') (erDot c x) :=
  erLe_of_equiv_right (ExactRat.equiv_symm hgap)
    (zfnf_weak_duality A b c x' y hprimal' hdual)

/-- Zero-gap certificate, dual half: a feasible pair with zero gap has
`y` dual-optimal — every other dual-feasible `y'` satisfies
`dot b y ≤ dot b y'`. -/
theorem zfnf_zero_gap_dual_optimal (A : List (List ExactRat))
    (b c x y : List ExactRat)
    (hprimal : PrimalFeasible A b x) (_hdual : DualFeasible A c y)
    (hgap : ZeroGap b c x y)
    (y' : List ExactRat) (hdual' : DualFeasible A c y') :
    ExactRat.le (erDot b y) (erDot b y') :=
  erLe_of_equiv_left hgap
    (zfnf_weak_duality A b c x y' hprimal hdual')

/-- The full zero-gap optimality certificate: feasibility of the pair,
zero gap, primal optimality of `x`, and dual optimality of `y`. -/
theorem zfnf_zero_gap_optimality_certificate (A : List (List ExactRat))
    (b c x y : List ExactRat)
    (hprimal : PrimalFeasible A b x) (hdual : DualFeasible A c y)
    (hgap : ZeroGap b c x y) :
    (∀ x' : List ExactRat, PrimalFeasible A b x' →
      ExactRat.le (erDot c x') (erDot c x))
    ∧ (∀ y' : List ExactRat, DualFeasible A c y' →
      ExactRat.le (erDot b y) (erDot b y')) :=
  ⟨fun x' hx' => zfnf_zero_gap_primal_optimal A b c x y hprimal hdual hgap x' hx',
   fun y' hy' => zfnf_zero_gap_dual_optimal A b c x y hprimal hdual hgap y' hy'⟩

/-- Rectangular matrix shape predicate: `m` rows each of length `n`. -/
def MatrixShape (A : List (List ExactRat)) (m n : Nat) : Prop :=
  A.length = m ∧ ∀ row, row ∈ A → row.length = n

/-- Dimensionally well-shaped primal/dual LP instance of size `(m, n)`. -/
def WellShapedLP (A : List (List ExactRat)) (b c x y : List ExactRat) (m n : Nat) : Prop :=
  MatrixShape A m n ∧ b.length = m ∧ c.length = n ∧ x.length = n ∧ y.length = m

/-- Weak duality under explicit rectangular dimension hygiene. -/
theorem zfnf_well_shaped_weak_duality (A : List (List ExactRat))
    (b c x y : List ExactRat) (m n : Nat)
    (_hshape : WellShapedLP A b c x y m n)
    (hprimal : PrimalFeasible A b x) (hdual : DualFeasible A c y) :
    ExactRat.le (erDot c x) (erDot b y) :=
  zfnf_weak_duality A b c x y hprimal hdual

/-- Zero-gap optimality certificate under explicit rectangular dimension hygiene. -/
theorem zfnf_well_shaped_zero_gap_certificate (A : List (List ExactRat))
    (b c x y : List ExactRat) (m n : Nat)
    (_hshape : WellShapedLP A b c x y m n)
    (hprimal : PrimalFeasible A b x) (hdual : DualFeasible A c y)
    (hgap : ZeroGap b c x y) :
    (∀ x' : List ExactRat, PrimalFeasible A b x' →
      ExactRat.le (erDot c x') (erDot c x))
    ∧ (∀ y' : List ExactRat, DualFeasible A c y' →
      ExactRat.le (erDot b y) (erDot b y')) :=
  zfnf_zero_gap_optimality_certificate A b c x y hprimal hdual hgap

/-- Concrete exact-rational LP witness: maximize `(1/2) x` subject to
    `2 x ≤ 3`, `x ≥ 0`. Optimal primal `x = 3/2`, dual `y = 1/4`, shared
    objective `3/4`, zero duality gap. -/
def erMk (n : Int) (d : Nat) (hd : 0 < d) : ExactRat := ⟨n, d, hd⟩

def lpExA : List (List ExactRat) := [[erMk 2 1 (by decide)]]
def lpExB : List ExactRat := [erMk 3 1 (by decide)]
def lpExC : List ExactRat := [erMk 1 2 (by decide)]
def lpExXOpt : List ExactRat := [erMk 3 2 (by decide)]
def lpExYOpt : List ExactRat := [erMk 1 4 (by decide)]
def lpExXSub : List ExactRat := [erMk 1 1 (by decide)]

theorem zfnf_worked_example_zero_gap_optimal :
    WellShapedLP lpExA lpExB lpExC lpExXOpt lpExYOpt 1 1 ∧
    PrimalFeasible lpExA lpExB lpExXOpt ∧
    DualFeasible lpExA lpExC lpExYOpt ∧
    ZeroGap lpExB lpExC lpExXOpt lpExYOpt ∧
    (∀ x' : List ExactRat, PrimalFeasible lpExA lpExB x' →
      ExactRat.le (erDot lpExC x') (erDot lpExC lpExXOpt)) := by
  have hshape : WellShapedLP lpExA lpExB lpExC lpExXOpt lpExYOpt 1 1 :=
    ⟨⟨rfl, fun row hr => by cases hr with | head => rfl | tail _ hn => cases hn⟩,
     rfl, rfl, rfl, rfl⟩
  have hpr : PrimalFeasible lpExA lpExB lpExXOpt :=
    ⟨⟨by show (erDot (erMk 2 1 (by decide) :: []) lpExXOpt).num * Int.ofNat (erMk 3 1 (by decide)).den ≤ (erMk 3 1 (by decide)).num * Int.ofNat (erDot (erMk 2 1 (by decide) :: []) lpExXOpt).den; dsimp [erDot, erMul, erMk, ExactRat.add, ExactRat.zero, lpExXOpt]; omega,
      trivial⟩,
     ⟨by dsimp [erNonneg, ExactRat.le, ExactRat.zero, erMk, lpExXOpt]; omega, trivial⟩⟩
  have hdu : DualFeasible lpExA lpExC lpExYOpt :=
    ⟨⟨by dsimp [ExactRat.le, erCombine, erZipAdd, erScale, erMul, erMk, lpExA, lpExC, lpExYOpt]; omega,
      trivial⟩,
     ⟨by dsimp [erNonneg, ExactRat.le, ExactRat.zero, erMk, lpExYOpt]; omega, trivial⟩⟩
  have hgp : ZeroGap lpExB lpExC lpExXOpt lpExYOpt := by
    dsimp [ZeroGap, ExactRat.equiv, erDot, erMul, erMk, ExactRat.add, ExactRat.zero, lpExB, lpExC, lpExXOpt, lpExYOpt]
  exact ⟨hshape, hpr, hdu, hgp,
    (zfnf_well_shaped_zero_gap_certificate lpExA lpExB lpExC lpExXOpt lpExYOpt 1 1
      hshape hpr hdu hgp).1⟩

theorem zfnf_worked_example_positive_gap :
    WellShapedLP lpExA lpExB lpExC lpExXSub lpExYOpt 1 1 ∧
    PrimalFeasible lpExA lpExB lpExXSub ∧
    DualFeasible lpExA lpExC lpExYOpt ∧
    ¬ ZeroGap lpExB lpExC lpExXSub lpExYOpt := by
  refine ⟨⟨⟨rfl, fun row hr => by cases hr with | head => rfl | tail _ hn => cases hn⟩,
           rfl, rfl, rfl, rfl⟩,
          ⟨⟨by dsimp [ExactRat.le, erDot, erMul, erMk, ExactRat.add, ExactRat.zero, lpExA, lpExB, lpExXSub]; omega,
            trivial⟩,
           ⟨by dsimp [erNonneg, ExactRat.le, ExactRat.zero, erMk, lpExXSub]; omega, trivial⟩⟩,
          ⟨⟨by dsimp [ExactRat.le, erCombine, erZipAdd, erScale, erMul, erMk, lpExA, lpExC, lpExYOpt]; omega,
            trivial⟩,
           ⟨by dsimp [erNonneg, ExactRat.le, ExactRat.zero, erMk, lpExYOpt]; omega, trivial⟩⟩, ?_⟩
  dsimp [ZeroGap, ExactRat.equiv, erDot, erMul, erMk, ExactRat.add, ExactRat.zero, lpExB, lpExC, lpExXSub, lpExYOpt]
  omega

end NormalForms.RuntimeSecurityAndMotionLaws

/-! ## Axiom audit -/

#print axioms NormalForms.RuntimeSecurityAndMotionLaws.efnf_typed_commutation_square_single
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.efnf_typed_commutation_square_multi
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.efnf_unsound_projection_square_fails
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.efnf_unsound_projection_multistep_fails
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.overlapResidual_eq_zero_iff
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.compatible_iff_residuals_vanish
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.ascnf_sheaf_gluing_unique
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.ascnf_nonzero_residual_blocks_gluing
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.ascnf_residual_one_blocks_gluing
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.forgetEmbedCompat_of_retract
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.split_embed_injective
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_zero_cost_blocks_outside_image_obstruction
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_zero_cost_embed_surjective
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_rent_rule_accounting
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.stageSum_eq_list_sum
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_rent_rule_monotone_step
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_rent_rule_monotone
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_rent_rule_capacity_bound
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_diagonal_schedule_escapes_capacity
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.recognizeFrom_eq_true_iff
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_firewall_recognized_satisfies_grammar
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_firewall_refuses_undeclared_terminal
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_firewall_semantic_limit_negative_control
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.void_container_no_elements
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.void_container_zero_distinctions
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_level_neg1_refuses_every_wire
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_level_neg1_refuses_void_container
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.henf_packet_acceptance_iff_emitted
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.henf_lift_acceptance_iff_declared
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.henf_no_exterior_authority_minted
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.henf_accepted_packet_authority_none
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.henf_contract_meta_authority_none
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.lrbnf_finite_locality_bound
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erLe_refl
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erEquiv_le
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erEquiv_of_le_of_le
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erLe_of_equiv_left
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erLe_of_equiv_right
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erLe_trans
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erAdd_le_add
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erNonneg_num
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erMul_le_mul_of_nonneg_left
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erMul_le_mul_of_nonneg_right
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erAdd_comm_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erAdd_assoc_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erAdd_zero_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erZero_add_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erMul_comm_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erMul_assoc_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erMul_add_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erAdd_mul_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erMul_zero_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erAdd_congr_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erAdd_left_congr_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erAdd_right_congr_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erAdd_shuffle_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erDot_nil_left
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erDot_nil_right
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erDot_zipAdd_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erDot_scale_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erTranspose_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erDot_comm_equiv
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erDot_le_of_leList
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.zfnf_weak_duality
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.erLe_zero_sub
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.zfnf_gap_nonneg
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.zfnf_gap_equiv_zero_iff
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.zfnf_zero_gap_primal_optimal
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.zfnf_zero_gap_dual_optimal
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.zfnf_zero_gap_optimality_certificate
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.memP_of_mem
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mem_of_memP
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.memP_of_memB
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.memB_of_memP
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.efnf_noninterference_derives_sound_projection
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.efnf_noninterference_multistep_commutation
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_off_image_iff_retract_fails
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.mssn_zero_cost_report_section_blocks_obstruction_resolution
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.zfnf_well_shaped_weak_duality
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.zfnf_well_shaped_zero_gap_certificate
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.zfnf_worked_example_zero_gap_optimal
#print axioms NormalForms.RuntimeSecurityAndMotionLaws.zfnf_worked_example_positive_gap
