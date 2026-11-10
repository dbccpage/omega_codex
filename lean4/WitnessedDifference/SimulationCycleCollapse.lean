import InternalMetatheory

/-!
# Simulations into a monotone host: cycle core collapse

Core-only reconstruction of the legacy repository `19L57G1`, revision
`217130a61a1c591d42f746f7508ffa27b6f7b03b`, from these paths:
`research/native_bridge/lean/ResearchNativeBridge/Path.lean` (`run`, `cycle_core`),
`research/native_bridge/lean/ResearchNativeBridge/Sim.lean` (`Sim`, `run_trHist`, `lift`,
`lift_cycle_core`, `acyclic_of_core_injective`, `budgetSim`, `toggleSim`),
`research/native_bridge/lean/ResearchNativeBridge/Observe.lean` (`ObsSim`, `obs_const_on_cycle`,
`toggle_no_faithful_obs`, `idObsSim`),
`research/domain_adapters/lean/ResearchDomainAdapters/Adapter.lean` (`Sim.comp`, `replay_obs`,
`swap_core`), `research/domain_adapters/lean/ResearchDomainAdapters/Domains.lean` (counter and
period-4 tick instances) and `research/native_bridge/CLAIMS.md` (NB-15, NB-17).

Layer: structural obstruction. A commuting translation (`Sim`) of a source step function into a
target step function sends source cycles to target cycles; if the target has a measure that no
step lowers and a core that every measure-keeping step keeps, the encodings of all states on a
source cycle share a core. Nothing here is a statement about any particular machine, and there is
no physical reading.

Admissions. (1) Totality: step functions `sigma -> eps -> sigma` are total and deterministic;
Omega's `Option`-valued steps are not adapted here. (2) The measure `mu`, the core projection,
and the two keep-or-grow premises are supplied as the fields of `MonotoneHost`; they are
hypotheses, not derived. (3) The translation data `enc`, `tr` and `comm` are supplied; no rule
selects `tr` from the source system. (4) The observation map of `ObsSim` and the target
observation are supplied, and the target observation is assumed to factor through the core
(hypothesis `hfac`). (5) Every host here is a declared toy, defined in this file: the legacy
passage machine is sealed and not available, so the legacy host-specific statements (`swap_core`
and `passage_sim_cycle` at the passage, `budgetSim` and `ObsSim` into the passage step) are
restated for a host-generic or Omega-local host. (6) The carriers chosen for the instances are
`List Nat`, `Nat`, `Bool`, `Int * Int` and `Nat * Nat`. No `DecidableEq` is assumed except where a
fixture is closed by `decide`.

Relation to DER-18. `OmegaCodex.InternalMetatheory.strict_measure_no_return` (root library) is the
strict special case: if every step strictly raises the measure no state returns to itself.
`cycle_core` is the keep-or-grow generalization with a core projection. The relation is stated and
used here: `strict_reach_antisymm` rederives the strict case from `cycle_core` with the core
`id` (the keep premise is vacuous when steps strictly grow); it uses nothing from the import.
The import of `InternalMetatheory` is used by `plus_head` and `plus_of_run` (the declaration
`PlusStep`) and by `strict_no_return_run` (the declaration `strict_measure_no_return`), which
obtains the no-return fact for nonempty event lists from DER-18 itself (a nonempty run is a
`PlusStep` of the one-step relation).

Instances, each on a declared toy host. Faithful monotone counter (`occHost`: the state is the
list of past events, the step appends, the measure is the length, the core is the list itself, so
the core is injective). Bool toggle (`toggle`, a source system whose two states are a cycle).
Int period-4 tick (`rot`, rotation by a quarter turn of an integer pair; it returns to its start
after four steps and not after two or one). A register host (`regHost`: the state is a frozen
core number and a freely writable register; the step writes the register) carries the
counter-encoding.

Counter-encoding (a refutation of a tempting reading). A commuting square with an injective
encoding does not force the target to reproduce the source's structure: any system with an
injective numbering commutes into the register host by register writes alone
(`counter_encoding`), and for the 2-state toggle the two encodings are distinct yet have the same
core and lie on a source cycle (`toggle_counter_encoding`). Here "reproduce the structure" is read
as: the core of the encoding is injective. The legacy targeted the sealed passage step with the
budget field as register; the register host is the Omega-local replacement.

Observation. Observation-preserving translations are constant on source cycles when the target
observation factors through the core and the observation map is faithful (`obs_const_on_cycle`).
The toggle observed by its own state has no faithful observation map into any monotone host
(`toggle_no_faithful_obs`), although observation-preserving translations of it into the register
host exist (`toggle_obs_sim_regHost`). `idObsSim_faithful` and the first conjunct of
`toggle_obs_sim_regHost` are witnesses of non-emptiness by construction (identity observation
map; target observation equal to the core), not results.

Negative fixtures. `cycle_core_needs_keep`: with `mu` constant (so no step lowers it) the keep
premise fails and the toggle cycle has different cores. `cycle_core_needs_mono`: with the keep premise
true vacuously and no monotonicity, the toggle cycle again has different cores.
`acyclic_needs_core_injective`: an injective encoding of the toggle into the register host exists
while the toggle has a cycle through two distinct states, so the hypothesis that `core` of the
encoding is injective cannot be dropped. `obs_const_needs_faithful`: with a non-faithful
observation map the source observation is not constant on the cycle.

Differences from the legacy statements. (a) Paths are stated as the proposition `Reach f s t`
(some event list replays from `s` to `t`) instead of the legacy dependent `Path` type with its
event-list correspondence; the legacy `events_injective`, `append_assoc` and friends are about
that type and are not carried. (b) `swap_core` and `passage_sim_cycle` are stated for any
`MonotoneHost`, not for the passage. (c) The legacy `matrix_budget_adapter`, `no_core_faithful_matrix`
and `mechanics_core_collapse` use the P209b carrier and the conservation-ladder tick; here the
tick is an integer rotation and the two-element swap is `toggle`. (d) Legacy `counter_core_injective`
reads a passage occurrence list; the counter host here has the occurrence list as its whole state.
(e) The legacy `budget_obs_const` (any budget-register encoding has one native observation) is not
carried separately; `toggle_obs_sim_regHost` has a constant observation map for the same reason.

Not carried, OPEN or OWED. NB-15 (no rule selects a translation's target event lists from a
source system, and none is shown canonical) and NB-17 (read-back of the X310 carrier and G012
codec) stay OPEN. OWE-12 (that the translation lists are supplied) is a standing owed item and is
mentioned, not discharged. The legacy passage-specific results (`passage_cycle_budget_license`,
NB-6) need the sealed passage and are not carried. No minimum or lower bound is claimed.
-/

namespace WitnessedDifference.SimulationCycleCollapse

open OmegaCodex.InternalMetatheory

/-! ## Runs and reachability -/

/-- Replay an event list through a total deterministic step function. -/
def run {σ ε : Type} (f : σ → ε → σ) (l : List ε) (s : σ) : σ :=
  l.foldl f s

/-- `t` is reached from `s` by replaying some event list. -/
def Reach {σ ε : Type} (f : σ → ε → σ) (s t : σ) : Prop :=
  ∃ l, run f l s = t

theorem run_append {σ ε : Type} (f : σ → ε → σ) (l₁ l₂ : List ε) (s : σ) :
    run f (l₁ ++ l₂) s = run f l₂ (run f l₁ s) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons e rest ih => exact ih (f s e)

theorem reach_trans {σ ε : Type} {f : σ → ε → σ} {s t w : σ}
    (h₁ : Reach f s t) (h₂ : Reach f t w) : Reach f s w := by
  obtain ⟨l₁, h₁⟩ := h₁
  obtain ⟨l₂, h₂⟩ := h₂
  exact ⟨l₁ ++ l₂, by rw [run_append, h₁, h₂]⟩

theorem reach_step {σ ε : Type} (f : σ → ε → σ) (s : σ) (e : ε) : Reach f s (f s e) :=
  ⟨[e], rfl⟩

/-! ## The keep-or-grow cycle-core lemma -/

/-- A host: a total step function with a measure no step lowers and a core that every step
keeping the measure keeps. Both premises are supplied, not derived. -/
structure MonotoneHost {σ ε : Type} (f : σ → ε → σ) (κ : Type) where
  mu : σ → Nat
  core : σ → κ
  mono : ∀ s e, mu s ≤ mu (f s e)
  keep : ∀ s e, mu (f s e) = mu s → core (f s e) = core s

theorem mu_run {σ ε κ : Type} {f : σ → ε → σ} (H : MonotoneHost f κ) (l : List ε) (s : σ) :
    H.mu s ≤ H.mu (run f l s) := by
  induction l generalizing s with
  | nil => exact Nat.le_refl _
  | cons e rest ih => exact Nat.le_trans (H.mono s e) (ih (f s e))

/-- A replay whose end has no more measure than its start keeps the core. -/
theorem core_run_of_mu_le {σ ε κ : Type} {f : σ → ε → σ} (H : MonotoneHost f κ)
    (l : List ε) (s : σ) (h : H.mu (run f l s) ≤ H.mu s) :
    H.core (run f l s) = H.core s := by
  induction l generalizing s with
  | nil => rfl
  | cons e rest ih =>
    have h1 : H.mu s ≤ H.mu (f s e) := H.mono s e
    have h2 : H.mu (f s e) ≤ H.mu (run f rest (f s e)) := mu_run H rest (f s e)
    have h3 : H.mu (run f rest (f s e)) ≤ H.mu (f s e) := Nat.le_trans h h1
    have heq : H.mu (f s e) = H.mu s := Nat.le_antisymm (Nat.le_trans h2 h) h1
    exact (ih (f s e) h3).trans (H.keep s e heq)

/-- Every state on a cycle through `s` has the core of `s`. -/
theorem cycle_core {σ ε κ : Type} {f : σ → ε → σ} (H : MonotoneHost f κ) {s t : σ}
    (hst : Reach f s t) (hts : Reach f t s) : H.core t = H.core s := by
  obtain ⟨l, hl⟩ := hst
  obtain ⟨l', hl'⟩ := hts
  have hmu : H.mu t ≤ H.mu s := by
    have := mu_run H l' t
    rw [hl'] at this
    exact this
  have := core_run_of_mu_le H l s (by rw [hl]; exact hmu)
  rw [hl] at this
  exact this

/-- A reversible step (two steps with the same event return) puts both states on a cycle. -/
theorem swap_core {σ ε κ : Type} {f : σ → ε → σ} (H : MonotoneHost f κ) (s : σ) (e : ε)
    (hback : f (f s e) e = s) : H.core (f s e) = H.core s :=
  cycle_core H (reach_step f s e) ⟨[e], hback⟩

/-! ## Relation to DER-18 (strict measure) -/

/-- When every step strictly raises the measure, the keep premise is vacuous and a cycle
through `s` collapses to `s` itself (core `id`). This is the strict case of `cycle_core`. -/
theorem strict_reach_antisymm {σ ε : Type} {f : σ → ε → σ} (mu : σ → Nat)
    (hstrict : ∀ s e, mu s < mu (f s e)) {s t : σ}
    (hst : Reach f s t) (hts : Reach f t s) : t = s := by
  let H : MonotoneHost f σ :=
    ⟨mu, id, fun s e => Nat.le_of_lt (hstrict s e),
      fun s e h => absurd h (Nat.ne_of_gt (hstrict s e))⟩
  exact cycle_core H hst hts

/-- The one-step relation of a step function. -/
def StepRel {σ ε : Type} (f : σ → ε → σ) (a b : σ) : Prop :=
  ∃ e, b = f a e

theorem plus_head {σ : Type} {R : σ → σ → Prop} {a b c : σ}
    (hab : R a b) (hbc : PlusStep R b c) : PlusStep R a c := by
  induction hbc with
  | single h => exact PlusStep.tail (PlusStep.single hab) h
  | tail _ h ih => exact PlusStep.tail ih h

/-- A nonempty replay is a transitive-closure step of the one-step relation. -/
theorem plus_of_run {σ ε : Type} (f : σ → ε → σ) (e : ε) (l : List ε) (s : σ) :
    PlusStep (StepRel f) s (run f (e :: l) s) := by
  induction l generalizing e s with
  | nil => exact PlusStep.single ⟨e, rfl⟩
  | cons e' rest ih => exact plus_head ⟨e, rfl⟩ (ih e' (f s e))

/-- Strict growth: no nonempty event list returns to its start. This is
`strict_measure_no_return` of DER-18 applied to the one-step relation. -/
theorem strict_no_return_run {σ ε : Type} {f : σ → ε → σ} (mu : σ → Nat)
    (hstrict : ∀ s e, mu s < mu (f s e)) (s : σ) (e : ε) (l : List ε) :
    run f (e :: l) s ≠ s := by
  intro h
  have hplus := plus_of_run f e l s
  rw [h] at hplus
  exact strict_measure_no_return (StepRel f) mu
    (fun a b hab => by obtain ⟨e', rfl⟩ := hab; exact hstrict a e') s hplus

/-! ## Commuting translations -/

/-- A commuting translation of `g` into `f`: an encoding of states and, for each state and
event, a target event list whose replay from the encoded state reaches the encoding of the
post-state. -/
structure Sim {S E σ ε : Type} (g : S → E → S) (f : σ → ε → σ) where
  enc : S → σ
  tr : S → E → List ε
  comm : ∀ s e, run f (tr s e) (enc s) = enc (g s e)

namespace Sim

variable {S E σ ε : Type} {g : S → E → S} {f : σ → ε → σ}

/-- Translate a history, threading the source state. -/
def trHist (m : Sim g f) : S → List E → List ε
  | _, [] => []
  | s, e :: l => m.tr s e ++ trHist m (g s e) l

/-- Replay over translated histories: the lift of a source run. -/
theorem run_trHist (m : Sim g f) (s : S) (l : List E) :
    run f (m.trHist s l) (m.enc s) = m.enc (run g l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons e rest ih =>
    show run f (m.tr s e ++ m.trHist (g s e) rest) (m.enc s) = _
    rw [run_append, m.comm s e]
    exact ih (g s e)

/-- Translating a concatenated history translates the parts in order. -/
theorem trHist_append (m : Sim g f) (s : S) (l₁ l₂ : List E) :
    m.trHist s (l₁ ++ l₂) = m.trHist s l₁ ++ m.trHist (run g l₁ s) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons e rest ih =>
    show m.tr s e ++ m.trHist (g s e) (rest ++ l₂) =
      (m.tr s e ++ m.trHist (g s e) rest) ++ m.trHist (run g rest (g s e)) l₂
    rw [ih (g s e), List.append_assoc]

/-- Source reachability lifts to reachability between the encodings. -/
theorem lift_reach (m : Sim g f) {s t : S} (h : Reach g s t) :
    Reach f (m.enc s) (m.enc t) := by
  obtain ⟨l, hl⟩ := h
  exact ⟨m.trHist s l, by rw [m.run_trHist, hl]⟩

/-- The identity translation. -/
def idSim (f : σ → ε → σ) : Sim f f where
  enc := id
  tr := fun _ e => [e]
  comm := fun _ _ => rfl

/-- Composition of translations: translate by the first, then translate the result by the
second. -/
def comp {S' E' : Type} {h : S' → E' → S'} (m₁ : Sim g f) (m₂ : Sim f h) : Sim g h where
  enc := fun s => m₂.enc (m₁.enc s)
  tr := fun s e => m₂.trHist (m₁.enc s) (m₁.tr s e)
  comm := fun s e => by
    rw [m₂.run_trHist, m₁.comm]

/-- Translating a history by the composite is translating by the first and then the second. -/
theorem comp_trHist {S' E' : Type} {h : S' → E' → S'} (m₁ : Sim g f) (m₂ : Sim f h)
    (s : S) (l : List E) :
    (m₁.comp m₂).trHist s l = m₂.trHist (m₁.enc s) (m₁.trHist s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons e rest ih =>
    show (m₂.trHist (m₁.enc s) (m₁.tr s e)) ++ (m₁.comp m₂).trHist (g s e) rest = _
    rw [ih (g s e)]
    show _ = m₂.trHist (m₁.enc s) (m₁.tr s e ++ m₁.trHist (g s e) rest)
    rw [m₂.trHist_append, m₁.comm]

/-- The constant translation: every state encoded at a fixed point, no target events. -/
def constSim (g : S → E → S) (x : σ) (f : σ → ε → σ) : Sim g f where
  enc := fun _ => x
  tr := fun _ _ => []
  comm := fun _ _ => rfl

end Sim

/-- Cycle core collapse along a translation: a source cycle gives the encodings of its two
states the same core, whatever the encoding. -/
theorem lift_cycle_core {S E σ ε κ : Type} {g : S → E → S} {f : σ → ε → σ}
    (H : MonotoneHost f κ) (m : Sim g f) {s t : S}
    (hst : Reach g s t) (hts : Reach g t s) :
    H.core (m.enc t) = H.core (m.enc s) :=
  cycle_core H (m.lift_reach hst) (m.lift_reach hts)

/-- Collapse through a composite of two translations into a monotone host. -/
theorem lift_cycle_core_comp {S E σ ε S' E' κ : Type} {g : S → E → S} {f : σ → ε → σ}
    {h : S' → E' → S'} (H : MonotoneHost h κ) (m₁ : Sim g f) (m₂ : Sim f h) {s t : S}
    (hst : Reach g s t) (hts : Reach g t s) :
    H.core (m₂.enc (m₁.enc t)) = H.core (m₂.enc (m₁.enc s)) :=
  lift_cycle_core H (m₁.comp m₂) hst hts

/-- If the core of the encoding separates source states, no source cycle passes through two
distinct states. -/
theorem acyclic_of_core_injective {S E σ ε κ : Type} {g : S → E → S} {f : σ → ε → σ}
    (H : MonotoneHost f κ) (m : Sim g f)
    (hinj : ∀ a b, H.core (m.enc a) = H.core (m.enc b) → a = b) {s t : S}
    (hst : Reach g s t) (hts : Reach g t s) : t = s :=
  hinj t s (lift_cycle_core H m hst hts)

/-! ## Instance: a faithful monotone counter -/

/-- The occurrence-record host: the state is the list of past events and the step appends. -/
def occStep (l : List Nat) (e : Nat) : List Nat := l ++ [e]

/-- Measure: length. Core: the whole record. Appending always raises the length, so the keep
premise holds vacuously. -/
def occHost : MonotoneHost occStep (List Nat) where
  mu := List.length
  core := id
  mono := fun l e => by
    show l.length ≤ (l ++ [e]).length
    rw [List.length_append]
    exact Nat.le_add_right _ _
  keep := fun l e h => by
    have h' : (l ++ [e]).length = l.length := h
    rw [List.length_append] at h'
    exact absurd h' (by simp only [List.length_singleton]; omega)

/-- The source: a counter that moves up by one. -/
def succStep (n : Nat) (_ : Unit) : Nat := n + 1

/-- The counter writes its count as a record of that many events. -/
def counterSim : Sim succStep occStep where
  enc := fun n => List.replicate n 0
  tr := fun _ _ => [0]
  comm := fun n () => by
    show List.replicate n 0 ++ [0] = List.replicate (n + 1) 0
    rw [List.replicate_succ']

/-- The core of the counter's encoding is injective: the host reads the count. -/
theorem counter_core_injective (a b : Nat)
    (h : occHost.core (counterSim.enc a) = occHost.core (counterSim.enc b)) : a = b := by
  have := congrArg List.length h
  simpa only [occHost, counterSim, id, List.length_replicate] using this

/-- The counter has no cycle through two distinct states, by the generic acyclicity theorem. -/
theorem counter_acyclic {s t : Nat} (hst : Reach succStep s t) (hts : Reach succStep t s) :
    t = s :=
  acyclic_of_core_injective occHost counterSim counter_core_injective hst hts

/-! ## Instance: the Bool toggle, and the register host -/

/-- The 2-state toggle: a source system whose two states form a cycle. -/
def toggle (b : Bool) (_ : Unit) : Bool := !b

theorem toggle_cycle : Reach toggle true false ∧ Reach toggle false true :=
  ⟨⟨[()], rfl⟩, ⟨[()], rfl⟩⟩

/-- The toggle is reversible, so every translation into a monotone host gives both of its
states the same core. -/
theorem toggle_core_collapse {σ ε κ : Type} {f : σ → ε → σ} (H : MonotoneHost f κ)
    (m : Sim toggle f) :
    H.core (m.enc true) = H.core (m.enc false) :=
  lift_cycle_core H m toggle_cycle.2 toggle_cycle.1

/-- The register host: a frozen core number and a freely writable register. -/
def regStep (s : Nat × Nat) (w : Nat) : Nat × Nat := (s.1, w)

/-- Measure constant, core the frozen number: writes never touch it. -/
def regHost : MonotoneHost regStep Nat where
  mu := fun _ => 0
  core := Prod.fst
  mono := fun _ _ => Nat.le_refl _
  keep := fun _ _ _ => rfl

/-- Any system with a numbering writes it into the register. -/
def regSim {S E : Type} (g : S → E → S) (code : S → Nat) : Sim g regStep where
  enc := fun s => (0, code s)
  tr := fun s e => [code (g s e)]
  comm := fun _ _ => rfl

/-- **Counter-encoding.** A commuting translation with an injective encoding exists for every
system with an injective numbering, and its core is constant: the injective square does not
make the target's core reproduce the source. -/
theorem counter_encoding {S E : Type} (g : S → E → S) (code : S → Nat)
    (hcode : ∀ a b, code a = code b → a = b) :
    (∀ a b, (regSim g code).enc a = (regSim g code).enc b → a = b) ∧
      (∀ a b, regHost.core ((regSim g code).enc a) = regHost.core ((regSim g code).enc b)) :=
  ⟨fun a b h => hcode a b (congrArg Prod.snd h), fun _ _ => rfl⟩

/-- The toggle with its Bool-to-number code: two distinct encodings, one core, on a cycle. -/
theorem toggle_counter_encoding :
    (regSim toggle (fun b => if b then 1 else 0)).enc true ≠
        (regSim toggle (fun b => if b then 1 else 0)).enc false ∧
      regHost.core ((regSim toggle (fun b => if b then 1 else 0)).enc true) =
        regHost.core ((regSim toggle (fun b => if b then 1 else 0)).enc false) ∧
      Reach toggle true false ∧ Reach toggle false true :=
  ⟨by decide, rfl, toggle_cycle.1, toggle_cycle.2⟩

/-- The acyclicity theorem needs core-injectivity: here the encoding itself is injective, a
source cycle through two distinct states exists, and the core of the encoding is not injective. -/
theorem acyclic_needs_core_injective :
    (∀ a b, (regSim toggle (fun b => if b then 1 else 0)).enc a =
        (regSim toggle (fun b => if b then 1 else 0)).enc b → a = b) ∧
      Reach toggle true false ∧ Reach toggle false true ∧ true ≠ false ∧
      ¬ (∀ a b, regHost.core ((regSim toggle (fun b => if b then 1 else 0)).enc a) =
        regHost.core ((regSim toggle (fun b => if b then 1 else 0)).enc b) → a = b) := by
  refine ⟨?_, toggle_cycle.1, toggle_cycle.2, by decide, ?_⟩
  · intro a b h
    exact (counter_encoding toggle (fun b => if b then 1 else 0)
      (by decide)).1 a b h
  · intro h
    exact absurd (h true false rfl) (by decide)

/-- The keep premise cannot be dropped: a constant measure is never lowered, and the toggle
cycle has two different cores. -/
theorem cycle_core_needs_keep :
    (∀ s e, (fun _ : Bool => 0) s ≤ (fun _ : Bool => 0) (toggle s e)) ∧
      ¬ (∀ s e, (fun _ : Bool => 0) (toggle s e) = (fun _ : Bool => 0) s →
        (id (toggle s e) : Bool) = id s) ∧
      Reach toggle true false ∧ Reach toggle false true ∧ (id true : Bool) ≠ id false :=
  ⟨fun _ _ => Nat.le_refl _, fun h => absurd (h true ()) (by decide),
    toggle_cycle.1, toggle_cycle.2, by decide⟩

/-- The monotonicity premise cannot be dropped: the keep premise holds vacuously (the measure
changes at every step), yet the toggle cycle has two different cores. -/
theorem cycle_core_needs_mono :
    (∀ s e, (fun b : Bool => if b then 1 else 0) (toggle s e) =
        (fun b : Bool => if b then 1 else 0) s → (id (toggle s e) : Bool) = id s) ∧
      ¬ (∀ s e, (fun b : Bool => if b then 1 else 0) s ≤
        (fun b : Bool => if b then 1 else 0) (toggle s e)) ∧
      Reach toggle true false ∧ Reach toggle false true ∧ (id true : Bool) ≠ id false := by
  refine ⟨?_, ?_, toggle_cycle.1, toggle_cycle.2, by decide⟩
  · intro s e h
    cases s <;> cases e <;> exact absurd h (by decide)
  · intro h
    exact absurd (h true ()) (by decide)

/-! ## Instance: the Int period-4 tick -/

/-- A quarter turn of an integer pair. -/
def rot (p : Int × Int) (_ : Unit) : Int × Int := (-p.2, p.1)

theorem rot_period_four (p : Int × Int) : run rot [(), (), (), ()] p = p := by
  obtain ⟨x, y⟩ := p
  simp only [run, List.foldl, rot, Int.neg_neg]

theorem rot_cycle (p : Int × Int) : Reach rot p (rot p ()) ∧ Reach rot (rot p ()) p :=
  ⟨reach_step rot p (), ⟨[(), (), ()], rot_period_four p⟩⟩

/-- The period is exactly 4 at `(1, 0)`: one, two and three steps do not return, four do. -/
theorem rot_period_exact :
    rot (1, 0) () ≠ (1, 0) ∧ rot (rot (1, 0) ()) () ≠ (1, 0) ∧
      run rot [(), (), ()] (1, 0) ≠ (1, 0) ∧
      run rot [(), (), (), ()] (1, 0) = (1, 0) :=
  ⟨by decide, by decide, by decide, rot_period_four (1, 0)⟩

/-- The tick's cycle collapses the core of every translation into every monotone host. -/
theorem rot_core_collapse {σ ε κ : Type} {f : σ → ε → σ} (H : MonotoneHost f κ)
    (m : Sim rot f) (p : Int × Int) :
    H.core (m.enc (rot p ())) = H.core (m.enc p) :=
  lift_cycle_core H m (rot_cycle p).1 (rot_cycle p).2

/-- No translation of the tick into the counter host has an injective core of encoding. -/
theorem rot_no_faithful_counter (m : Sim rot occStep) :
    ¬ (∀ a b, occHost.core (m.enc a) = occHost.core (m.enc b) → a = b) := by
  intro hinj
  have h := hinj (rot (1, 0) ()) (1, 0) (rot_core_collapse occHost m (1, 0))
  exact absurd h rot_period_exact.1

/-- The collapse hypotheses are jointly satisfiable: the constant translation of the tick into
the counter host exists (so `rot_no_faithful_counter` is not about an empty type). -/
theorem rot_const_sim_exists : ∃ _ : Sim rot occStep, True :=
  ⟨Sim.constSim rot [] occStep, trivial⟩

/-! ## Observation-preserving translations -/

/-- A translation that carries a source observation `obsA` to a target observation `nobs`
through a supplied observation map. -/
structure ObsSim {S E σ ε O P : Type} (g : S → E → S) (f : σ → ε → σ) (obsA : S → O)
    (nobs : σ → P) extends Sim g f where
  obsMap : O → P
  obs_comm : ∀ s, nobs (enc s) = obsMap (obsA s)

namespace ObsSim

variable {S E σ ε κ O P : Type} {g : S → E → S} {f : σ → ε → σ} {obsA : S → O}
  {nobs : σ → P}

/-- The replay square and the observation square together: the lifted history replays to the
encoded end state and its target observation is the mapped source observation. -/
theorem replay_obs (m : ObsSim g f obsA nobs) (s : S) (l : List E) :
    run f (m.trHist s l) (m.enc s) = m.enc (run g l s) ∧
      nobs (run f (m.trHist s l) (m.enc s)) = m.obsMap (obsA (run g l s)) := by
  have h := m.run_trHist s l
  exact ⟨h, by rw [h]; exact m.obs_comm _⟩

/-- On a source cycle the mapped observation takes one value. -/
theorem obs_on_cycle (H : MonotoneHost f κ) (hfac : ∀ a b, H.core a = H.core b → nobs a = nobs b)
    (m : ObsSim g f obsA nobs) {s t : S} (hst : Reach g s t) (hts : Reach g t s) :
    m.obsMap (obsA t) = m.obsMap (obsA s) := by
  rw [← m.obs_comm, ← m.obs_comm]
  exact hfac _ _ (lift_cycle_core H m.toSim hst hts)

/-- With a faithful observation map, the source observation is constant on every cycle. -/
theorem obs_const_on_cycle (H : MonotoneHost f κ)
    (hfac : ∀ a b, H.core a = H.core b → nobs a = nobs b) (m : ObsSim g f obsA nobs)
    (hinj : ∀ a b, m.obsMap a = m.obsMap b → a = b) {s t : S}
    (hst : Reach g s t) (hts : Reach g t s) : obsA t = obsA s :=
  hinj _ _ (m.obs_on_cycle H hfac hst hts)

end ObsSim

/-- The toggle, observed by its own state, has no faithful observation-preserving translation
into any monotone host whose target observation factors through the core. -/
theorem toggle_no_faithful_obs {σ ε κ P : Type} {f : σ → ε → σ} (H : MonotoneHost f κ)
    {nobs : σ → P} (hfac : ∀ a b, H.core a = H.core b → nobs a = nobs b)
    (m : ObsSim toggle f (fun b : Bool => b) nobs)
    (hinj : ∀ a b, m.obsMap a = m.obsMap b → a = b) : False :=
  absurd (m.obs_const_on_cycle H hfac hinj toggle_cycle.1 toggle_cycle.2) (by decide)

/-- Observation-preserving translations of the toggle exist: into the register host with the
frozen number as target observation, with a constant (non-faithful) observation map. -/
def toggleObsSim : ObsSim toggle regStep (fun b : Bool => b) (Prod.fst : Nat × Nat → Nat) where
  toSim := regSim toggle (fun b => if b then 1 else 0)
  obsMap := fun _ => 0
  obs_comm := fun _ => rfl

theorem toggle_obs_sim_regHost :
    (∀ a b, regHost.core a = regHost.core b → (Prod.fst a : Nat) = Prod.fst b) ∧
      ¬ (∀ a b, toggleObsSim.obsMap a = toggleObsSim.obsMap b → a = b) := by
  refine ⟨fun _ _ h => h, ?_⟩
  intro h
  exact absurd (h true false rfl) (by decide)

/-- The faithfulness hypothesis cannot be dropped: here the source observation differs across
the toggle cycle. -/
theorem obs_const_needs_faithful :
    Reach toggle true false ∧ Reach toggle false true ∧
      toggleObsSim.obsMap ((fun b : Bool => b) false) =
        toggleObsSim.obsMap ((fun b : Bool => b) true) ∧
      (fun b : Bool => b) false ≠ (fun b : Bool => b) true :=
  ⟨toggle_cycle.1, toggle_cycle.2, rfl, by decide⟩

/-- The identity translation of a host into itself, observed by a target observation that
factors through the core, is an observation-preserving translation with identity map. -/
def idObsSim {σ ε P : Type} (f : σ → ε → σ) (nobs : σ → P) : ObsSim f f nobs nobs where
  toSim := Sim.idSim f
  obsMap := id
  obs_comm := fun _ => rfl

theorem idObsSim_faithful {σ ε P : Type} (f : σ → ε → σ) (nobs : σ → P) :
    ∀ a b, (idObsSim f nobs).obsMap a = (idObsSim f nobs).obsMap b → a = b :=
  fun _ _ h => h

/-- Under the identity translation of a host, cycle observation constancy holds by the generic
theorem: any two states on a cycle of a monotone host have the same observation. -/
theorem host_obs_const_on_cycle {σ ε κ P : Type} {f : σ → ε → σ} (H : MonotoneHost f κ)
    {nobs : σ → P} (hfac : ∀ a b, H.core a = H.core b → nobs a = nobs b) {s t : σ}
    (hst : Reach f s t) (hts : Reach f t s) : nobs t = nobs s :=
  (idObsSim f nobs).obs_const_on_cycle H hfac (idObsSim_faithful f nobs) hst hts

end WitnessedDifference.SimulationCycleCollapse
