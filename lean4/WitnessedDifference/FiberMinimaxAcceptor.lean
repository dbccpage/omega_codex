import WitnessedDifference.ComponentReports

/-!
# Greatest sound report-only acceptor, verdict ceiling, k-pair error floor

Sources (read-only, pinned).
* CW (github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence)
  at `15df75f8c153e30a7f5902447fef7e310ed10b2d`:
  `papers/001_contextual_prediction_and_self_certification/lean4/MindContracts.lean`
  (`whole_fiber_sound`, `whole_fiber_maximal`),
  `papers/001_contextual_prediction_and_self_certification/lean4/EmbeddedQuantitative.lean`
  (`midpoint_error`, `fiber_pair_lower_bound`, `midpoint_decoder_attains`,
  `attained_fiber_minimax`),
  `papers/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean`
  (`fiber_soundness_is_maximal`),
  `papers/003_bell_positive_extensions_and_projection_residuals/lean4/Bell/Observer.lean`
  (`refinement_cannot_increase_minimax`, `recursion_error_floor`).
* LGGR (github.com/dbccpage/local_green_global_red_lggr) at
  `0b026fac77076df047bcc77f2dfd6533d9e91f11`: `lean4/LggrVII.lean`
  (`verdict_ceiling_on_collision`), `lean4/LggrVIII.lean` (`streaming_verdict_ceiling`,
  `single_colliding_pair_error_lower_bound`,
  `disjoint_colliding_pairs_additive_error_lower_bound`,
  `streaming_observer_fiber_minimax_monotonicity`, `collision_monotonicity`).
This module is a Lean 4.33 core-only reconstruction from the statements, not a copy. All
the CW files use Mathlib, `Real` and classical logic; nothing ports as is.

Layer: structural obstruction (what any evaluator that reads only the report must get
wrong) together with one formal distinction (the greatest sound report-only acceptance
set). It is not an operational specification and not a performed witnessing, and it makes
no claim about any real evaluator, institution or system.

Content, by Lean name.
* Whole-fiber acceptance: `wholeFiber_sound` (accepting `y` iff every `x` with `p x = y` is
  correct is sound), `sound_le_wholeFiber` and `sound_iff_le_wholeFiber` (every sound
  report-only acceptance set lies inside it: it is the greatest), and
  `pointwise_correct_strictly_larger` (a decided fixture where a pointwise correct state
  is rejected by every sound report-only acceptor).
* Verdict ceiling: `verdict_ceiling` (a report-only evaluator is wrong at one point of every
  colliding pair), `verdict_ceiling_comp`, `verdict_ceiling_postprocessed`,
  `no_exact_evaluator_of_collision` (link to `ComponentReports.Collision`).
* k-pair floor: `hitCount_eq_length` (the number of listed pairs on which the evaluator
  errs at one of its two points is the full list length, no disjointness hypothesis),
  `hitCount_postprocessed`, `distinct_error_states` (for pairwise disjoint pairs there is a
  duplicate-free list of erroneous states of the same length as the pair list, each drawn
  from a listed pair), `shared_state_countermodel` (a decided countermodel: two pairs
  sharing a state, hit count 2, exactly one erroneous state).
* Doubled-scale midpoint: `midpoint_error`, `midpoint_error_fiber`, `pair_floor` (derived by
  applying `ComponentReports.fiber_diameter_le` to `ComponentReports.absMetric`),
  `attained_fiber_minimax`, `midpoint_floor_fixture`.
* Refinement and recursion: `refinement_decoder_transfer`, `refinement_strictly_helps`,
  `iterFrom_congr`, `recursion_verdict_ceiling`, `recursion_pair_floor`.
* Monotone online facts: `addObs_spread_mono`, `addObs_widens`, `addObs_contains`,
  `foldObs_spread_mono`, `foldObs_contains`, `foldObs_lo_attained`, `foldObs_hi_attained`,
  `trace_collision_mono`, `streaming_verdict_ceiling`, `trace_collision_not_downward`.

Admissions, by name.
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `DecidableEq` on the verdict type `B` where an `Or` or a count is produced, and a
  `Decidable (Collision p q)` instance in `collision_of_not_fiber_constant`.
* Report-only evaluator: an evaluator is report-only when it agrees on states with equal
  reports (`ReportOnly`); this is the whole content of "reads only the report".
* Correctness predicate supplied (`Corr`); fiber bounds `lo`, `hi` supplied; attaining pair
  supplied (the bounds are attained at two states of one fiber); the map `h` from a finer
  report to a coarser one is supplied.
* Int scaling of rational data: the target is an `Int`; decoder values are read at scale 2
  (a decoder value `z` stands for `z / 2`), so the midpoint `(lo + hi) / 2` is carried as
  `lo + hi`. This covers rational data only; no real-valued claim is made.
* The pairs and traces are finite lists.

Restated.
* The legacy two-pair theorem carries a disjointness hypothesis that is never used. Here the
  count of hit pairs has no disjointness hypothesis (`hitCount_eq_length`); disjointness is
  used only for the count of distinct erroneous states (`distinct_error_states`), and the
  countermodel shows that count fails without it.
* "At least 2" for two pairs is the case `k = 2` of a list of any length `k`.
* The legacy midpoint results are over `Real` with Mathlib; here the target is an `Int` and
  the decoder is read at scale 2. The lower half is the already carried
  `fiber_diameter_le`; this module applies it and does not re-derive it.
* The legacy recursion floor covers deterministic and randomized updates over a finite
  output law; only the deterministic update, with finite list histories, is carried.
* The legacy `refinement_cannot_increase_minimax` compares minimax values; here it is a
  transfer of decoder error profiles (`refinement_decoder_transfer`), with no infimum.
* The legacy `attained_fiber_minimax` uses one global radius; `attained_fiber_minimax`
  here is per fibre `a`, given an attaining pair; it computes no minimum over all decoders.
* The legacy spread monotonicity also states `q_max - q_min >= 0`; that conjunct is dropped.
* Universes: the postprocessed carrier `A'` and the recursion verdict type `B` have their
  own universe variable; the other types keep the shared variables named in the signatures.
* The legacy `streaming_observer_fiber_minimax_monotonicity` is carried as monotonicity of
  the spread of a list of observed `Int` targets.

Left out: randomized decoders and randomized recursion; the Python fixture with radius
31/2 in `finite_limits.py` (a check, other slice); the equality of the minimax with
half the maximal fiber width as an infimum over all decoders on a finite history set
(only the supplied-attaining-pair form is carried); the two-point minimax of
`LggrVII.observer_fiber_two_point_minimax`, which duplicates `fiber_diameter_le` and
`equality_threshold_countermodel`.

Positive arithmetic fixture (not a negative fixture): `midpoint_floor_fixture`, the
bound `hi - lo` on literals.

Negative fixtures. `pointwise_correct_strictly_larger` (pointwise correctness is strictly
weaker than whole-fiber acceptance). `shared_state_countermodel` (disjointness is needed
for the distinct-state count). `refinement_strictly_helps` (a finer report can strictly
lower the floor, so the transfer is one-directional). `trace_collision_not_downward` (collision
monotonicity holds for extension, not for restriction).

Minimum or bound statements. The pair floor `pair_floor` and `attained_fiber_minimax`:
TASK, predict an `Int` target `f x` from the report `p x`; COMPARISON CLASS, evaluators
`ev : X -> Int` that are report-only (decoders `D` composed with `p`, and also iterations of
a report-reading update), valued at scale 2; COST MEASURE, the larger of the two doubled
absolute errors `|2 f x - ev x|` at two states of one fiber. The bound is `|f x - f y|`; it
is attained by the midpoint decoder when the pair attains the supplied fiber bounds. The
k-pair floor: TASK, classify states by `q`; COMPARISON CLASS, report-only evaluators
(`E o p`, `E' o f o p`); COST MEASURE, the number of listed pairs hit, and separately the
number of distinct misclassified states among the listed ones. No claim is made over a
wider class.
-/

namespace WitnessedDifference.FiberMinimaxAcceptor

open WitnessedDifference.ComponentReports
  (Collision FiberConstant qabs absMetric fiber_diameter_le not_fiber_constant_iff_collision)

universe u v w z

/-! ## 1. Whole-fiber acceptance -/

section Acceptance

variable {X : Type u} {A : Type v}

/-- `y` is accepted by whole-fiber acceptance: every state with report `y` is correct. -/
def WholeFiber (p : X → A) (Corr : X → Prop) (y : A) : Prop :=
  ∀ x, p x = y → Corr x

/-- A report-only acceptance set `S` is sound: acceptance of the report implies correctness. -/
def Sound (p : X → A) (Corr : X → Prop) (S : A → Prop) : Prop :=
  ∀ x, S (p x) → Corr x

/-- Whole-fiber acceptance is sound. -/
theorem wholeFiber_sound (p : X → A) (Corr : X → Prop) :
    Sound p Corr (WholeFiber p Corr) := by
  intro x hx
  exact hx x rfl

/-- Every sound report-only acceptance set lies inside whole-fiber acceptance. -/
theorem sound_le_wholeFiber (p : X → A) (Corr : X → Prop) (S : A → Prop)
    (hS : Sound p Corr S) (y : A) (hy : S y) : WholeFiber p Corr y := by
  intro x hx
  apply hS x
  rw [hx]
  exact hy

/-- Soundness of a report-only acceptance set is exactly containment in whole-fiber acceptance. -/
theorem sound_iff_le_wholeFiber (p : X → A) (Corr : X → Prop) (S : A → Prop) :
    Sound p Corr S ↔ ∀ y, S y → WholeFiber p Corr y := by
  constructor
  · intro hS y hy
    exact sound_le_wholeFiber p Corr S hS y hy
  · intro h x hx
    exact h (p x) hx x rfl

end Acceptance

/-- Fixture: two states with the same report, only `true` correct. -/
theorem pointwise_correct_strictly_larger :
    (fun b : Bool => b = true) true ∧
      ∀ S : Unit → Prop, Sound (fun _ : Bool => ()) (fun b : Bool => b = true) S →
        ¬ S ((fun _ : Bool => ()) true) ∧
        ¬ WholeFiber (fun _ : Bool => ()) (fun b : Bool => b = true) () := by
  refine ⟨rfl, fun S hS => ⟨?_, ?_⟩⟩
  · intro h
    have h2 := hS false h
    exact Bool.noConfusion h2
  · intro h
    have h2 := h false rfl
    exact Bool.noConfusion h2

/-! ## 2. Verdict ceiling -/

section Ceiling

variable {X : Type u} {A : Type v} {B : Type w}

/-- An evaluator is report-only: equal reports give equal verdicts. -/
def ReportOnly (p : X → A) (ev : X → B) : Prop :=
  ∀ x y, p x = p y → ev x = ev y

/-- A report-only evaluator is wrong at one point of every colliding pair. -/
theorem verdict_ceiling [DecidableEq B] (p : X → A) (q ev : X → B)
    (hev : ReportOnly p ev) (x y : X) (hxy : p x = p y) (hne : q x ≠ q y) :
    ev x ≠ q x ∨ ev y ≠ q y := by
  if hx : ev x = q x then
    right
    intro hy
    apply hne
    rw [← hx, hev x y hxy, hy]
  else
    exact Or.inl hx

/-- The same, for evaluators of the form `E ∘ p`. -/
theorem verdict_ceiling_comp [DecidableEq B] (p : X → A) (q : X → B) (E : A → B)
    (x y : X) (hxy : p x = p y) (hne : q x ≠ q y) :
    E (p x) ≠ q x ∨ E (p y) ≠ q y :=
  verdict_ceiling p q (fun z => E (p z)) (fun _ _ h => congrArg E h) x y hxy hne

/-- The same, for evaluators of the form `E' ∘ f ∘ p` with `f` a supplied map. -/
theorem verdict_ceiling_postprocessed {A' : Type z} [DecidableEq B]
    (p : X → A) (q : X → B) (f : A → A') (E' : A' → B)
    (x y : X) (hxy : p x = p y) (hne : q x ≠ q y) :
    E' (f (p x)) ≠ q x ∨ E' (f (p y)) ≠ q y :=
  verdict_ceiling p q (fun z => E' (f (p z))) (fun _ _ h => congrArg (fun a => E' (f a)) h) x y hxy hne

/-- A collision rules out an exact report-only evaluator. -/
theorem no_exact_evaluator_of_collision (p : X → A) (q ev : X → B)
    (hev : ReportOnly p ev) (hcol : Collision p q) : ¬ ∀ x, ev x = q x := by
  intro hall
  obtain ⟨x, y, hxy, hne⟩ := hcol
  apply hne
  rw [← hall x, ← hall y, hev x y hxy]

/-- An exact report-only evaluator makes `q` constant on every fiber of `p`
(the converse direction of `ComponentReports.not_fiber_constant_iff_collision`'s use). -/
theorem exact_evaluator_fiber_constant (p : X → A) (q ev : X → B)
    (hev : ReportOnly p ev) (hall : ∀ x, ev x = q x) : FiberConstant p q := by
  intro x y hxy
  rw [← hall x, ← hall y, hev x y hxy]

/-- Given a decidability instance for collisions, the failure of fibre-constancy is
a collision (applying the carried equivalence). -/
theorem collision_of_not_fiber_constant [DecidableEq B] (p : X → A) (q : X → B)
    [Decidable (Collision p q)] (h : ¬ FiberConstant p q) : Collision p q :=
  (not_fiber_constant_iff_collision p q).mp h

end Ceiling

/-! ## 3. The k-pair floor -/

section KPair

variable {X : Type u} {A : Type v} {B : Type w}

/-- A listed pair is hit when the evaluator errs at one of its two points. -/
def Hit [DecidableEq B] (q ev : X → B) (pr : X × X) : Bool :=
  decide (ev pr.1 ≠ q pr.1 ∨ ev pr.2 ≠ q pr.2)

/-- Number of listed pairs that are hit. -/
def hitCount [DecidableEq B] (q ev : X → B) (ps : List (X × X)) : Nat :=
  (ps.filter (Hit q ev)).length

/-- Every listed pair is colliding. -/
def AllColliding (p : X → A) (q : X → B) (ps : List (X × X)) : Prop :=
  ∀ pr, pr ∈ ps → p pr.1 = p pr.2 ∧ q pr.1 ≠ q pr.2

/-- Two pairs share no state. -/
def Disj (a b : X × X) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

/-- For any list of colliding pairs, every listed pair is hit: the count is the list
length. No disjointness hypothesis. -/
theorem hitCount_eq_length [DecidableEq B] (p : X → A) (q ev : X → B)
    (hev : ReportOnly p ev) (ps : List (X × X)) (hps : AllColliding p q ps) :
    hitCount q ev ps = ps.length := by
  unfold hitCount
  have hall : ps.filter (Hit q ev) = ps := by
    apply List.filter_eq_self.mpr
    intro pr hpr
    exact decide_eq_true (verdict_ceiling p q ev hev pr.1 pr.2 (hps pr hpr).1 (hps pr hpr).2)
  rw [hall]

/-- The same count for `E' ∘ f ∘ p` evaluators. -/
theorem hitCount_postprocessed {A' : Type z} [DecidableEq B] (p : X → A) (q : X → B)
    (f : A → A') (E' : A' → B) (ps : List (X × X)) (hps : AllColliding p q ps) :
    hitCount q (fun z => E' (f (p z))) ps = ps.length :=
  hitCount_eq_length p q _ (fun _ _ h => congrArg (fun a => E' (f a)) h) ps hps

/-- The listed point of a pair at which the evaluator errs. -/
def pick [DecidableEq B] (q ev : X → B) (pr : X × X) : X :=
  if ev pr.1 = q pr.1 then pr.2 else pr.1

/-- For pairwise disjoint colliding pairs there is a duplicate-free list of erroneous
states, as long as the pair list and each drawn from a listed pair. -/
theorem distinct_error_states [DecidableEq B] (p : X → A) (q ev : X → B)
    (hev : ReportOnly p ev) (ps : List (X × X)) (hps : AllColliding p q ps)
    (hdisj : ps.Pairwise Disj) :
    ∃ ws : List X, ws.Nodup ∧ ws.length = ps.length ∧
      (∀ w, w ∈ ws → ev w ≠ q w) ∧
      (∀ w, w ∈ ws → ∃ pr, pr ∈ ps ∧ (w = pr.1 ∨ w = pr.2)) := by
  refine ⟨ps.map (pick q ev), ?_, List.length_map .., ?_, ?_⟩
  · apply List.Pairwise.map (pick q ev) _ hdisj
    intro a b ⟨h1, h2, h3, h4⟩
    unfold pick
    split <;> split <;> assumption
  · intro w hw
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hw
    have hc := verdict_ceiling p q ev hev pr.1 pr.2 (hps pr hpr).1 (hps pr hpr).2
    unfold pick
    if h : ev pr.1 = q pr.1 then
      rw [if_pos h]
      exact hc.resolve_left (fun h' => h' h)
    else
      rw [if_neg h]
      exact h
  · intro w hw
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hw
    refine ⟨pr, hpr, ?_⟩
    unfold pick
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

end KPair

/-- Countermodel carrier: one report value, target `1` at state `1` and `0` elsewhere. -/
def cmP (_ : Nat) : Unit := ()

/-- Countermodel target. -/
def cmQ (n : Nat) : Nat := if n = 1 then 1 else 0

/-- Countermodel evaluator: the constant verdict `0` (of the form `E ∘ p`). -/
def cmEv (_ : Nat) : Nat := 0

/-- Two colliding pairs sharing the state `1`. -/
def cmPairs : List (Nat × Nat) := [(0, 1), (1, 2)]

/-- `cmEv` errs exactly at the state `1`. -/
theorem cm_error_iff (n : Nat) : cmEv n ≠ cmQ n ↔ n = 1 := by
  unfold cmEv cmQ
  if h : n = 1 then
    rw [if_pos h]
    exact ⟨fun _ => h, fun _ => Nat.noConfusion⟩
  else
    rw [if_neg h]
    exact ⟨fun hh => absurd rfl hh, fun hh => absurd hh h⟩

/-- Without disjointness the distinct-state count fails: two colliding pairs sharing
a state are both hit (count 2), yet the only erroneous state is `1`, so no
duplicate-free list of erroneous states has length 2. -/
theorem shared_state_countermodel :
    AllColliding cmP cmQ cmPairs ∧ ReportOnly cmP cmEv ∧
      hitCount cmQ cmEv cmPairs = 2 ∧ ¬ cmPairs.Pairwise Disj ∧
      ∀ ws : List Nat, ws.Nodup → (∀ w, w ∈ ws → cmEv w ≠ cmQ w) → ws.length ≤ 1 := by
  refine ⟨?_, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro pr hpr
    have : pr = (0, 1) ∨ pr = (1, 2) := by
      simp only [cmPairs, List.mem_cons, List.not_mem_nil, or_false] at hpr
      exact hpr
    rcases this with rfl | rfl
    · exact ⟨rfl, by decide⟩
    · exact ⟨rfl, by decide⟩
  · decide
  · intro h
    have := (List.pairwise_cons.mp h).1 (1, 2) (by decide)
    exact this.2.2.1 rfl
  · intro ws hn he
    match ws, hn, he with
    | [], _, _ => exact Nat.zero_le _
    | [_], _, _ => exact Nat.le_refl _
    | a :: b :: t, hn, he =>
      have ha := (cm_error_iff a).mp (he a (List.mem_cons_self ..))
      have hb := (cm_error_iff b).mp (he b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hnot := (List.nodup_cons.mp hn).1
      exact absurd (List.mem_cons.mpr (Or.inl (ha.trans hb.symm))) hnot

/-! ## 4. Midpoint attainment on a doubled Int scale -/

section Midpoint

variable {X : Type u} {A : Type v}

/-- With `lo ≤ t ≤ hi`, the decoder value `lo + hi` (scale 2) has doubled error at most
`hi - lo`. -/
theorem midpoint_error (lo hi t : Int) (h1 : lo ≤ t) (h2 : t ≤ hi) :
    qabs (2 * t - (lo + hi)) ≤ hi - lo := by
  unfold qabs
  split <;> omega

/-- The midpoint decoder `lo (p x) + hi (p x)` under supplied fibre bounds. -/
theorem midpoint_error_fiber (p : X → A) (f : X → Int) (lo hi : A → Int)
    (hb : ∀ x, lo (p x) ≤ f x ∧ f x ≤ hi (p x)) (x : X) :
    qabs (2 * f x - (lo (p x) + hi (p x))) ≤ hi (p x) - lo (p x) :=
  midpoint_error _ _ _ (hb x).1 (hb x).2

/-- Pair floor, derived by applying `fiber_diameter_le` to `absMetric`: a report-only
evaluator (scale 2) has, at two states on which it agrees, a doubled error at
least the target difference at one of them. -/
theorem pair_floor {Y : Type u} (f ev : Y → Int) (x y : Y) (hev : ev x = ev y) :
    qabs (f x - f y) ≤ max (qabs (2 * f x - ev x)) (qabs (2 * f y - ev y)) := by
  have h1 : absMetric.d (2 * f x) (ev x) ≤ max (qabs (2 * f x - ev x)) (qabs (2 * f y - ev y)) :=
    Int.le_max_left _ _
  have h2 : absMetric.d (2 * f y) (ev x) ≤ max (qabs (2 * f x - ev x)) (qabs (2 * f y - ev y)) := by
    rw [hev]
    exact Int.le_max_right _ _
  have h := fiber_diameter_le absMetric (2 * f x) (2 * f y) (ev x) _ h1 h2
  have h3 : qabs (2 * f x - 2 * f y) = 2 * qabs (f x - f y) := by
    unfold qabs
    split <;> split <;> omega
  have h4 : absMetric.d (2 * f x) (2 * f y) = qabs (2 * f x - 2 * f y) := rfl
  omega

/-- Attained fibre minimax at scale 2. With supplied bounds `lo ≤ f ≤ hi` and a supplied
attaining pair `x0, y0` in the fibre `a` (`f x0 = lo a`, `f y0 = hi a`): the midpoint
decoder has doubled error at most `hi a - lo a` on the fibre and exactly that at `x0`;
every report-only evaluator has doubled error at least `hi a - lo a` at `x0` or `y0`. -/
theorem attained_fiber_minimax (p : X → A) (f : X → Int) (lo hi : A → Int)
    (hb : ∀ x, lo (p x) ≤ f x ∧ f x ≤ hi (p x)) (a : A) (x0 y0 : X)
    (hx0 : p x0 = a) (hy0 : p y0 = a) (fx0 : f x0 = lo a) (fy0 : f y0 = hi a) :
    (∀ x, p x = a → qabs (2 * f x - (lo a + hi a)) ≤ hi a - lo a) ∧
      qabs (2 * f x0 - (lo a + hi a)) = hi a - lo a ∧
      ∀ ev : X → Int, ReportOnly p ev →
        hi a - lo a ≤ max (qabs (2 * f x0 - ev x0)) (qabs (2 * f y0 - ev y0)) := by
  have hle : lo a ≤ hi a := by
    have h1 := (hb y0).1
    rw [hy0, fy0] at h1
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have := midpoint_error_fiber p f lo hi hb x
    rw [hx] at this
    exact this
  · rw [fx0]
    unfold qabs
    split <;> omega
  · intro ev hev
    have h := pair_floor f ev x0 y0 (hev x0 y0 (hx0.trans hy0.symm))
    have h2 : qabs (f x0 - f y0) = hi a - lo a := by
      rw [fx0, fy0]
      unfold qabs
      split <;> omega
    rw [h2] at h
    exact h

/-- Decided fixture (scale 2): one fibre with targets `0` and `3`; the midpoint value is
`3`, doubled error `3` at both, and the decoder value `0` has doubled error `6` at `y`. -/
theorem midpoint_floor_fixture :
    qabs (2 * (0 : Int) - (0 + 3)) = 3 ∧ qabs (2 * (3 : Int) - (0 + 3)) = 3 ∧
      qabs (2 * (3 : Int) - 0) = 6 ∧ qabs ((0 : Int) - 3) = 3 := by
  decide

end Midpoint

/-! ## 5. Refinement and recursion floors -/

section Refinement

variable {X : Type u} {A : Type v}

/-- If a coarse report `r` factors through a finer report `r'` by a supplied map `h`,
every coarse decoder error profile is realised by a finer decoder: refining cannot raise
the achievable error. -/
theorem refinement_decoder_transfer {A' : Type z} (r : X → A) (r' : X → A') (h : A' → A)
    (hfac : ∀ x, r x = h (r' x)) (f : X → Int) (D : A → Int) :
    ∃ D' : A' → Int, ∀ x, qabs (2 * f x - D' (r' x)) = qabs (2 * f x - D (r x)) := by
  refine ⟨fun a' => D (h a'), ?_⟩
  intro x
  show qabs (2 * f x - D (h (r' x))) = _
  rw [hfac x]

end Refinement

/-- The finer report can be strictly better: the identity report on `Bool` has a decoder
with zero doubled error, while every decoder on the constant report has doubled error at
least `2` at one of the two states (target `0` at `false`, `2` at `true`). -/
theorem refinement_strictly_helps :
    (∀ b : Bool, qabs (2 * (if b then (2 : Int) else 0) - (fun c : Bool => 2 * (if c then (2 : Int) else 0)) b) = 0) ∧
      ∀ D : Unit → Int,
        2 ≤ max (qabs (2 * (if true then (2 : Int) else 0) - D ()))
          (qabs (2 * (if false then (2 : Int) else 0) - D ())) := by
  refine ⟨by decide, fun D => ?_⟩
  have h := pair_floor (fun b : Bool => if b then (2 : Int) else 0) (fun _ => D ()) true false rfl
  have h2 : qabs ((fun b : Bool => if b then (2 : Int) else 0) true -
      (fun b : Bool => if b then (2 : Int) else 0) false) = 2 := by decide
  rw [h2] at h
  exact h

section Recursion

variable {X : Type u} {A : Type v} {S : Type w}

/-- Two histories have pointwise equal reports. -/
inductive ReportAgree (p : X → A) : List X → List X → Prop
  | nil : ReportAgree p [] []
  | cons {x y : X} {xs ys : List X} : p x = p y → ReportAgree p xs ys →
      ReportAgree p (x :: xs) (y :: ys)

/-- Iterating a state update that reads each state only through its report. -/
def iterFrom (upd : S → A → S) (p : X → A) : S → List X → S
  | s, [] => s
  | s, x :: xs => iterFrom upd p (upd s (p x)) xs

/-- Histories with pointwise equal reports give equal iterated states. -/
theorem iterFrom_congr (upd : S → A → S) (p : X → A) (xs ys : List X)
    (hF : ReportAgree p xs ys) :
    ∀ s, iterFrom upd p s xs = iterFrom upd p s ys := by
  induction hF with
  | nil => intro s; rfl
  | cons h _ ih =>
    intro s
    simp only [iterFrom]
    rw [h]
    exact ih _

/-- Verdict ceiling for a recursion: two histories with pointwise equal reports and
different targets cannot both be answered correctly. -/
theorem recursion_verdict_ceiling {B : Type z} [DecidableEq B] (upd : S → A → S) (p : X → A)
    (s0 : S) (out : S → B) (Q : List X → B) (xs ys : List X)
    (hF : ReportAgree p xs ys) (hne : Q xs ≠ Q ys) :
    out (iterFrom upd p s0 xs) ≠ Q xs ∨ out (iterFrom upd p s0 ys) ≠ Q ys := by
  if hx : out (iterFrom upd p s0 xs) = Q xs then
    right
    intro hy
    apply hne
    rw [← hx, ← hy, iterFrom_congr upd p xs ys hF s0]
  else
    exact Or.inl hx

/-- The doubled-scale pair floor for a recursion output (an `Int` read at scale 2). -/
theorem recursion_pair_floor (upd : S → A → S) (p : X → A) (s0 : S) (out : S → Int)
    (g : List X → Int) (xs ys : List X)
    (hF : ReportAgree p xs ys) :
    qabs (g xs - g ys) ≤
      max (qabs (2 * g xs - out (iterFrom upd p s0 xs)))
        (qabs (2 * g ys - out (iterFrom upd p s0 ys))) :=
  pair_floor g (fun h => out (iterFrom upd p s0 h)) xs ys
    (by rw [iterFrom_congr upd p xs ys hF s0])

end Recursion

/-! ## 6. Monotone online facts -/

section Online

/-- Add an observed target to the fibre bounds `(lo, hi)`. -/
def addObs (b : Int × Int) (t : Int) : Int × Int := (min b.1 t, max b.2 t)

/-- The spread `hi - lo` (twice the minimax floor at scale 2 when the bounds are attained). -/
def spread (b : Int × Int) : Int := b.2 - b.1

/-- Adding an observation does not decrease the spread. -/
theorem addObs_spread_mono (b : Int × Int) (t : Int) : spread b ≤ spread (addObs b t) := by
  unfold spread addObs
  omega

/-- Adding an observation only widens the bounds. -/
theorem addObs_widens (b : Int × Int) (t : Int) :
    (addObs b t).1 ≤ b.1 ∧ b.2 ≤ (addObs b t).2 := by
  unfold addObs
  exact ⟨by omega, by omega⟩

/-- The new bounds contain the new observation. -/
theorem addObs_contains (b : Int × Int) (t : Int) :
    (addObs b t).1 ≤ t ∧ t ≤ (addObs b t).2 := by
  unfold addObs
  exact ⟨by omega, by omega⟩

/-- Folding a list of observations does not decrease the spread. -/
theorem foldObs_spread_mono (ts : List Int) :
    ∀ b : Int × Int, spread b ≤ spread (ts.foldl addObs b) := by
  induction ts with
  | nil => intro b; exact Int.le_refl _
  | cons t ts ih =>
    intro b
    exact Int.le_trans (addObs_spread_mono b t) (ih (addObs b t))

/-- After folding, the bounds contain the start bounds and every observation. -/
theorem foldObs_contains (ts : List Int) :
    ∀ b : Int × Int, (ts.foldl addObs b).1 ≤ b.1 ∧ b.2 ≤ (ts.foldl addObs b).2 ∧
      ∀ t, t ∈ ts → (ts.foldl addObs b).1 ≤ t ∧ t ≤ (ts.foldl addObs b).2 := by
  induction ts with
  | nil =>
    intro b
    exact ⟨Int.le_refl _, Int.le_refl _, fun t ht => nomatch ht⟩
  | cons t ts ih =>
    intro b
    obtain ⟨h1, h2, h3⟩ := ih (addObs b t)
    have hw := addObs_widens b t
    have hc := addObs_contains b t
    refine ⟨Int.le_trans h1 hw.1, Int.le_trans hw.2 h2, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨Int.le_trans h1 hc.1, Int.le_trans hc.2 h2⟩
    · exact h3 u hu'

/-- The lower bound after folding is the start bound or one of the observations. -/
theorem foldObs_lo_attained (ts : List Int) :
    ∀ b : Int × Int, (ts.foldl addObs b).1 = b.1 ∨ ∃ t, t ∈ ts ∧ (ts.foldl addObs b).1 = t := by
  induction ts with
  | nil => intro b; exact Or.inl rfl
  | cons t ts ih =>
    intro b
    rcases ih (addObs b t) with h | ⟨u, hu, h⟩
    · have : (addObs b t).1 = b.1 ∨ (addObs b t).1 = t := by
        unfold addObs
        simp only []
        omega
      rcases this with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨t, List.mem_cons_self .., h.trans h'⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩

/-- The upper bound after folding is the start bound or one of the observations. -/
theorem foldObs_hi_attained (ts : List Int) :
    ∀ b : Int × Int, (ts.foldl addObs b).2 = b.2 ∨ ∃ t, t ∈ ts ∧ (ts.foldl addObs b).2 = t := by
  induction ts with
  | nil => intro b; exact Or.inl rfl
  | cons t ts ih =>
    intro b
    rcases ih (addObs b t) with h | ⟨u, hu, h⟩
    · have : (addObs b t).2 = b.2 ∨ (addObs b t).2 = t := by
        unfold addObs
        simp only []
        omega
      rcases this with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨t, List.mem_cons_self .., h.trans h'⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩

variable {X : Type u} {A : Type v} {B : Type w}

/-- A trace (finite list of states) contains a colliding pair. -/
def TraceCollision (p : X → A) (q : X → B) (T : List X) : Prop :=
  ∃ x, x ∈ T ∧ ∃ y, y ∈ T ∧ p x = p y ∧ q x ≠ q y

/-- A collision present in a trace persists in every trace containing it. -/
theorem trace_collision_mono (p : X → A) (q : X → B) (T T' : List X)
    (hsub : ∀ z, z ∈ T → z ∈ T') (h : TraceCollision p q T) : TraceCollision p q T' := by
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := h
  exact ⟨x, hsub x hx, y, hsub y hy, hxy, hne⟩

/-- A report-only evaluator errs at an observed state of any trace containing a collision. -/
theorem streaming_verdict_ceiling [DecidableEq B] (p : X → A) (q ev : X → B)
    (hev : ReportOnly p ev) (T : List X) (h : TraceCollision p q T) :
    ∃ x, x ∈ T ∧ ev x ≠ q x := by
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := h
  rcases verdict_ceiling p q ev hev x y hxy hne with h1 | h1
  · exact ⟨x, hx, h1⟩
  · exact ⟨y, hy, h1⟩

/-- Monotonicity is for extension only: `[0, 1]` has a collision, its sublist `[0]` has none. -/
theorem trace_collision_not_downward :
    TraceCollision cmP cmQ [0, 1] ∧ ¬ TraceCollision cmP cmQ [0] := by
  unfold TraceCollision cmP cmQ
  decide

end Online

end WitnessedDifference.FiberMinimaxAcceptor
