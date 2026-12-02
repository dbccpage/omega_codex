import computation.StandardTapeClasses
import computation.CostModelIndependence
import computation.UnaryWitnessBudget

/-!
# Unbounded-Loop Oracle-Tape Turing Machines & Full Two-Sided Baker–Gill–Solovay Relativization

Slice 11 of the Witnessed-Difference Erasure campaign (`OWE-51`).
Extends `Computation.StandardTapeClasses` (`DER-16233`) with an explicit write-only binary oracle
tape and arbitrary-loop Turing-machine transitions (`OTMInstr`, `OTMProgram`, `OTMConfig`,
`otmStep`, `OTMRun`, `otmTrace`), upgrading `DER-44981`'s bounded-query `OProg` algebra to
unbounded-loop polynomial-time oracle Turing machines:

1. **Exact Conservative Extension of `DER-16233` (`StandardTapeClasses`):**
   - `standardP_subset_oracleP` / `standardNP_subset_oracleNP`: every `StandardP` / `StandardNP`
     language embeds conservatively into `OracleP O` / `OracleNP O` for every oracle `O`.
   - `oracleP_empty_iff_standardP` / `oracleNP_empty_iff_standardNP`: at the constant-`false`
     oracle, `OracleP (fun _ => false)` and `OracleNP (fun _ => false)` coincide identically with
     `StandardP` and `StandardNP` (and hence with `InP model` / `NP model tpair` via
     `StandardTapeClasses.p_iff` / `np_iff`).
2. **Concrete 20-State Oracle-Tape Verifier (`searchVerifier`, `searchLang_in_OracleNP`):**
   - Verifies `tpair x y = dbl x ++ true :: false :: y` in `≤ 10 * (w.length + 1)^2` steps on
     every binary word `w` (including malformed words), copying `y` to the oracle tape, checking
     `|x| = |y|` by ping-pong erasure, and accepting iff `|x| = |y| ∧ O y = true`.
3. **Constructive Baker–Gill–Solovay Separating Oracle (`bgsOracle`, `bgs_separating_oracle`):**
   - Uses an explicit total machine-and-polynomial encoding `encodeSpec` / `decodeSpec`, an
     elementary exponential-dominates-polynomial bound (`poly_lt_two_pow_diagLength`), and
     total fuel-bounded tracing (`otmTrace`, `otmTrace_agree`, `otmTrace_steps_le`) to
     construct a single computable oracle `bgsOracle : Word → Bool` such that
     `OracleNP bgsOracle (oracleSearchLang bgsOracle)`,
     `¬ OracleP bgsOracle (oracleSearchLang bgsOracle)`, and
     `¬ OraclePEqualsNP bgsOracle`.
4. **Constructive Baker–Gill–Solovay Collapsing Oracle (`bgsCollapseOracle`, `bgs_collapsing_oracle`)
   & Full Two-Sided Relativization (`bgs_full_relativization`):**
   - Proves `otmTrace_init_query_len_lt` (`∀ q ∈ queries, q.length < T`), constructs the
     length-padded bounded-halting oracle `bgsCollapseOracle` by fuel-stabilized recursion
     (`bgsCollapseFuel_stabilize`), compiles padded query construction through
     `UnaryWitnessBudget.prepare` + `TapePairMap.joinPair` into a single-query polynomial-time
     `OTMProgram`, and proves `OraclePEqualsNP bgsCollapseOracle` alongside
     `bgs_full_relativization : (∃ B, ¬ OraclePEqualsNP B) ∧ (∃ A, OraclePEqualsNP A)`.

Scope boundary: establishes two-sided relativization (Baker–Gill–Solovay 1975) for unbounded-loop
oracle Turing machines extending `DER-16233`; does not resolve unrelativized `StandardP` vs
`StandardNP` (`OWE-51` remains `OPEN`).

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.OracleTapeBGS

open OmegaCodex.Computation.TuringRewriting
open OmegaCodex.Computation.BinaryTMClock
open OmegaCodex.Computation.TMProjection
open OmegaCodex.Computation.TMSequencing
open OmegaCodex.Computation.PolyTimeClasses
open OmegaCodex.Computation.StandardTapeClasses
open OmegaCodex.Computation.CostModelIndependence

/-! ## Part 1. Oracle-Tape Turing Machine Model Extending `StandardTapeClasses` -/

/-- Instruction of a one-head binary Turing machine equipped with a write-only oracle tape. -/
inductive OTMInstr (n : Nat) where
  | tape (next : Fin n) (stmt : Stmt Cell)
  | writeOracle (next : Fin n) (b : Bool)
  | clearOracle (next : Fin n)
  | query (qYes qNo : Fin n)

/-- Finite-state oracle Turing machine program; `none` means halt. -/
abbrev OTMProgram (n : Nat) := Fin n → Cell → Option (OTMInstr n)

/-- Configuration: control state, scanned tape cell, left/right tape halves, and oracle tape
    (most-recently written bit at the head; queried string is `oracle.reverse`). -/
structure OTMConfig (n : Nat) where
  q : Fin n
  head : Cell
  left : List Cell
  right : List Cell
  oracle : List Bool

/-- Initial oracle-TM configuration matching `TMSequencing.ready start w 0 0` with empty oracle tape. -/
def otmInit {n : Nat} (start : Fin n) (w : Word) : OTMConfig n :=
  ⟨start, none, [], w.map some, []⟩

/-- One step of an oracle Turing machine, returning the next configuration and any queried word. -/
def otmStep {n : Nat} (O : Word → Bool) (p : OTMProgram n) (c : OTMConfig n) :
    Option (OTMConfig n × Option Word) :=
  match p c.q c.head with
  | none => none
  | some (.tape q' (.write b)) =>
    some (⟨q', b, c.left, c.right, c.oracle⟩, none)
  | some (.tape q' .moveRight) =>
    some (⟨q', c.right.headD none, c.head :: c.left, c.right.tail, c.oracle⟩, none)
  | some (.tape q' .moveLeft) =>
    some (⟨q', c.left.headD none, c.left.tail, c.head :: c.right, c.oracle⟩, none)
  | some (.writeOracle q' b) =>
    some (⟨q', c.head, c.left, c.right, b :: c.oracle⟩, none)
  | some (.clearOracle q') =>
    some (⟨q', c.head, c.left, c.right, []⟩, none)
  | some (.query qYes qNo) =>
    let qw := c.oracle.reverse
    some (⟨if O qw then qYes else qNo, c.head, c.left, c.right, []⟩, some qw)

/-- A completed halting oracle-TM run recording exact step count and exact list of queried words. -/
inductive OTMRun {n : Nat} (O : Word → Bool) (p : OTMProgram n) :
    OTMConfig n → Nat → OTMConfig n → List Word → Prop where
  | stop {c} : otmStep O p c = none → OTMRun O p c 0 c []
  | advance {c d z k qopt qs} :
      otmStep O p c = some (d, qopt) →
      OTMRun O p d k z qs →
      OTMRun O p c (k + 1) z (match qopt with | none => qs | some w => w :: qs)

/-- Multi-step segment (not necessarily halting), useful for compositional machine proofs. -/
inductive OTMSeg {n : Nat} (O : Word → Bool) (p : OTMProgram n) :
    OTMConfig n → Nat → OTMConfig n → List Word → Prop where
  | refl (c) : OTMSeg O p c 0 c []
  | step {c d e k qopt qs} :
      otmStep O p c = some (d, qopt) →
      OTMSeg O p d k e qs →
      OTMSeg O p c (k + 1) e (match qopt with | none => qs | some w => w :: qs)

theorem otmSeg_trans {n : Nat} {O : Word → Bool} {p : OTMProgram n}
    {a b c : OTMConfig n} {k₁ k₂ : Nat} {qs₁ qs₂ : List Word}
    (h₁ : OTMSeg O p a k₁ b qs₁) (h₂ : OTMSeg O p b k₂ c qs₂) :
    OTMSeg O p a (k₁ + k₂) c (qs₁ ++ qs₂) := by
  induction h₁ with
  | refl =>
    rw [Nat.zero_add, List.nil_append]
    exact h₂
  | @step x y z k qopt qs hs _ ih =>
    have hadd : k + 1 + k₂ = (k + k₂) + 1 := by omega
    rw [hadd]
    cases qopt with
    | none => exact .step hs (ih h₂)
    | some w => exact .step hs (ih h₂)

theorem otmSeg_to_run {n : Nat} {O : Word → Bool} {p : OTMProgram n}
    {a b z : OTMConfig n} {k₁ k₂ : Nat} {qs₁ qs₂ : List Word}
    (h₁ : OTMSeg O p a k₁ b qs₁) (h₂ : OTMRun O p b k₂ z qs₂) :
    OTMRun O p a (k₁ + k₂) z (qs₁ ++ qs₂) := by
  induction h₁ with
  | refl =>
    rw [Nat.zero_add, List.nil_append]
    exact h₂
  | @step x y e k qopt qs hs _ ih =>
    have hadd : k + 1 + k₂ = (k + k₂) + 1 := by omega
    rw [hadd]
    cases qopt with
    | none => exact .advance hs (ih h₂)
    | some w => exact .advance hs (ih h₂)

/-- Total fuel-bounded oracle-TM tracer returning `(haltedCfg?, stepsUsed, queriedWords)`. -/
def otmTrace {n : Nat} (O : Word → Bool) (p : OTMProgram n) :
    Nat → OTMConfig n → Option (OTMConfig n) × Nat × List Word
  | 0, c =>
    match otmStep O p c with
    | none => (some c, 0, [])
    | some _ => (none, 0, [])
  | t + 1, c =>
    match otmStep O p c with
    | none => (some c, 0, [])
    | some (d, qopt) =>
      let r := otmTrace O p t d
      (r.1, r.2.1 + 1, match qopt with | none => r.2.2 | some w => w :: r.2.2)

theorem otmTrace_steps_le {n : Nat} (O : Word → Bool) (p : OTMProgram n) :
    ∀ (fuel : Nat) (c : OTMConfig n),
      (otmTrace O p fuel c).2.1 ≤ fuel ∧
      (otmTrace O p fuel c).2.2.length ≤ (otmTrace O p fuel c).2.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro c
    unfold otmTrace
    cases otmStep O p c with
    | none => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
    | some _ => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | succ t ih =>
    intro c
    unfold otmTrace
    cases hst : otmStep O p c with
    | none => exact ⟨Nat.zero_le _, Nat.le_refl 0⟩
    | some dq =>
      rcases dq with ⟨d, qopt⟩
      obtain ⟨hs, hq⟩ := ih d
      cases qopt with
      | none =>
        dsimp only
        exact ⟨by omega, by omega⟩
      | some w =>
        dsimp only
        rw [List.length_cons]
        exact ⟨by omega, by omega⟩

theorem otmRun_trace {n : Nat} {O : Word → Bool} {p : OTMProgram n}
    {c z : OTMConfig n} {k : Nat} {qs : List Word}
    (hrun : OTMRun O p c k z qs) :
    ∀ fuel, k ≤ fuel → otmTrace O p fuel c = (some z, k, qs) := by
  induction hrun with
  | @stop c hstop =>
    intro fuel _
    cases fuel with
    | zero => simp [otmTrace, hstop]
    | succ t => simp [otmTrace, hstop]
  | @advance c d z k qopt qs hstep _ ih =>
    intro fuel hle
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero k hle)
    | succ t =>
      have hrec := ih t (by omega)
      simp only [otmTrace, hstep, hrec]

/-- Exact oracle locality of `otmTrace` (holds both on halting and on timed-out traces). -/
theorem otmTrace_agree {n : Nat} (O₁ O₂ : Word → Bool) (p : OTMProgram n) :
    ∀ (fuel : Nat) (c : OTMConfig n),
      (∀ q ∈ (otmTrace O₁ p fuel c).2.2, O₁ q = O₂ q) →
      otmTrace O₁ p fuel c = otmTrace O₂ p fuel c := by
  intro fuel
  induction fuel with
  | zero =>
    intro c _
    unfold otmTrace otmStep
    cases hp : p c.q c.head with
    | none => rfl
    | some instr =>
      cases instr with
      | tape q' s => cases s <;> rfl
      | writeOracle q' b => rfl
      | clearOracle q' => rfl
      | query qYes qNo => rfl
  | succ t ih =>
    intro c hag
    unfold otmTrace at hag ⊢
    unfold otmStep at hag ⊢
    cases hp : p c.q c.head with
    | none =>
      rfl
    | some instr =>
      cases instr with
      | tape q' s =>
        cases s with
        | write b =>
          simp only [hp] at hag ⊢
          rw [ih _ hag]
        | moveLeft =>
          simp only [hp] at hag ⊢
          rw [ih _ hag]
        | moveRight =>
          simp only [hp] at hag ⊢
          rw [ih _ hag]
      | writeOracle q' b =>
        simp only [hp] at hag ⊢
        rw [ih _ hag]
      | clearOracle q' =>
        simp only [hp] at hag ⊢
        rw [ih _ hag]
      | query qYes qNo =>
        simp only [hp] at hag ⊢
        have hq : O₁ c.oracle.reverse = O₂ c.oracle.reverse :=
          hag c.oracle.reverse (List.mem_cons_self ..)
        have htail : ∀ q ∈ (otmTrace O₁ p t
            ⟨if O₁ c.oracle.reverse then qYes else qNo, c.head, c.left, c.right, []⟩).2.2,
            O₁ q = O₂ q :=
          fun q hqm => hag q (List.mem_cons_of_mem _ hqm)
        have hrec := ih _ htail
        rw [← hq, hrec]

/-- Relativized state-based polynomial-time decider, extending `StandardTapeClasses.StateDecider`. -/
def OracleDecider {n : Nat} (O : Word → Bool) (p : OTMProgram n)
    (start : Fin n) (accept : Fin n → Bool) (bound : Nat → Nat) (lang : Word → Prop) : Prop :=
  ∀ w, ∃ z k qs, OTMRun O p (otmInit start w) k z qs ∧ k ≤ bound w.length ∧ (lang w ↔ accept z.q = true)

/-- Relativized `P^O` for unbounded-loop oracle Turing machines. -/
def OracleP (O : Word → Bool) (lang : Word → Prop) : Prop :=
  ∃ (n : Nat) (p : OTMProgram n) (start : Fin n) (accept : Fin n → Bool) (c d : Nat),
    OracleDecider O p start accept (fun m => c * (m + 1) ^ d) lang

/-- Relativized `NP^O` using the same `tpair` witness encoding as `StandardTapeClasses.StandardNP`. -/
def OracleNP (O : Word → Bool) (lang : Word → Prop) : Prop :=
  ∃ (c d : Nat) (v : Word → Prop),
    OracleP O v ∧ ∀ x, lang x ↔ ∃ y, y.length ≤ c * (x.length + 1) ^ d ∧ v (tpair x y)

/-- Relativized `P^O = NP^O`. -/
def OraclePEqualsNP (O : Word → Bool) : Prop :=
  ∀ lang, OracleNP O lang → OracleP O lang

/-! ## Part 2. Conservative Embedding & Exact Equivalence at the Empty Oracle (`DER-16233`) -/

def embedProgram {n : Nat} (p : Program n) : OTMProgram n :=
  fun q a => (p q a).map fun pair => OTMInstr.tape pair.1 pair.2

private def liftCfg {n : Nat} (c : Config n) : OTMConfig n :=
  ⟨c.q, c.head, c.left, c.right, []⟩

private theorem embed_step_none {n : Nat} (O : Word → Bool) (p : Program n) (c : Config n)
    (h : step p c = none) : otmStep O (embedProgram p) (liftCfg c) = none := by
  unfold step at h
  unfold otmStep embedProgram liftCfg
  cases hp : p c.q c.head with
  | none => rfl
  | some pair =>
    rcases pair with ⟨q', s⟩
    rw [hp] at h
    cases s <;> cases h

private theorem embed_step_some {n : Nat} (O : Word → Bool) (p : Program n) (c d : Config n)
    (h : step p c = some d) : otmStep O (embedProgram p) (liftCfg c) = some (liftCfg d, none) := by
  unfold step at h
  unfold otmStep embedProgram liftCfg
  cases hp : p c.q c.head with
  | none => rw [hp] at h; cases h
  | some pair =>
    rcases pair with ⟨q', s⟩
    rw [hp] at h
    cases s with
    | write b => cases h; rfl
    | moveLeft => cases h; rfl
    | moveRight => cases h; rfl

private theorem embed_run {n : Nat} (O : Word → Bool) {p : Program n} {c z : Config n} {k : Nat}
    (h : Run p c k z) : OTMRun O (embedProgram p) (liftCfg c) k (liftCfg z) [] := by
  induction h with
  | stop hstop => exact .stop (embed_step_none O p _ hstop)
  | advance hstep _ ih => exact .advance (embed_step_some O p _ _ hstep) ih

private theorem liftCfg_ready {n : Nat} (start : Fin n) (w : Word) :
    liftCfg (ready start w 0 0) = otmInit start w := by
  unfold liftCfg ready otmInit
  simp

theorem standardP_subset_oracleP (O : Word → Bool) {lang : Word → Prop} (h : StandardP lang) :
    OracleP O lang := by
  obtain ⟨n, p, start, accept, c, d, hdec⟩ := h
  refine ⟨n, embedProgram p, start, accept, c, d, fun w => ?_⟩
  obtain ⟨z, k, hrun, hk, hiff⟩ := hdec w
  refine ⟨liftCfg z, k, [], ?_, hk, hiff⟩
  rw [← liftCfg_ready]
  exact embed_run O hrun

theorem standardNP_subset_oracleNP (O : Word → Bool) {lang : Word → Prop} (h : StandardNP lang) :
    OracleNP O lang := by
  obtain ⟨c, d, v, hv, hiff⟩ := h
  exact ⟨c, d, v, standardP_subset_oracleP O hv, hiff⟩

/-- Collapse an oracle-TM program under the empty oracle `fun _ => false` to a plain `Program n`. -/
def eraseEmptyOracle {n : Nat} (p : OTMProgram n) : Program n :=
  fun q a =>
    match p q a with
    | none => none
    | some (.tape q' s) => some (q', s)
    | some (.writeOracle q' _) => some (q', .write a)
    | some (.clearOracle q') => some (q', .write a)
    | some (.query _ qNo) => some (qNo, .write a)

private def dropOracle {n : Nat} (c : OTMConfig n) : Config n :=
  ⟨c.q, c.head, c.left, c.right⟩

private theorem eraseEmpty_step_none {n : Nat} (p : OTMProgram n) (c : OTMConfig n)
    (h : otmStep (fun _ => false) p c = none) :
    step (eraseEmptyOracle p) (dropOracle c) = none := by
  unfold otmStep at h
  unfold step eraseEmptyOracle dropOracle
  cases hp : p c.q c.head with
  | none => rfl
  | some instr =>
    rw [hp] at h
    cases instr with
    | tape q' s => cases s <;> cases h
    | writeOracle q' b => cases h
    | clearOracle q' => cases h
    | query qYes qNo => cases h

private theorem eraseEmpty_step_some {n : Nat} (p : OTMProgram n) (c d : OTMConfig n) (qopt : Option Word)
    (h : otmStep (fun _ => false) p c = some (d, qopt)) :
    step (eraseEmptyOracle p) (dropOracle c) = some (dropOracle d) := by
  unfold otmStep at h
  unfold step eraseEmptyOracle dropOracle
  cases hp : p c.q c.head with
  | none => rw [hp] at h; cases h
  | some instr =>
    rw [hp] at h
    cases instr with
    | tape q' s =>
      cases s with
      | write b => cases h; rfl
      | moveLeft => cases h; rfl
      | moveRight => cases h; rfl
    | writeOracle q' b => cases h; rfl
    | clearOracle q' => cases h; rfl
    | query qYes qNo =>
      dsimp only at h
      cases h
      rfl

private theorem eraseEmpty_run {n : Nat} {p : OTMProgram n} {c z : OTMConfig n} {k : Nat} {qs : List Word}
    (h : OTMRun (fun _ => false) p c k z qs) :
    Run (eraseEmptyOracle p) (dropOracle c) k (dropOracle z) := by
  induction h with
  | stop hstop => exact .stop (eraseEmpty_step_none p _ hstop)
  | advance hstep _ ih => exact .advance (eraseEmpty_step_some p _ _ _ hstep) ih

private theorem dropOracle_otmInit {n : Nat} (start : Fin n) (w : Word) :
    dropOracle (otmInit start w) = ready start w 0 0 := by
  unfold dropOracle otmInit ready
  simp

/-- Exact conservative extension: at the constant-`false` oracle, `OracleP` coincides identically
    with `StandardTapeClasses.StandardP` (`DER-16233`). -/
theorem oracleP_empty_iff_standardP (lang : Word → Prop) :
    OracleP (fun _ => false) lang ↔ StandardP lang := by
  constructor
  · rintro ⟨n, p, start, accept, c, d, hdec⟩
    refine ⟨n, eraseEmptyOracle p, start, accept, c, d, fun w => ?_⟩
    obtain ⟨z, k, qs, hrun, hk, hiff⟩ := hdec w
    refine ⟨dropOracle z, k, ?_, hk, hiff⟩
    rw [← dropOracle_otmInit]
    exact eraseEmpty_run hrun
  · exact standardP_subset_oracleP (fun _ => false)

/-- Exact conservative extension: at the constant-`false` oracle, `OracleNP` coincides identically
    with `StandardTapeClasses.StandardNP` (`DER-16233`). -/
theorem oracleNP_empty_iff_standardNP (lang : Word → Prop) :
    OracleNP (fun _ => false) lang ↔ StandardNP lang := by
  constructor
  · rintro ⟨c, d, v, hv, hiff⟩
    exact ⟨c, d, v, (oracleP_empty_iff_standardP v).mp hv, hiff⟩
  · exact standardNP_subset_oracleNP (fun _ => false)

/-- At the empty oracle, `OraclePEqualsNP (fun _ => false)` is identical to `StandardNP ⊆ StandardP`. -/
theorem oraclePEqualsNP_empty_iff :
    OraclePEqualsNP (fun _ => false) ↔ ∀ lang, StandardNP lang → StandardP lang := by
  constructor
  · intro h lang hnp
    exact (oracleP_empty_iff_standardP lang).mp (h lang ((oracleNP_empty_iff_standardNP lang).mpr hnp))
  · intro h lang hnp
    exact (oracleP_empty_iff_standardP lang).mpr (h lang ((oracleNP_empty_iff_standardNP lang).mp hnp))

/-! ## Part 3. Concrete 20-State Oracle-Tape Verifier for `oracleSearchLang O` -/

/-- Relativized unary-length search language: `x ∈ L_O ↔ ∃ y, |y| = |x| ∧ O y = true`. -/
def oracleSearchLang (O : Word → Bool) (x : Word) : Prop :=
  ∃ y : Word, y.length = x.length ∧ O y = true

/-- 20-state one-head oracle-TM verifier on `tpair x y = dbl x ++ true :: false :: y`:
    - States `0..6`: validate `dbl x ++ [true, false]`, copy `y` onto the oracle tape, rewind left.
    - States `7..17`: ping-pong erase 2 cells from the left (`dbl x`) and 1 cell from the right (`y`).
    - State `16`: at separator `true, false`, if right end is blank (`|x| = |y|`), query `O y`
      branching to `18` (accept) or `19` (reject). -/
def searchVerifier : OTMProgram 20 := fun q a =>
  match q.val, a with
  | 0, none => some (.tape 1 .moveRight)
  | 1, some false => some (.tape 2 .moveRight)
  | 1, some true => some (.tape 3 .moveRight)
  | 2, some false => some (.tape 1 .moveRight)
  | 3, some true => some (.tape 1 .moveRight)
  | 3, some false => some (.tape 4 .moveRight)
  | 4, some b => some (.writeOracle 5 b)
  | 4, none => some (.tape 6 .moveLeft)
  | 5, _ => some (.tape 4 .moveRight)
  | 6, some _ => some (.tape 6 .moveLeft)
  | 6, none => some (.tape 7 .moveRight)
  | 7, some false => some (.tape 8 (.write none))
  | 7, some true => some (.tape 9 (.write none))
  | 8, _ => some (.tape 10 .moveRight)
  | 9, _ => some (.tape 12 .moveRight)
  | 10, some false => some (.tape 11 (.write none))
  | 11, _ => some (.tape 13 .moveRight)
  | 12, some true => some (.tape 11 (.write none))
  | 12, some false => some (.tape 16 .moveRight)
  | 13, some _ => some (.tape 13 .moveRight)
  | 13, none => some (.tape 14 .moveLeft)
  | 14, some _ => some (.tape 15 (.write none))
  | 15, _ => some (.tape 17 .moveLeft)
  | 16, none => some (.query 18 19)
  | 17, some _ => some (.tape 17 .moveLeft)
  | 17, none => some (.tape 7 .moveRight)
  | _, _ => none

def searchAccept : Fin 20 → Bool := fun q => q == 18

private def activeCfg (q : Fin 20) (l : Nat) (active : Word) (r : Nat) (ora : Word) : OTMConfig 20 :=
  let cells := active.map some ++ List.replicate r none
  ⟨q, cells.headD none, List.replicate l none, cells.tail, ora⟩

private theorem headD_replicate_none (r : Nat) :
    (List.replicate r (none : Cell)).headD none = none := by
  cases r <;> rfl

private theorem tail_replicate_none (r : Nat) :
    (List.replicate r (none : Cell)).tail = List.replicate (r - 1) none := by
  cases r <;> rfl

private theorem headD_map_some_cons (b : Bool) (u : Word) (rest : List Cell) :
    ((b :: u).map some ++ rest).headD none = some b := rfl

private theorem tail_map_some_cons (b : Bool) (u : Word) (rest : List Cell) :
    ((b :: u).map some ++ rest).tail = u.map some ++ rest := rfl

/-- Generic left-rewind loop for state `6` or `17`: moves left across `v.map some`, hits the first
    `none` in `List.replicate (l + 1) none`, and steps right into state `7`. -/
private theorem rewindLeft_seg (O : Word → Bool) (qRew : Fin 20)
    (hq_some : ∀ b : Bool, searchVerifier qRew (some b) = some (.tape qRew .moveLeft))
    (hq_none : searchVerifier qRew none = some (.tape 7 .moveRight)) :
    ∀ (v : Word) (l : Nat) (acc : List Cell) (ora : Word),
      OTMSeg O searchVerifier
        ⟨qRew, (v.map some ++ List.replicate (l + 1) none).headD none,
          (v.map some ++ List.replicate (l + 1) none).tail, acc, ora⟩
        (v.length + 1)
        ⟨7, (v.reverse.map some ++ acc).headD none,
          List.replicate (l + 1) none,
          (v.reverse.map some ++ acc).tail, ora⟩
        [] := by
  intro v
  induction v with
  | nil =>
    intro l acc ora
    simp only [List.map_nil, List.nil_append, List.length_nil, Nat.zero_add,
      List.replicate_succ, List.headD_cons, List.tail_cons, List.reverse_nil]
    have hst : otmStep O searchVerifier ⟨qRew, none, List.replicate l none, acc, ora⟩ =
        some (⟨7, acc.headD none, none :: List.replicate l none, acc.tail, ora⟩, none) := by
      unfold otmStep; rw [hq_none]
    exact .step hst (.refl _)
  | cons b v ih =>
    intro l acc ora
    simp only [List.map_cons, List.cons_append, List.headD_cons, List.tail_cons]
    have hst : otmStep O searchVerifier
        ⟨qRew, some b, v.map some ++ List.replicate (l + 1) none, acc, ora⟩ =
        some (⟨qRew, (v.map some ++ List.replicate (l + 1) none).headD none,
          (v.map some ++ List.replicate (l + 1) none).tail, some b :: acc, ora⟩, none) := by
      unfold otmStep; rw [hq_some b]
    have hrec := ih l (some b :: acc) ora
    have hrev : ((b :: v).reverse.map some ++ acc) = (v.reverse.map some ++ (some b :: acc)) := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    have hlen : (b :: v).length + 1 = (v.length + 1) + 1 := by simp [List.length_cons]
    rw [hlen, hrev]
    exact .step hst hrec

/-- Right-scan loop for state `13`: walks right over `u.map some` onto the right boundary `none`. -/
private theorem scanRight_seg (O : Word → Bool) :
    ∀ (u : Word) (left : List Cell) (r : Nat) (ora : Word),
      OTMSeg O searchVerifier
        ⟨13, (u.map some ++ List.replicate r none).headD none,
          left, (u.map some ++ List.replicate r none).tail, ora⟩
        u.length
        ⟨13, none, u.reverse.map some ++ left, List.replicate (r - 1) none, ora⟩
        [] := by
  intro u
  induction u with
  | nil =>
    intro left r ora
    simp only [List.map_nil, List.nil_append, List.length_nil, List.reverse_nil,
      headD_replicate_none, tail_replicate_none]
    exact .refl _
  | cons b u ih =>
    intro left r ora
    simp only [List.map_cons, List.cons_append, List.headD_cons, List.tail_cons]
    have hst : otmStep O searchVerifier
        ⟨13, some b, left, u.map some ++ List.replicate r none, ora⟩ =
        some (⟨13, (u.map some ++ List.replicate r none).headD none,
          some b :: left, (u.map some ++ List.replicate r none).tail, ora⟩, none) := rfl
    have hrec := ih (some b :: left) r ora
    have hrev : (b :: u).reverse.map some ++ left = u.reverse.map some ++ (some b :: left) := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    rw [List.length_cons, hrev]
    exact .step hst hrec

/-- Copy-`y` loop for states `4, 5`: copies every bit of `y` onto `ora` and steps back left to `6`. -/
private theorem copyY_seg (O : Word → Bool) :
    ∀ (y : Word) (left : List Cell) (ora : Word),
      OTMSeg O searchVerifier
        ⟨4, (y.map some).headD none, left, (y.map some).tail, ora⟩
        (2 * y.length + 1)
        ⟨6, (y.reverse.map some ++ left).headD none,
          (y.reverse.map some ++ left).tail, [none], y.reverse ++ ora⟩
        [] := by
  intro y
  induction y with
  | nil =>
    intro left ora
    simp only [List.map_nil, List.headD_nil, List.tail_nil, List.length_nil,
      Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.nil_append]
    have hst : otmStep O searchVerifier ⟨4, none, left, [], ora⟩ =
        some (⟨6, left.headD none, left.tail, [none], ora⟩, none) := rfl
    exact .step hst (.refl _)
  | cons b y ih =>
    intro left ora
    simp only [List.map_cons, List.headD_cons, List.tail_cons]
    have hst1 : otmStep O searchVerifier ⟨4, some b, left, y.map some, ora⟩ =
        some (⟨5, some b, left, y.map some, b :: ora⟩, none) := rfl
    have hst2 : otmStep O searchVerifier ⟨5, some b, left, y.map some, b :: ora⟩ =
        some (⟨4, (y.map some).headD none, some b :: left, (y.map some).tail, b :: ora⟩, none) := rfl
    have hrec := ih (some b :: left) (b :: ora)
    have hrev1 : (b :: y).reverse.map some ++ left = y.reverse.map some ++ (some b :: left) := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    have hrev2 : (b :: y).reverse ++ ora = y.reverse ++ (b :: ora) := by
      simp [List.reverse_cons, List.append_assoc]
    have hlen : 2 * (b :: y).length + 1 = ((2 * y.length + 1) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hlen, hrev1, hrev2]
    exact .step hst1 (.step hst2 hrec)

private theorem split_snoc : ∀ (w : Word), w ≠ [] → ∃ mid last, w = mid ++ [last]
  | [], h => absurd rfl h
  | [b], _ => ⟨[], b, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨mid, last, heq⟩ := split_snoc (b :: rest) (by intro h; cases h)
    exact ⟨a :: mid, last, by rw [heq]; rfl⟩

/-- Fuel-driven structural specification of Phase 2 ping-pong acceptance (zero well-founded
    recursion, zero `Classical.choice`). -/
def matchActiveFuel : Nat → Word → Bool
  | 0, _ => false
  | fuel + 1, w =>
    match w with
    | [] => false
    | [_] => false
    | [a, b] => a && !b
    | a :: b :: c :: cs =>
      if a == b then matchActiveFuel fuel (c :: cs).dropLast else false

def matchActive (w : Word) : Bool :=
  matchActiveFuel (w.length + 1) w

private theorem matchActiveFuel_eq :
    ∀ (f₁ f₂ : Nat) (w : Word), w.length < f₁ → w.length < f₂ →
      matchActiveFuel f₁ w = matchActiveFuel f₂ w := by
  intro f₁
  induction f₁ with
  | zero => intro _ w h1; exact False.elim (Nat.not_lt_zero _ h1)
  | succ f₁ ih =>
    intro f₂ w h1 h2
    cases f₂ with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ f₂ =>
      match w with
      | [] => rfl
      | [_] => rfl
      | [a, b] => rfl
      | a :: b :: c :: cs =>
        unfold matchActiveFuel
        dsimp only
        cases hab : (a == b) with
        | false => rfl
        | true =>
          simp only [if_true]
          have hdl := List.length_dropLast (xs := c :: cs)
          simp only [List.length_cons] at h1 h2 hdl
          exact ih f₂ (c :: cs).dropLast (by omega) (by omega)

private theorem dropLast_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      show a :: ((b :: ys) ++ [x]).dropLast = a :: b :: ys
      rw [ih]

private theorem matchActive_nil : matchActive [] = false := rfl
private theorem matchActive_singleton (b : Bool) : matchActive [b] = false := by cases b <;> rfl
private theorem matchActive_tf : matchActive [true, false] = true := rfl
private theorem matchActive_ft (rest : Word) : matchActive (false :: true :: rest) = false := by
  cases rest <;> rfl
private theorem matchActive_ff : matchActive [false, false] = false := rfl
private theorem matchActive_tt : matchActive [true, true] = false := rfl
private theorem matchActive_tf_cons (c : Bool) (rest : Word) :
    matchActive (true :: false :: c :: rest) = false := rfl

private theorem matchActive_step_eq (b : Bool) (mid : Word) (last : Bool) :
    matchActive (b :: b :: (mid ++ [last])) = matchActive mid := by
  cases h : (mid ++ [last]) with
  | nil =>
    have := List.length_append (as := mid) (bs := [last])
    rw [h] at this
    exact absurd this.symm (Nat.succ_ne_zero _)
  | cons c cs =>
    unfold matchActive
    have hbb : (b == b) = true := by cases b <;> rfl
    change matchActiveFuel ((b :: b :: c :: cs).length + 1) (b :: b :: c :: cs) = _
    unfold matchActiveFuel
    dsimp only
    rw [if_pos hbb]
    have hdrop : (c :: cs).dropLast = mid := by
      rw [← h]; exact dropLast_append_singleton mid last
    rw [hdrop]
    have hlen : mid.length < (b :: b :: c :: cs).length := by
      have h1 : (c :: cs).length = mid.length + 1 := by rw [← h, List.length_append]; rfl
      simp only [List.length_cons] at h1 ⊢
      omega
    exact matchActiveFuel_eq _ _ mid hlen (Nat.lt_succ_self _)

/-- Phase 2 termination, quadratic step bound, and exact verdict on EVERY `active : Word`. -/
private theorem phase2_run (O : Word → Bool) :
    ∀ (m : Nat) (active : Word), active.length ≤ m →
      ∀ (l r : Nat) (ora : Word),
        ∃ z k qs,
          OTMRun O searchVerifier (activeCfg 7 (l + 1) active r ora) k z qs ∧
          k ≤ 5 * (active.length + 1) * (active.length + 1) ∧
          (searchAccept z.q = true ↔ matchActive active = true ∧ O ora.reverse = true) := by
  intro m
  induction m with
  | zero =>
    intro active hlen l r ora
    have hnil : active = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    refine ⟨activeCfg 7 (l + 1) [] r ora, 0, [], .stop ?_, Nat.zero_le _, ?_⟩
    · unfold activeCfg otmStep
      simp only [List.map_nil, List.nil_append, headD_replicate_none]
      rfl
    · constructor
      · intro h; exact Bool.noConfusion h
      · intro h; rw [matchActive_nil] at h; exact Bool.noConfusion h.1
  | succ m ih =>
    intro active hlen l r ora
    match active with
    | [] =>
      refine ⟨activeCfg 7 (l + 1) [] r ora, 0, [], .stop ?_, Nat.zero_le _, ?_⟩
      · unfold activeCfg otmStep
        simp only [List.map_nil, List.nil_append, headD_replicate_none]
        rfl
      · constructor
        · intro h; exact Bool.noConfusion h
        · intro h; rw [matchActive_nil] at h; exact Bool.noConfusion h.1
    | [b] =>
      cases b with
      | false =>
        let c1 : OTMConfig 20 := ⟨8, none, List.replicate (l + 1) none, List.replicate r none, ora⟩
        let c2 : OTMConfig 20 := ⟨10, none, List.replicate (l + 2) none, List.replicate (r - 1) none, ora⟩
        have hs1 : otmStep O searchVerifier (activeCfg 7 (l + 1) [false] r ora) = some (c1, none) := rfl
        have hs2 : otmStep O searchVerifier c1 = some (c2, none) := by
          unfold otmStep c1 c2
          simp only [searchVerifier, headD_replicate_none, tail_replicate_none]
          rfl
        have hstop : otmStep O searchVerifier c2 = none := rfl
        refine ⟨c2, 2, [], .advance hs1 (.advance hs2 (.stop hstop)), by decide, ?_⟩
        constructor
        · intro h; exact Bool.noConfusion h
        · intro h; rw [matchActive_singleton] at h; exact Bool.noConfusion h.1
      | true =>
        let c1 : OTMConfig 20 := ⟨9, none, List.replicate (l + 1) none, List.replicate r none, ora⟩
        let c2 : OTMConfig 20 := ⟨12, none, List.replicate (l + 2) none, List.replicate (r - 1) none, ora⟩
        have hs1 : otmStep O searchVerifier (activeCfg 7 (l + 1) [true] r ora) = some (c1, none) := rfl
        have hs2 : otmStep O searchVerifier c1 = some (c2, none) := by
          unfold otmStep c1 c2
          simp only [searchVerifier, headD_replicate_none, tail_replicate_none]
          rfl
        have hstop : otmStep O searchVerifier c2 = none := rfl
        refine ⟨c2, 2, [], .advance hs1 (.advance hs2 (.stop hstop)), by decide, ?_⟩
        constructor
        · intro h; exact Bool.noConfusion h
        · intro h; rw [matchActive_singleton] at h; exact Bool.noConfusion h.1
    | false :: true :: rest =>
      let c1 : OTMConfig 20 := ⟨8, none, List.replicate (l + 1) none, some true :: (rest.map some ++ List.replicate r none), ora⟩
      let c2 : OTMConfig 20 := ⟨10, some true, List.replicate (l + 2) none, rest.map some ++ List.replicate r none, ora⟩
      have hs1 : otmStep O searchVerifier (activeCfg 7 (l + 1) (false :: true :: rest) r ora) = some (c1, none) := rfl
      have hs2 : otmStep O searchVerifier c1 = some (c2, none) := rfl
      have hstop : otmStep O searchVerifier c2 = none := rfl
      refine ⟨c2, 2, [], .advance hs1 (.advance hs2 (.stop hstop)), ?_, ?_⟩
      · have hge : 1 ≤ (false :: true :: rest).length + 1 := by simp
        have hsq : 1 ≤ ((false :: true :: rest).length + 1) * ((false :: true :: rest).length + 1) :=
          Nat.mul_pos hge hge
        rw [Nat.mul_assoc]
        omega
      · constructor
        · intro h; exact Bool.noConfusion h
        · intro h; rw [matchActive_ft] at h; exact Bool.noConfusion h.1
    | true :: false :: [] =>
      let c1 : OTMConfig 20 := ⟨9, none, List.replicate (l + 1) none, some false :: List.replicate r none, ora⟩
      let c2 : OTMConfig 20 := ⟨12, some false, List.replicate (l + 2) none, List.replicate r none, ora⟩
      let c3 : OTMConfig 20 := ⟨16, none, some false :: List.replicate (l + 2) none, List.replicate (r - 1) none, ora⟩
      let c4 : OTMConfig 20 := ⟨if O ora.reverse then 18 else 19, none, some false :: List.replicate (l + 2) none, List.replicate (r - 1) none, []⟩
      have hs1 : otmStep O searchVerifier (activeCfg 7 (l + 1) [true, false] r ora) = some (c1, none) := rfl
      have hs2 : otmStep O searchVerifier c1 = some (c2, none) := rfl
      have hs3 : otmStep O searchVerifier c2 = some (c3, none) := by
        change some (⟨16, (List.replicate r none).headD none,
          some false :: List.replicate (l + 2) none, (List.replicate r none).tail, ora⟩, none) = some (c3, none)
        rw [headD_replicate_none, tail_replicate_none]
      have hs4 : otmStep O searchVerifier c3 = some (c4, some ora.reverse) := rfl
      have hstop : otmStep O searchVerifier c4 = none := by
        unfold otmStep c4; cases O ora.reverse <;> rfl
      refine ⟨c4, 4, [ora.reverse], .advance hs1 (.advance hs2 (.advance hs3 (.advance hs4 (.stop hstop)))),
        by decide, ?_⟩
      rw [matchActive_tf]
      change searchAccept (if O ora.reverse then 18 else 19) = true ↔ true = true ∧ O ora.reverse = true
      cases O ora.reverse <;> decide
    | true :: false :: c :: rest =>
      let c1 : OTMConfig 20 := ⟨9, none, List.replicate (l + 1) none, some false :: some c :: (rest.map some ++ List.replicate r none), ora⟩
      let c2 : OTMConfig 20 := ⟨12, some false, List.replicate (l + 2) none, some c :: (rest.map some ++ List.replicate r none), ora⟩
      let c3 : OTMConfig 20 := ⟨16, some c, some false :: List.replicate (l + 2) none, rest.map some ++ List.replicate r none, ora⟩
      have hs1 : otmStep O searchVerifier (activeCfg 7 (l + 1) (true :: false :: c :: rest) r ora) = some (c1, none) := rfl
      have hs2 : otmStep O searchVerifier c1 = some (c2, none) := rfl
      have hs3 : otmStep O searchVerifier c2 = some (c3, none) := rfl
      have hstop : otmStep O searchVerifier c3 = none := rfl
      refine ⟨c3, 3, [], .advance hs1 (.advance hs2 (.advance hs3 (.stop hstop))), ?_, ?_⟩
      · have hge : 1 ≤ (true :: false :: c :: rest).length + 1 := by simp
        have hsq : 1 ≤ ((true :: false :: c :: rest).length + 1) * ((true :: false :: c :: rest).length + 1) :=
          Nat.mul_pos hge hge
        rw [Nat.mul_assoc]
        omega
      · constructor
        · intro h; exact Bool.noConfusion h
        · intro h; rw [matchActive_tf_cons] at h; exact Bool.noConfusion h.1
    | false :: false :: rest =>
      let c1 : OTMConfig 20 := ⟨8, none, List.replicate (l + 1) none, some false :: (rest.map some ++ List.replicate r none), ora⟩
      let c2 : OTMConfig 20 := ⟨10, some false, List.replicate (l + 2) none, rest.map some ++ List.replicate r none, ora⟩
      let c3 : OTMConfig 20 := ⟨11, none, List.replicate (l + 2) none, rest.map some ++ List.replicate r none, ora⟩
      let c4 : OTMConfig 20 := ⟨13, (rest.map some ++ List.replicate r none).headD none,
        List.replicate (l + 3) none, (rest.map some ++ List.replicate r none).tail, ora⟩
      have hs1 : otmStep O searchVerifier (activeCfg 7 (l + 1) (false :: false :: rest) r ora) = some (c1, none) := rfl
      have hs2 : otmStep O searchVerifier c1 = some (c2, none) := rfl
      have hs3 : otmStep O searchVerifier c2 = some (c3, none) := rfl
      have hs4 : otmStep O searchVerifier c3 = some (c4, none) := rfl
      cases rest with
      | nil =>
        let c5 : OTMConfig 20 := ⟨14, none, List.replicate (l + 2) none, none :: List.replicate (r - 1) none, ora⟩
        have hs5 : otmStep O searchVerifier c4 = some (c5, none) := by
          unfold otmStep c4 c5
          simp only [List.map_nil, List.nil_append, headD_replicate_none, tail_replicate_none]
          rfl
        have hstop : otmStep O searchVerifier c5 = none := rfl
        refine ⟨c5, 5, [], .advance hs1 (.advance hs2 (.advance hs3 (.advance hs4 (.advance hs5 (.stop hstop))))),
          by decide, ?_⟩
        constructor
        · intro h; exact Bool.noConfusion h
        · intro h; rw [matchActive_ff] at h; exact Bool.noConfusion h.1
      | cons x xs =>
        obtain ⟨mid, last, hsplit⟩ := split_snoc (x :: xs) (by intro h; cases h)
        have hmid_le : mid.length ≤ m := by
          have h1 : (x :: xs).length = mid.length + 1 := by rw [hsplit, List.length_append]; rfl
          simp only [List.length_cons] at hlen h1
          omega
        have hseg_scan := scanRight_seg O (mid ++ [last]) (List.replicate (l + 3) none) r ora
        have hrev_eq : (mid ++ [last]).reverse.map some ++ List.replicate (l + 3) none =
            some last :: (mid.reverse.map some ++ List.replicate (l + 3) none) := by
          simp [List.reverse_append]
        rw [hrev_eq] at hseg_scan
        have hs_13_14 : otmStep O searchVerifier
            ⟨13, none, some last :: (mid.reverse.map some ++ List.replicate (l + 3) none),
              List.replicate (r - 1) none, ora⟩ =
            some (⟨14, some last, mid.reverse.map some ++ List.replicate (l + 3) none,
              List.replicate (r - 1 + 1) none, ora⟩, none) := rfl
        have hs_14_15 : otmStep O searchVerifier
            ⟨14, some last, mid.reverse.map some ++ List.replicate (l + 3) none,
              List.replicate (r - 1 + 1) none, ora⟩ =
            some (⟨15, none, mid.reverse.map some ++ List.replicate (l + 3) none,
              List.replicate (r - 1 + 1) none, ora⟩, none) := rfl
        have hs_15_17 : otmStep O searchVerifier
            ⟨15, none, mid.reverse.map some ++ List.replicate (l + 3) none,
              List.replicate (r - 1 + 1) none, ora⟩ =
            some (⟨17, (mid.reverse.map some ++ List.replicate (l + 3) none).headD none,
              (mid.reverse.map some ++ List.replicate (l + 3) none).tail,
              List.replicate (r - 1 + 2) none, ora⟩, none) := rfl
        have hseg_rew := rewindLeft_seg O 17 (fun _ => rfl) rfl mid.reverse (l + 2)
          (List.replicate (r - 1 + 2) none) ora
        rw [List.reverse_reverse] at hseg_rew
        have hseg_round : OTMSeg O searchVerifier
            (activeCfg 7 (l + 1) (false :: false :: (x :: xs)) r ora)
            (4 + ((mid ++ [last]).length + (3 + (mid.reverse.length + 1))))
            (activeCfg 7 (l + 3) mid (r - 1 + 2) ora) [] := by
          have hp1 : OTMSeg O searchVerifier (activeCfg 7 (l + 1) (false :: false :: (x :: xs)) r ora) 4 c4 [] :=
            .step hs1 (.step hs2 (.step hs3 (.step hs4 (.refl c4))))
          have hp2 : OTMSeg O searchVerifier c4 (mid ++ [last]).length
              ⟨13, none, some last :: (mid.reverse.map some ++ List.replicate (l + 3) none),
                List.replicate (r - 1) none, ora⟩ [] := by
            have hc4 : c4 = ⟨13, ((mid ++ [last]).map some ++ List.replicate r none).headD none,
                List.replicate (l + 3) none, ((mid ++ [last]).map some ++ List.replicate r none).tail, ora⟩ := by
              unfold c4; rw [← hsplit]
            rw [hc4]; exact hseg_scan
          have hp3 : OTMSeg O searchVerifier
              ⟨13, none, some last :: (mid.reverse.map some ++ List.replicate (l + 3) none),
                List.replicate (r - 1) none, ora⟩
              (3 + (mid.reverse.length + 1))
              (activeCfg 7 (l + 3) mid (r - 1 + 2) ora) [] := by
            have h3 : OTMSeg O searchVerifier
                ⟨13, none, some last :: (mid.reverse.map some ++ List.replicate (l + 3) none),
                  List.replicate (r - 1) none, ora⟩ 3
                ⟨17, (mid.reverse.map some ++ List.replicate (l + 3) none).headD none,
                  (mid.reverse.map some ++ List.replicate (l + 3) none).tail,
                  List.replicate (r - 1 + 2) none, ora⟩ [] :=
              .step hs_13_14 (.step hs_14_15 (.step hs_15_17 (.refl _)))
            simpa only [List.nil_append, activeCfg] using otmSeg_trans h3 hseg_rew
          simpa only [List.nil_append] using otmSeg_trans hp1 (otmSeg_trans hp2 hp3)
        obtain ⟨z, k, qs, hrun, hk, hiff⟩ := ih mid hmid_le (l + 2) (r - 1 + 2) ora
        refine ⟨z, (4 + ((mid ++ [last]).length + (3 + (mid.reverse.length + 1)))) + k, qs,
          by simpa only [List.nil_append] using otmSeg_to_run hseg_round hrun, ?_, ?_⟩
        · have hlen_eq : (false :: false :: x :: xs).length = mid.length + 3 := by
            rw [List.length_cons, List.length_cons, hsplit, List.length_append]; rfl
          have hml : (mid ++ [last]).length = mid.length + 1 := by rw [List.length_append]; rfl
          have hrl : mid.reverse.length = mid.length := List.length_reverse
          rw [hlen_eq, hml, hrl]
          have hexp : 5 * (mid.length + 3 + 1) * (mid.length + 3 + 1) =
              5 * (mid.length + 1) * (mid.length + 1) + 30 * mid.length + 75 := by
            have h1 : mid.length + 3 + 1 = (mid.length + 1) + 3 := by omega
            rw [h1]
            simp only [Nat.mul_add, Nat.add_mul]
            omega
          omega
        · rw [hsplit, matchActive_step_eq]
          exact hiff
    | true :: true :: rest =>
      let c1 : OTMConfig 20 := ⟨9, none, List.replicate (l + 1) none, some true :: (rest.map some ++ List.replicate r none), ora⟩
      let c2 : OTMConfig 20 := ⟨12, some true, List.replicate (l + 2) none, rest.map some ++ List.replicate r none, ora⟩
      let c3 : OTMConfig 20 := ⟨11, none, List.replicate (l + 2) none, rest.map some ++ List.replicate r none, ora⟩
      let c4 : OTMConfig 20 := ⟨13, (rest.map some ++ List.replicate r none).headD none,
        List.replicate (l + 3) none, (rest.map some ++ List.replicate r none).tail, ora⟩
      have hs1 : otmStep O searchVerifier (activeCfg 7 (l + 1) (true :: true :: rest) r ora) = some (c1, none) := rfl
      have hs2 : otmStep O searchVerifier c1 = some (c2, none) := rfl
      have hs3 : otmStep O searchVerifier c2 = some (c3, none) := rfl
      have hs4 : otmStep O searchVerifier c3 = some (c4, none) := rfl
      cases rest with
      | nil =>
        let c5 : OTMConfig 20 := ⟨14, none, List.replicate (l + 2) none, none :: List.replicate (r - 1) none, ora⟩
        have hs5 : otmStep O searchVerifier c4 = some (c5, none) := by
          unfold otmStep c4 c5
          simp only [List.map_nil, List.nil_append, headD_replicate_none, tail_replicate_none]
          rfl
        have hstop : otmStep O searchVerifier c5 = none := rfl
        refine ⟨c5, 5, [], .advance hs1 (.advance hs2 (.advance hs3 (.advance hs4 (.advance hs5 (.stop hstop))))),
          by decide, ?_⟩
        constructor
        · intro h; exact Bool.noConfusion h
        · intro h; rw [matchActive_tt] at h; exact Bool.noConfusion h.1
      | cons x xs =>
        obtain ⟨mid, last, hsplit⟩ := split_snoc (x :: xs) (by intro h; cases h)
        have hmid_le : mid.length ≤ m := by
          have h1 : (x :: xs).length = mid.length + 1 := by rw [hsplit, List.length_append]; rfl
          simp only [List.length_cons] at hlen h1
          omega
        have hseg_scan := scanRight_seg O (mid ++ [last]) (List.replicate (l + 3) none) r ora
        have hrev_eq : (mid ++ [last]).reverse.map some ++ List.replicate (l + 3) none =
            some last :: (mid.reverse.map some ++ List.replicate (l + 3) none) := by
          simp [List.reverse_append]
        rw [hrev_eq] at hseg_scan
        have hs_13_14 : otmStep O searchVerifier
            ⟨13, none, some last :: (mid.reverse.map some ++ List.replicate (l + 3) none),
              List.replicate (r - 1) none, ora⟩ =
            some (⟨14, some last, mid.reverse.map some ++ List.replicate (l + 3) none,
              List.replicate (r - 1 + 1) none, ora⟩, none) := rfl
        have hs_14_15 : otmStep O searchVerifier
            ⟨14, some last, mid.reverse.map some ++ List.replicate (l + 3) none,
              List.replicate (r - 1 + 1) none, ora⟩ =
            some (⟨15, none, mid.reverse.map some ++ List.replicate (l + 3) none,
              List.replicate (r - 1 + 1) none, ora⟩, none) := rfl
        have hs_15_17 : otmStep O searchVerifier
            ⟨15, none, mid.reverse.map some ++ List.replicate (l + 3) none,
              List.replicate (r - 1 + 1) none, ora⟩ =
            some (⟨17, (mid.reverse.map some ++ List.replicate (l + 3) none).headD none,
              (mid.reverse.map some ++ List.replicate (l + 3) none).tail,
              List.replicate (r - 1 + 2) none, ora⟩, none) := rfl
        have hseg_rew := rewindLeft_seg O 17 (fun _ => rfl) rfl mid.reverse (l + 2)
          (List.replicate (r - 1 + 2) none) ora
        rw [List.reverse_reverse] at hseg_rew
        have hseg_round : OTMSeg O searchVerifier
            (activeCfg 7 (l + 1) (true :: true :: (x :: xs)) r ora)
            (4 + ((mid ++ [last]).length + (3 + (mid.reverse.length + 1))))
            (activeCfg 7 (l + 3) mid (r - 1 + 2) ora) [] := by
          have hp1 : OTMSeg O searchVerifier (activeCfg 7 (l + 1) (true :: true :: (x :: xs)) r ora) 4 c4 [] :=
            .step hs1 (.step hs2 (.step hs3 (.step hs4 (.refl c4))))
          have hp2 : OTMSeg O searchVerifier c4 (mid ++ [last]).length
              ⟨13, none, some last :: (mid.reverse.map some ++ List.replicate (l + 3) none),
                List.replicate (r - 1) none, ora⟩ [] := by
            have hc4 : c4 = ⟨13, ((mid ++ [last]).map some ++ List.replicate r none).headD none,
                List.replicate (l + 3) none, ((mid ++ [last]).map some ++ List.replicate r none).tail, ora⟩ := by
              unfold c4; rw [← hsplit]
            rw [hc4]; exact hseg_scan
          have hp3 : OTMSeg O searchVerifier
              ⟨13, none, some last :: (mid.reverse.map some ++ List.replicate (l + 3) none),
                List.replicate (r - 1) none, ora⟩
              (3 + (mid.reverse.length + 1))
              (activeCfg 7 (l + 3) mid (r - 1 + 2) ora) [] := by
            have h3 : OTMSeg O searchVerifier
                ⟨13, none, some last :: (mid.reverse.map some ++ List.replicate (l + 3) none),
                  List.replicate (r - 1) none, ora⟩ 3
                ⟨17, (mid.reverse.map some ++ List.replicate (l + 3) none).headD none,
                  (mid.reverse.map some ++ List.replicate (l + 3) none).tail,
                  List.replicate (r - 1 + 2) none, ora⟩ [] :=
              .step hs_13_14 (.step hs_14_15 (.step hs_15_17 (.refl _)))
            simpa only [List.nil_append, activeCfg] using otmSeg_trans h3 hseg_rew
          simpa only [List.nil_append] using otmSeg_trans hp1 (otmSeg_trans hp2 hp3)
        obtain ⟨z, k, qs, hrun, hk, hiff⟩ := ih mid hmid_le (l + 2) (r - 1 + 2) ora
        refine ⟨z, (4 + ((mid ++ [last]).length + (3 + (mid.reverse.length + 1)))) + k, qs,
          by simpa only [List.nil_append] using otmSeg_to_run hseg_round hrun, ?_, ?_⟩
        · have hlen_eq : (true :: true :: x :: xs).length = mid.length + 3 := by
            rw [List.length_cons, List.length_cons, hsplit, List.length_append]; rfl
          have hml : (mid ++ [last]).length = mid.length + 1 := by rw [List.length_append]; rfl
          have hrl : mid.reverse.length = mid.length := List.length_reverse
          rw [hlen_eq, hml, hrl]
          have hexp : 5 * (mid.length + 3 + 1) * (mid.length + 3 + 1) =
              5 * (mid.length + 1) * (mid.length + 1) + 30 * mid.length + 75 := by
            have h1 : mid.length + 3 + 1 = (mid.length + 1) + 3 := by omega
            rw [h1]
            simp only [Nat.mul_add, Nat.add_mul]
            omega
          omega
        · rw [hsplit, matchActive_step_eq]
          exact hiff

/-- Every aligned pair in `u` has equal bits (so no `true, false` separator can ever appear). -/
private def allDoubledPairs : Word → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a = b ∧ allDoubledPairs rest

private theorem allDoubledPairs_dbl_true (x : Word) : allDoubledPairs (dbl x ++ [true]) := by
  induction x with
  | nil => trivial
  | cons b x ih => exact ⟨rfl, ih⟩

private theorem allDoubledPairs_dropLast : ∀ (u : Word), allDoubledPairs u → allDoubledPairs u.dropLast
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | a :: b :: c :: rest, ⟨hab, hrest⟩ => by
    show allDoubledPairs (a :: b :: (c :: rest).dropLast)
    exact ⟨hab, allDoubledPairs_dropLast (c :: rest) hrest⟩

private theorem matchActive_of_allDoubledPairs :
    ∀ (m : Nat) (u : Word), u.length ≤ m → allDoubledPairs u → matchActive u = false := by
  intro m
  induction m with
  | zero =>
    intro u hlen _
    have hnil : u = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil; exact matchActive_nil
  | succ m ih =>
    intro u hlen hadp
    match u with
    | [] => exact matchActive_nil
    | [b] => exact matchActive_singleton b
    | [a, b] =>
      rcases hadp with ⟨rfl, _⟩
      cases a with
      | false => exact matchActive_ff
      | true => exact matchActive_tt
    | a :: b :: c :: rest =>
      rcases hadp with ⟨rfl, hrest⟩
      have hstep : matchActive (a :: a :: c :: rest) = matchActive (c :: rest).dropLast := by
        unfold matchActive
        have haa : (a == a) = true := by cases a <;> rfl
        unfold matchActiveFuel
        dsimp only
        rw [if_pos haa]
        have hdl := List.length_dropLast (xs := c :: rest)
        simp only [List.length_cons] at hdl ⊢
        exact matchActiveFuel_eq _ _ (c :: rest).dropLast (by omega) (Nat.lt_succ_self _)
      rw [hstep]
      have hlt : (c :: rest).dropLast.length ≤ m := by
        have := List.length_dropLast (xs := c :: rest)
        simp only [List.length_cons] at hlen this
        omega
      exact ih (c :: rest).dropLast hlt (allDoubledPairs_dropLast (c :: rest) hrest)

/-- Exact characterization of `matchActive` on `tpair x y`: `true` iff `y.length = x.length`. -/
theorem matchActive_tpair (x y : Word) :
    matchActive (tpair x y) = true ↔ y.length = x.length := by
  induction x generalizing y with
  | nil =>
    unfold tpair dbl
    cases y with
    | nil =>
      rw [List.nil_append, matchActive_tf]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons b ys =>
      rw [List.nil_append, matchActive_tf_cons]
      constructor
      · intro h; exact Bool.noConfusion h
      · intro h; exact absurd h (Nat.succ_ne_zero _)
  | cons a xs ih =>
    unfold tpair dbl
    simp only [List.cons_append]
    cases y with
    | nil =>
      have hsnoc : dbl xs ++ [true, false] = (dbl xs ++ [true]) ++ [false] := by
        simp [List.append_assoc]
      rw [hsnoc, matchActive_step_eq]
      have hf := matchActive_of_allDoubledPairs _ (dbl xs ++ [true]) (Nat.le_refl _)
        (allDoubledPairs_dbl_true xs)
      rw [hf]
      constructor
      · intro h; exact Bool.noConfusion h
      · intro h; exact absurd h.symm (Nat.succ_ne_zero _)
    | cons b ys =>
      obtain ⟨y0, last, hy⟩ := split_snoc (b :: ys) (by intro h; cases h)
      have hsnoc : dbl xs ++ true :: false :: (b :: ys) = (tpair xs y0) ++ [last] := by
        rw [hy]; unfold tpair; simp [List.append_assoc]
      rw [hsnoc, matchActive_step_eq, ih y0]
      have hylen : (b :: ys).length = y0.length + 1 := by rw [hy, List.length_append]; rfl
      rw [hylen, List.length_cons]
      exact ⟨fun h => by omega, fun h => by omega⟩

/-- Predicate capturing well-formed `tpair x y` inputs that reach Phase 2. -/
def ValidTPair (w : Word) : Prop :=
  ∃ x y, w = tpair x y

/-- Complete Phase 1 + Phase 2 run on EVERY binary word `w : Word` (well-formed or malformed). -/
private theorem scanX_run (O : Word → Bool) :
    ∀ (rest seen : Word),
      ∃ z k qs,
        OTMRun O searchVerifier
          ⟨1, (rest.map some).headD none, seen.reverse.map some ++ [none], (rest.map some).tail, []⟩
          k z qs ∧
        k ≤ seen.length + 3 * rest.length + 6 +
            5 * (seen.length + rest.length + 1) * (seen.length + rest.length + 1) ∧
        (searchAccept z.q = true ↔
          ∃ y : Word, rest = dbl (dec rest).1 ++ true :: false :: y ∧
            matchActive (seen ++ rest) = true ∧ O y = true) := by
  intro rest seen
  refine Nat.strongRecOn (motive := fun n => ∀ (rest seen : Word), rest.length = n →
      ∃ z k qs,
        OTMRun O searchVerifier
          ⟨1, (rest.map some).headD none, seen.reverse.map some ++ [none], (rest.map some).tail, []⟩
          k z qs ∧
        k ≤ seen.length + 3 * rest.length + 6 +
            5 * (seen.length + rest.length + 1) * (seen.length + rest.length + 1) ∧
        (searchAccept z.q = true ↔
          ∃ y : Word, rest = dbl (dec rest).1 ++ true :: false :: y ∧
            matchActive (seen ++ rest) = true ∧ O y = true))
    rest.length (fun n ih rest seen hlen => ?_) rest seen rfl
  match rest with
  | [] =>
    refine ⟨_, 0, [], .stop rfl, Nat.zero_le _, ?_⟩
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨y, h, _⟩; simp [dec, dbl] at h
  | [b] =>
    cases b with
    | false =>
      refine ⟨⟨2, none, some false :: (seen.reverse.map some ++ [none]), [], []⟩, 1, [],
        OTMRun.advance (qopt := none) rfl (.stop rfl), by omega, ?_⟩
      constructor
      · intro h; exact Bool.noConfusion h
      · rintro ⟨y, h, _⟩; simp [dec, dbl] at h
    | true =>
      refine ⟨⟨3, none, some true :: (seen.reverse.map some ++ [none]), [], []⟩, 1, [],
        OTMRun.advance (qopt := none) rfl (.stop rfl), by omega, ?_⟩
      constructor
      · intro h; exact Bool.noConfusion h
      · rintro ⟨y, h, _⟩; simp [dec, dbl] at h
  | false :: true :: tail =>
    refine ⟨⟨2, some true, some false :: (seen.reverse.map some ++ [none]), tail.map some, []⟩, 1, [],
      OTMRun.advance (qopt := none) rfl (.stop rfl), by omega, ?_⟩
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨y, h, _⟩; simp [dec, dbl] at h
  | true :: false :: y =>
    have hs1 : otmStep O searchVerifier
        ⟨1, some true, seen.reverse.map some ++ [none], some false :: y.map some, []⟩ =
        some (⟨3, some false, some true :: (seen.reverse.map some ++ [none]), y.map some, []⟩, none) := rfl
    have hs2 : otmStep O searchVerifier
        ⟨3, some false, some true :: (seen.reverse.map some ++ [none]), y.map some, []⟩ =
        some (⟨4, (y.map some).headD none,
          some false :: some true :: (seen.reverse.map some ++ [none]), (y.map some).tail, []⟩, none) := rfl
    have hcopy := copyY_seg O y (some false :: some true :: (seen.reverse.map some ++ [none])) []
    have hrew := rewindLeft_seg O 6 (fun _ => rfl) rfl (seen ++ true :: false :: y).reverse 0 [none] y.reverse
    have hleft_eq : y.reverse.map some ++ (some false :: some true :: (seen.reverse.map some ++ [none])) =
        (seen ++ true :: false :: y).reverse.map some ++ List.replicate 1 none := by
      simp [List.reverse_append, List.map_append, List.append_assoc]
    rw [hleft_eq, List.append_nil] at hcopy
    rw [List.reverse_reverse] at hrew
    have hseg1 : OTMSeg O searchVerifier
        ⟨1, some true, seen.reverse.map some ++ [none], some false :: y.map some, []⟩
        (2 + ((2 * y.length + 1) + ((seen ++ true :: false :: y).reverse.length + 1)))
        (activeCfg 7 1 (seen ++ true :: false :: y) 1 y.reverse) [] := by
      have hp1 : OTMSeg O searchVerifier
          ⟨1, some true, seen.reverse.map some ++ [none], some false :: y.map some, []⟩ 2
          ⟨4, (y.map some).headD none,
            some false :: some true :: (seen.reverse.map some ++ [none]), (y.map some).tail, []⟩ [] :=
        .step hs1 (.step hs2 (.refl _))
      have hp2 := otmSeg_trans hcopy hrew
      have hrep1 : List.replicate 1 (none : Cell) = [none] := rfl
      have hseg := otmSeg_trans hp1 hp2
      simpa only [List.nil_append, activeCfg, hrep1] using hseg
    obtain ⟨z, k2, qs, hrun2, hk2, hiff2⟩ :=
      phase2_run O (seen ++ true :: false :: y).length (seen ++ true :: false :: y) (Nat.le_refl _) 0 1 y.reverse
    refine ⟨z, (2 + ((2 * y.length + 1) + ((seen ++ true :: false :: y).reverse.length + 1))) + k2, qs,
      by simpa only [List.nil_append, List.map_cons, List.headD_cons, List.tail_cons] using otmSeg_to_run hseg1 hrun2, ?_, ?_⟩
    · have hlen1 : (seen ++ true :: false :: y).length = seen.length + (true :: false :: y).length :=
        List.length_append
      have hlen2 : (seen ++ true :: false :: y).reverse.length = seen.length + (true :: false :: y).length := by
        rw [List.length_reverse, hlen1]
      rw [hlen1] at hk2
      rw [hlen2]
      have hyl : (true :: false :: y).length = y.length + 2 := by simp only [List.length_cons]
      omega
    · rw [hiff2, List.reverse_reverse]
      have hdec_tf : (dec (true :: false :: y)).1 = [] := rfl
      constructor
      · intro ⟨hm, ho⟩
        refine ⟨y, ?_, hm, ho⟩
        rw [hdec_tf]; rfl
      · rintro ⟨y', heq, hm, ho⟩
        rw [hdec_tf] at heq
        change true :: false :: y = true :: false :: y' at heq
        injection heq with _ heq1
        injection heq1 with _ hy'
        subst hy'
        exact ⟨hm, ho⟩
  | false :: false :: tail =>
    have hs1 : otmStep O searchVerifier
        ⟨1, some false, seen.reverse.map some ++ [none], some false :: tail.map some, []⟩ =
        some (⟨2, some false, some false :: (seen.reverse.map some ++ [none]), tail.map some, []⟩, none) := rfl
    have hs2 : otmStep O searchVerifier
        ⟨2, some false, some false :: (seen.reverse.map some ++ [none]), tail.map some, []⟩ =
        some (⟨1, (tail.map some).headD none,
          some false :: some false :: (seen.reverse.map some ++ [none]), (tail.map some).tail, []⟩, none) := rfl
    have hlt : tail.length < n := by rw [← hlen]; simp only [List.length_cons]; omega
    obtain ⟨z, k, qs, hrun, hk, hiff⟩ := ih tail.length hlt tail (seen ++ [false, false]) rfl
    have hrev : (seen ++ [false, false]).reverse.map some ++ [none] =
        some false :: some false :: (seen.reverse.map some ++ [none]) := by
      simp [List.reverse_append]
    rw [hrev] at hrun
    have hlen_s : (seen ++ [false, false]).length = seen.length + 2 := by
      rw [List.length_append]; rfl
    have hlen_t : (false :: false :: tail).length = tail.length + 2 := by
      simp only [List.length_cons]
    have hlen_sum : (seen ++ [false, false]).length + tail.length = seen.length + (false :: false :: tail).length := by
      omega
    have hstep_sum : k + 2 = (k + 1) + 1 := by omega
    refine ⟨z, k + 2, qs, by rw [hstep_sum]; exact .advance hs1 (.advance hs2 hrun), ?_, ?_⟩
    · rw [hlen_sum, hlen_s] at hk
      omega
    · rw [hiff]
      have happ : seen ++ [false, false] ++ tail = seen ++ (false :: false :: tail) := by
        simp [List.append_assoc]
      rw [happ]
      have hdec_ff : (dec (false :: false :: tail)).1 = false :: (dec tail).1 := by
        simp [dec]
      constructor
      · rintro ⟨y, heq, hm, ho⟩
        refine ⟨y, ?_, hm, ho⟩
        rw [hdec_ff]
        change false :: false :: tail = false :: false :: (dbl (dec tail).1 ++ true :: false :: y)
        exact congrArg (fun u => false :: false :: u) heq
      · rintro ⟨y, heq, hm, ho⟩
        rw [hdec_ff] at heq
        change false :: false :: tail = false :: false :: (dbl (dec tail).1 ++ true :: false :: y) at heq
        injection heq with _ heq1
        injection heq1 with _ heq2
        exact ⟨y, heq2, hm, ho⟩
  | true :: true :: tail =>
    have hs1 : otmStep O searchVerifier
        ⟨1, some true, seen.reverse.map some ++ [none], some true :: tail.map some, []⟩ =
        some (⟨3, some true, some true :: (seen.reverse.map some ++ [none]), tail.map some, []⟩, none) := rfl
    have hs2 : otmStep O searchVerifier
        ⟨3, some true, some true :: (seen.reverse.map some ++ [none]), tail.map some, []⟩ =
        some (⟨1, (tail.map some).headD none,
          some true :: some true :: (seen.reverse.map some ++ [none]), (tail.map some).tail, []⟩, none) := rfl
    have hlt : tail.length < n := by rw [← hlen]; simp only [List.length_cons]; omega
    obtain ⟨z, k, qs, hrun, hk, hiff⟩ := ih tail.length hlt tail (seen ++ [true, true]) rfl
    have hrev : (seen ++ [true, true]).reverse.map some ++ [none] =
        some true :: some true :: (seen.reverse.map some ++ [none]) := by
      simp [List.reverse_append]
    rw [hrev] at hrun
    have hlen_s : (seen ++ [true, true]).length = seen.length + 2 := by
      rw [List.length_append]; rfl
    have hlen_t : (true :: true :: tail).length = tail.length + 2 := by
      simp only [List.length_cons]
    have hlen_sum : (seen ++ [true, true]).length + tail.length = seen.length + (true :: true :: tail).length := by
      omega
    have hstep_sum : k + 2 = (k + 1) + 1 := by omega
    refine ⟨z, k + 2, qs, by rw [hstep_sum]; exact .advance hs1 (.advance hs2 hrun), ?_, ?_⟩
    · rw [hlen_sum, hlen_s] at hk
      omega
    · rw [hiff]
      have happ : seen ++ [true, true] ++ tail = seen ++ (true :: true :: tail) := by
        simp [List.append_assoc]
      rw [happ]
      have hdec_tt : (dec (true :: true :: tail)).1 = true :: (dec tail).1 := by
        simp [dec]
      constructor
      · rintro ⟨y, heq, hm, ho⟩
        refine ⟨y, ?_, hm, ho⟩
        rw [hdec_tt]
        change true :: true :: tail = true :: true :: (dbl (dec tail).1 ++ true :: false :: y)
        exact congrArg (fun u => true :: true :: u) heq
      · rintro ⟨y, heq, hm, ho⟩
        rw [hdec_tt] at heq
        change true :: true :: tail = true :: true :: (dbl (dec tail).1 ++ true :: false :: y) at heq
        injection heq with _ heq1
        injection heq1 with _ heq2
        exact ⟨y, heq2, hm, ho⟩

/-- Exact language decided by `searchVerifier` over oracle `O`. -/
def searchVerifierLang (O : Word → Bool) (w : Word) : Prop :=
  ∃ y : Word, w = dbl (dec w).1 ++ true :: false :: y ∧ matchActive w = true ∧ O y = true

theorem searchVerifier_in_OracleP (O : Word → Bool) : OracleP O (searchVerifierLang O) := by
  refine ⟨20, searchVerifier, 0, searchAccept, 12, 2, fun w => ?_⟩
  have hs0 : otmStep O searchVerifier (otmInit 0 w) =
      some (⟨1, (w.map some).headD none, [none], (w.map some).tail, []⟩, none) := rfl
  obtain ⟨z, k, qs, hrun, hk, hiff⟩ := scanX_run O w []
  refine ⟨z, k + 1, qs, .advance hs0 hrun, ?_, ?_⟩
  · dsimp only
    simp only [List.length_nil, Nat.zero_add] at hk
    have hsq : (w.length + 1) ^ 2 = (w.length + 1) * (w.length + 1) := by
      rw [Nat.pow_succ, Nat.pow_one]
    have hlin : w.length + 1 ≤ (w.length + 1) * (w.length + 1) :=
      Nat.le_mul_of_pos_right (w.length + 1) (Nat.succ_pos _)
    rw [hsq]
    rw [Nat.mul_assoc] at hk
    omega
  · unfold searchVerifierLang
    simpa only [List.nil_append] using hiff.symm

/-- For every oracle `O`, `oracleSearchLang O` lies in `OracleNP O`. -/
theorem searchLang_in_OracleNP (O : Word → Bool) : OracleNP O (oracleSearchLang O) := by
  refine ⟨1, 1, searchVerifierLang O, searchVerifier_in_OracleP O, fun x => ?_⟩
  constructor
  · rintro ⟨y, hyl, hyo⟩
    refine ⟨y, ?_, y, ?_, (matchActive_tpair x y).mpr hyl, hyo⟩
    · rw [Nat.pow_one, Nat.one_mul]; omega
    · rw [dec_tpair]; rfl
  · rintro ⟨y, _, y', heq, hm, hyo⟩
    rw [dec_tpair] at heq
    have hy' : y = y' := by
      unfold tpair at heq
      have h1 := List.append_cancel_left heq
      simp only [List.cons.injEq, true_and] at h1
      exact h1
    subst hy'
    exact ⟨y, (matchActive_tpair x y).mp hm, hyo⟩

/-! ## Part 4. Effective Encoding of All Polynomial-Time Oracle Turing Machines -/

private theorem pairPos_pos (a b : Nat) : 0 < pairPos a b :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)

/-- Total bijection encoding a `List Nat` into `Nat` via `pairPos` / `factor2`. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | x :: xs => pairPos x (encodeNatList xs)

def decodeNatList (m : Nat) : List Nat :=
  if h : m = 0 then []
  else
    let ab := factor2 m
    have : ab.2 < m := snd_factor2_lt (Nat.pos_of_ne_zero h)
    ab.1 :: decodeNatList ab.2
termination_by m

theorem decode_encodeNatList (xs : List Nat) : decodeNatList (encodeNatList xs) = xs := by
  induction xs with
  | nil => rw [encodeNatList, decodeNatList]; rfl
  | cons x xs ih =>
    rw [encodeNatList, decodeNatList]
    have hne : pairPos x (encodeNatList xs) ≠ 0 := Nat.ne_of_gt (pairPos_pos _ _)
    rw [dif_neg hne]
    dsimp only
    rw [factor2_pairPos, ih]

private def tabulate (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => tabulate f k ++ [f k]

private theorem tabulate_length (f : Nat → Nat) (k : Nat) : (tabulate f k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tabulate, List.length_append, ih]; rfl

private theorem getD_append_left {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  induction l₁ generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih i (by simp only [List.length_cons] at hi; omega)

private theorem getD_append_right {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α) (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  induction l₁ generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih i (by simp only [List.length_cons] at hi; omega)

private theorem tabulate_getD (f : Nat → Nat) :
    ∀ (k i : Nat), i < k → (tabulate f k).getD i 0 = f i := by
  intro k
  induction k with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    intro i hi
    rw [tabulate]
    by_cases hlt : i < k
    · rw [getD_append_left _ _ _ _ (by rw [tabulate_length]; exact hlt)]
      exact ih i hlt
    · have heq : i = k := by omega
      subst heq
      rw [getD_append_right _ _ _ _ (by rw [tabulate_length]; exact Nat.le_refl _)]
      rw [tabulate_length, Nat.sub_self]
      rfl

/-- Encode one optional `OTMInstr n` into `Nat` (`0` = halt, positive = `pairPos tag payload`). -/
def encodeInstr {n : Nat} : Option (OTMInstr n) → Nat
  | none => 0
  | some (.tape q (.write none)) => pairPos 0 q.val
  | some (.tape q (.write (some false))) => pairPos 1 q.val
  | some (.tape q (.write (some true))) => pairPos 2 q.val
  | some (.tape q .moveLeft) => pairPos 3 q.val
  | some (.tape q .moveRight) => pairPos 4 q.val
  | some (.writeOracle q false) => pairPos 5 q.val
  | some (.writeOracle q true) => pairPos 6 q.val
  | some (.clearOracle q) => pairPos 7 q.val
  | some (.query qYes qNo) => pairPos 8 (pairPos qYes.val qNo.val)

private def decodeQueryPair (n : Nat) (pq : Nat × Nat) : Option (OTMInstr n) :=
  if h : pq.1 < n ∧ pq.2 < n then some (.query ⟨pq.1, h.1⟩ ⟨pq.2, h.2⟩) else none

private def decodeInstrPair (n : Nat) (ab : Nat × Nat) : Option (OTMInstr n) :=
  match ab.1 with
  | 0 => if h : ab.2 < n then some (.tape ⟨ab.2, h⟩ (.write none)) else none
  | 1 => if h : ab.2 < n then some (.tape ⟨ab.2, h⟩ (.write (some false))) else none
  | 2 => if h : ab.2 < n then some (.tape ⟨ab.2, h⟩ (.write (some true))) else none
  | 3 => if h : ab.2 < n then some (.tape ⟨ab.2, h⟩ .moveLeft) else none
  | 4 => if h : ab.2 < n then some (.tape ⟨ab.2, h⟩ .moveRight) else none
  | 5 => if h : ab.2 < n then some (.writeOracle ⟨ab.2, h⟩ false) else none
  | 6 => if h : ab.2 < n then some (.writeOracle ⟨ab.2, h⟩ true) else none
  | 7 => if h : ab.2 < n then some (.clearOracle ⟨ab.2, h⟩) else none
  | 8 => decodeQueryPair n (factor2 ab.2)
  | _ => none

def decodeInstr (n : Nat) (m : Nat) : Option (OTMInstr n) :=
  if m = 0 then none else decodeInstrPair n (factor2 m)

theorem decode_encodeInstr {n : Nat} (i : Option (OTMInstr n)) :
    decodeInstr n (encodeInstr i) = i := by
  cases i with
  | none => rfl
  | some instr =>
    cases instr with
    | tape q s =>
      cases s with
      | write b =>
        cases b with
        | none =>
          unfold encodeInstr decodeInstr
          rw [if_neg (Nat.ne_of_gt (pairPos_pos _ _)), factor2_pairPos]
          unfold decodeInstrPair; simp [q.isLt]
        | some b =>
          cases b with
          | false =>
            unfold encodeInstr decodeInstr
            rw [if_neg (Nat.ne_of_gt (pairPos_pos _ _)), factor2_pairPos]
            unfold decodeInstrPair; simp [q.isLt]
          | true =>
            unfold encodeInstr decodeInstr
            rw [if_neg (Nat.ne_of_gt (pairPos_pos _ _)), factor2_pairPos]
            unfold decodeInstrPair; simp [q.isLt]
      | moveLeft =>
        unfold encodeInstr decodeInstr
        rw [if_neg (Nat.ne_of_gt (pairPos_pos _ _)), factor2_pairPos]
        unfold decodeInstrPair; simp [q.isLt]
      | moveRight =>
        unfold encodeInstr decodeInstr
        rw [if_neg (Nat.ne_of_gt (pairPos_pos _ _)), factor2_pairPos]
        unfold decodeInstrPair; simp [q.isLt]
    | writeOracle q b =>
      cases b with
      | false =>
        unfold encodeInstr decodeInstr
        rw [if_neg (Nat.ne_of_gt (pairPos_pos _ _)), factor2_pairPos]
        unfold decodeInstrPair; simp [q.isLt]
      | true =>
        unfold encodeInstr decodeInstr
        rw [if_neg (Nat.ne_of_gt (pairPos_pos _ _)), factor2_pairPos]
        unfold decodeInstrPair; simp [q.isLt]
    | clearOracle q =>
      unfold encodeInstr decodeInstr
      rw [if_neg (Nat.ne_of_gt (pairPos_pos _ _)), factor2_pairPos]
      unfold decodeInstrPair; simp [q.isLt]
    | query qYes qNo =>
      unfold encodeInstr decodeInstr
      rw [if_neg (Nat.ne_of_gt (pairPos_pos _ _)), factor2_pairPos]
      change decodeQueryPair n (factor2 (pairPos qYes.val qNo.val)) = some (.query qYes qNo)
      rw [factor2_pairPos]
      unfold decodeQueryPair
      have hlt : qYes.val < n ∧ qNo.val < n := ⟨qYes.isLt, qNo.isLt⟩
      rw [dif_pos hlt]

private def cellTag : Cell → Nat
  | none => 0
  | some false => 1
  | some true => 2

private def tagCell : Nat → Cell
  | 0 => none
  | 1 => some false
  | _ => some true

private def encodeAccept {n : Nat} (acc : Fin n → Bool) : List Nat :=
  tabulate (fun i => if h : i < n then (if acc ⟨i, h⟩ then 1 else 0) else 0) n

private def decodeAccept (n : Nat) (ys : List Nat) : Fin n → Bool :=
  fun q => (ys.getD q.val 0) == 1

private def encodeProg {n : Nat} (p : OTMProgram n) : List Nat :=
  tabulate (fun idx =>
    if h : idx / 3 < n then encodeInstr (p ⟨idx / 3, h⟩ (tagCell (idx % 3))) else 0) (3 * n)

private def decodeProg (n : Nat) (xs : List Nat) : OTMProgram n :=
  fun q a => decodeInstr n (xs.getD (3 * q.val + cellTag a) 0)

/-- Complete polynomial-time OTM decider specification `(n, p, start, accept, c, d)`. -/
structure OTMSpec where
  n : Nat
  p : OTMProgram n
  start : Fin n
  accept : Fin n → Bool
  c : Nat
  d : Nat

def encodeSpec (s : OTMSpec) : Nat :=
  encodeNatList ([s.n, s.start.val, s.c, s.d] ++ encodeAccept s.accept ++ encodeProg s.p)

def decodeSpec (e : Nat) : Option OTMSpec :=
  match decodeNatList e with
  | n :: st :: c :: d :: rest =>
    if hst : st < n then
      some ⟨n, decodeProg n (rest.drop n), ⟨st, hst⟩, decodeAccept n (rest.take n), c, d⟩
    else
      none
  | _ => none

private theorem decodeAccept_encodeAccept {n : Nat} (acc : Fin n → Bool) :
    decodeAccept n (encodeAccept acc) = acc := by
  funext q
  unfold decodeAccept encodeAccept
  rw [tabulate_getD _ n q.val q.isLt, dif_pos q.isLt]
  cases acc q <;> rfl

private theorem decodeProg_encodeProg {n : Nat} (p : OTMProgram n) :
    decodeProg n (encodeProg p) = p := by
  funext q a
  unfold decodeProg encodeProg
  have htag : cellTag a < 3 := by cases a with | none => decide | some b => cases b <;> decide
  have hlt : 3 * q.val + cellTag a < 3 * n := by omega
  have hdiv : (3 * q.val + cellTag a) / 3 = q.val := by omega
  have hmod : (3 * q.val + cellTag a) % 3 = cellTag a := by omega
  have hcell : tagCell (cellTag a) = a := by
    cases a with | none => rfl | some b => cases b <;> rfl
  rw [tabulate_getD _ (3 * n) (3 * q.val + cellTag a) hlt]
  have hdiv_lt : (3 * q.val + cellTag a) / 3 < n := by rw [hdiv]; exact q.isLt
  rw [dif_pos hdiv_lt]
  have hfin : (⟨(3 * q.val + cellTag a) / 3, hdiv_lt⟩ : Fin n) = q := Fin.ext hdiv
  rw [hfin, hmod, hcell, decode_encodeInstr]

/-- Exact round-trip decoding of every OTM specification. -/
theorem decodeSpec_encodeSpec (s : OTMSpec) : decodeSpec (encodeSpec s) = some s := by
  rcases s with ⟨n, p, start, accept, c, d⟩
  unfold encodeSpec decodeSpec
  rw [decode_encodeNatList]
  simp only [List.cons_append, List.nil_append]
  rw [dif_pos start.isLt]
  have hlen : (encodeAccept accept).length = n := tabulate_length _ n
  have htake : (encodeAccept accept ++ encodeProg p).take n = encodeAccept accept := by
    rw [List.take_left' hlen]
  have hdrop : (encodeAccept accept ++ encodeProg p).drop n = encodeProg p := by
    rw [List.drop_left' hlen]
  rw [htake, hdrop, decodeAccept_encodeAccept, decodeProg_encodeProg]

/-! ## Part 5. Elementary Exponential Bound & Constructive BGS Diagonalization -/

/-- Explicit diagonalization word length `L = 2^(prev + c + 2*d + 4)`. -/
def diagLength (prev c d : Nat) : Nat := 2 ^ (prev + c + 2 * d + 4)

theorem prev_lt_diagLength (prev c d : Nat) : prev < diagLength prev c d := by
  unfold diagLength
  have h1 := self_lt_two_pow (prev + c + 2 * d + 4)
  omega

/-- Constructive elementary exponential-dominates-polynomial inequality (zero floats, zero logs):
    for `L = 2^(prev + c + 2*d + 4)`, `c * (L + 1)^d < 2^L`. -/
theorem poly_lt_two_pow_diagLength (prev c d : Nat) :
    c * (diagLength prev c d + 1) ^ d < 2 ^ (diagLength prev c d) := by
  let r := prev + c + 2 * d + 4
  let L := 2 ^ r
  change c * (L + 1) ^ d < 2 ^ L
  have hr4 : 4 ≤ r := by omega
  have hsq : r * r ≤ L := sq_le_two_pow r hr4
  have hLpos : 1 ≤ L := Nat.pow_pos (a := 2) (n := r) (by decide)
  have hL1 : L + 1 ≤ 2 ^ (r + 1) := by
    have h2 : (2 : Nat) ^ (r + 1) = L + L := by
      show 2 ^ (r + 1) = 2 ^ r + 2 ^ r
      rw [Nat.pow_succ]; omega
    omega
  have hpow1 : (L + 1) ^ d ≤ 2 ^ ((r + 1) * d) := by
    calc (L + 1) ^ d ≤ (2 ^ (r + 1)) ^ d := Nat.pow_le_pow_left hL1 d
      _ = 2 ^ ((r + 1) * d) := (Nat.pow_mul 2 (r + 1) d).symm
  have hc : c < 2 ^ c := self_lt_two_pow c
  have hpos : 0 < 2 ^ ((r + 1) * d) := Nat.pow_pos (by decide)
  have hmul1 : c * (L + 1) ^ d ≤ c * 2 ^ ((r + 1) * d) := Nat.mul_le_mul_left c hpow1
  have hmul2 : c * 2 ^ ((r + 1) * d) < 2 ^ c * 2 ^ ((r + 1) * d) :=
    Nat.mul_lt_mul_of_pos_right hc hpos
  have hcomb : 2 ^ c * 2 ^ ((r + 1) * d) = 2 ^ (c + (r + 1) * d) := (Nat.pow_add 2 c _).symm
  have hexp_le : c + (r + 1) * d ≤ L := by
    have h1 : (r + 1) * d = r * d + d := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : c + d ≤ r := by omega
    have h3 : r * (d + 1) ≤ r * r := Nat.mul_le_mul_left r (by omega)
    have h4 : r * (d + 1) = r * d + r := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hpow2 : (2 : Nat) ^ (c + (r + 1) * d) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hexp_le
  exact Nat.lt_of_le_of_lt hmul1 (Nat.lt_of_lt_of_le (hcomb ▸ hmul2) hpow2)

private def otmMaxQueryLen (base : Nat) (qs : List Word) : Nat :=
  qs.foldl (fun acc w => max acc w.length) base

private theorem otmMaxQueryLen_ge_base (base : Nat) (qs : List Word) :
    base ≤ otmMaxQueryLen base qs := by
  unfold otmMaxQueryLen
  induction qs generalizing base with
  | nil => exact Nat.le_refl base
  | cons w ws ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left base w.length) (ih (max base w.length))

private theorem otmMaxQueryLen_ge_mem (base : Nat) (qs : List Word) :
    ∀ w ∈ qs, w.length ≤ otmMaxQueryLen base qs := by
  unfold otmMaxQueryLen
  induction qs generalizing base with
  | nil => intro _ h; exact nomatch h
  | cons u us ih =>
    intro w hw
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Nat.le_trans (Nat.le_max_right base w.length)
        (otmMaxQueryLen_ge_base (max base w.length) us)
    · exact ih (max base u.length) w hw'

private def bgsStep (curLen : Nat) (pos : List Word) (s : OTMSpec) : Nat × List Word :=
  let L := diagLength curLen s.c s.d
  let x := List.replicate L false
  let O_e : Word → Bool := fun w => pos.contains w
  let budget := s.c * (L + 1) ^ s.d
  let r := otmTrace O_e s.p budget (otmInit s.start x)
  let nextLen := otmMaxQueryLen L r.2.2 + 1
  match r.1 with
  | some z =>
    if s.accept z.q then
      (nextLen, pos)
    else
      match firstUnqueried L r.2.2 with
      | some y => (nextLen, y :: pos)
      | none => (nextLen, pos)
  | none =>
    (nextLen, pos)

private theorem bgsStep_fst (curLen : Nat) (pos : List Word) (s : OTMSpec) :
    (bgsStep curLen pos s).1 =
      otmMaxQueryLen (diagLength curLen s.c s.d)
        (otmTrace (fun w => pos.contains w) s.p
          (s.c * (diagLength curLen s.c s.d + 1) ^ s.d)
          (otmInit s.start (List.replicate (diagLength curLen s.c s.d) false))).2.2 + 1 := by
  unfold bgsStep
  dsimp only
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

/-- Constructive stage-by-stage Baker–Gill–Solovay diagonalization `(nextFreeLen, positiveWords)`. -/
def bgsStage : Nat → Nat × List Word
  | 0 => (1, [])
  | e + 1 =>
    let prev := bgsStage e
    match decodeSpec e with
    | none => (prev.1 + 1, prev.2)
    | some s => bgsStep prev.1 prev.2 s

private theorem bgsStage_succ (e : Nat) :
    bgsStage (e + 1) =
      match decodeSpec e with
      | none => ((bgsStage e).1 + 1, (bgsStage e).2)
      | some s => bgsStep (bgsStage e).1 (bgsStage e).2 s := rfl

private theorem bgsStage_len_lt_succ (e : Nat) : (bgsStage e).1 < (bgsStage (e + 1)).1 := by
  rw [bgsStage_succ]
  cases decodeSpec e with
  | none => exact Nat.lt_succ_self _
  | some s =>
    rw [bgsStep_fst]
    have h1 := prev_lt_diagLength (bgsStage e).1 s.c s.d
    have h2 := otmMaxQueryLen_ge_base (diagLength (bgsStage e).1 s.c s.d)
      (otmTrace (fun w => (bgsStage e).2.contains w) s.p
        (s.c * (diagLength (bgsStage e).1 s.c s.d + 1) ^ s.d)
        (otmInit s.start (List.replicate (diagLength (bgsStage e).1 s.c s.d) false))).2.2
    omega

private theorem bgsStage_len_mono {a b : Nat} (h : a ≤ b) : (bgsStage a).1 ≤ (bgsStage b).1 := by
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.mp h
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (bgsStage_len_lt_succ b))

private theorem bgsStage_len_gt_index (e : Nat) : e < (bgsStage e).1 := by
  induction e with
  | zero => exact Nat.zero_lt_one
  | succ e ih =>
    have hlt := bgsStage_len_lt_succ e
    omega

private theorem bgsStage_pos_subset (e : Nat) : ∀ w ∈ (bgsStage e).2, w ∈ (bgsStage (e + 1)).2 := by
  intro w hw
  rw [bgsStage_succ]
  cases decodeSpec e with
  | none => exact hw
  | some s =>
    unfold bgsStep; dsimp only
    split
    · split
      · exact hw
      · split
        · exact List.mem_cons_of_mem _ hw
        · exact hw
    · exact hw

private theorem bgsStage_new_ge (e : Nat) :
    ∀ w ∈ (bgsStage (e + 1)).2, w ∈ (bgsStage e).2 ∨ (bgsStage e).1 ≤ w.length := by
  intro w hw
  rw [bgsStage_succ] at hw
  cases hdec : decodeSpec e with
  | none =>
    rw [hdec] at hw; exact Or.inl hw
  | some s =>
    rw [hdec] at hw
    unfold bgsStep at hw; dsimp only at hw
    cases hr : (otmTrace (fun u => (bgsStage e).2.contains u) s.p
        (s.c * (diagLength (bgsStage e).1 s.c s.d + 1) ^ s.d)
        (otmInit s.start (List.replicate (diagLength (bgsStage e).1 s.c s.d) false))).1 with
    | none =>
      rw [hr] at hw; exact Or.inl hw
    | some z =>
      rw [hr] at hw; dsimp only at hw
      cases hacc : s.accept z.q with
      | true =>
        rw [hacc] at hw; exact Or.inl hw
      | false =>
        rw [hacc] at hw
        simp only [Bool.false_eq_true, if_false] at hw
        have hqle : (otmTrace (fun u => (bgsStage e).2.contains u) s.p
            (s.c * (diagLength (bgsStage e).1 s.c s.d + 1) ^ s.d)
            (otmInit s.start (List.replicate (diagLength (bgsStage e).1 s.c s.d) false))).2.2.length ≤
            s.c * (diagLength (bgsStage e).1 s.c s.d + 1) ^ s.d :=
          Nat.le_trans (otmTrace_steps_le _ _ _ _).2 (otmTrace_steps_le _ _ _ _).1
        have hlt : (otmTrace (fun u => (bgsStage e).2.contains u) s.p
            (s.c * (diagLength (bgsStage e).1 s.c s.d + 1) ^ s.d)
            (otmInit s.start (List.replicate (diagLength (bgsStage e).1 s.c s.d) false))).2.2.length <
            2 ^ diagLength (bgsStage e).1 s.c s.d :=
          Nat.lt_of_le_of_lt hqle (poly_lt_two_pow_diagLength (bgsStage e).1 s.c s.d)
        obtain ⟨y, hy_eq, hy_len, _⟩ := firstUnqueried_some hlt
        rw [hy_eq] at hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · right
          have hL := prev_lt_diagLength (bgsStage e).1 s.c s.d
          omega
        · exact Or.inl hw'

private theorem bgsStage_pos_lt_bound (e : Nat) :
    ∀ w ∈ (bgsStage e).2, w.length < (bgsStage e).1 := by
  induction e with
  | zero => intro _ h; exact nomatch h
  | succ e ih =>
    intro w hw
    rw [bgsStage_succ] at hw ⊢
    cases hdec : decodeSpec e with
    | none =>
      rw [hdec] at hw; exact Nat.lt_succ_of_lt (ih w hw)
    | some s =>
      rw [hdec] at hw
      rw [bgsStep_fst]
      have hLge : (bgsStage e).1 < otmMaxQueryLen (diagLength (bgsStage e).1 s.c s.d)
          (otmTrace (fun u => (bgsStage e).2.contains u) s.p
            (s.c * (diagLength (bgsStage e).1 s.c s.d + 1) ^ s.d)
            (otmInit s.start (List.replicate (diagLength (bgsStage e).1 s.c s.d) false))).2.2 + 1 := by
        have h1 := prev_lt_diagLength (bgsStage e).1 s.c s.d
        have h2 := otmMaxQueryLen_ge_base (diagLength (bgsStage e).1 s.c s.d)
          (otmTrace (fun u => (bgsStage e).2.contains u) s.p
            (s.c * (diagLength (bgsStage e).1 s.c s.d + 1) ^ s.d)
            (otmInit s.start (List.replicate (diagLength (bgsStage e).1 s.c s.d) false))).2.2
        omega
      unfold bgsStep at hw; dsimp only at hw
      cases hr : (otmTrace (fun u => (bgsStage e).2.contains u) s.p
          (s.c * (diagLength (bgsStage e).1 s.c s.d + 1) ^ s.d)
          (otmInit s.start (List.replicate (diagLength (bgsStage e).1 s.c s.d) false))).1 with
      | none =>
        rw [hr] at hw
        exact Nat.lt_trans (ih w hw) hLge
      | some z =>
        rw [hr] at hw; dsimp only at hw
        cases hacc : s.accept z.q with
        | true =>
          rw [hacc] at hw
          exact Nat.lt_trans (ih w hw) hLge
        | false =>
          rw [hacc] at hw
          simp only [Bool.false_eq_true, if_false] at hw
          have hqle : (otmTrace (fun u => (bgsStage e).2.contains u) s.p
              (s.c * (diagLength (bgsStage e).1 s.c s.d + 1) ^ s.d)
              (otmInit s.start (List.replicate (diagLength (bgsStage e).1 s.c s.d) false))).2.2.length ≤
              s.c * (diagLength (bgsStage e).1 s.c s.d + 1) ^ s.d :=
            Nat.le_trans (otmTrace_steps_le _ _ _ _).2 (otmTrace_steps_le _ _ _ _).1
          have hlt : (otmTrace (fun u => (bgsStage e).2.contains u) s.p
              (s.c * (diagLength (bgsStage e).1 s.c s.d + 1) ^ s.d)
              (otmInit s.start (List.replicate (diagLength (bgsStage e).1 s.c s.d) false))).2.2.length <
              2 ^ diagLength (bgsStage e).1 s.c s.d :=
            Nat.lt_of_le_of_lt hqle (poly_lt_two_pow_diagLength (bgsStage e).1 s.c s.d)
          obtain ⟨y, hy_eq, hy_len, _⟩ := firstUnqueried_some hlt
          rw [hy_eq] at hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Nat.lt_succ_of_le (hy_len ▸ otmMaxQueryLen_ge_base _ _)
          · exact Nat.lt_trans (ih w hw') hLge

private theorem bgsStage_stable_below {a b : Nat} (h : a ≤ b) {w : Word} (hw : w.length < (bgsStage a).1) :
    (bgsStage b).2.contains w = (bgsStage a).2.contains w := by
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.mp h
    subst this; rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; rfl
    · have hle : a ≤ b := by omega
      have hwb : w.length < (bgsStage b).1 := Nat.lt_of_lt_of_le hw (bgsStage_len_mono hle)
      rw [← ih hle]
      cases hc : (bgsStage b).2.contains w with
      | true =>
        exact List.contains_iff_mem.mpr (bgsStage_pos_subset b w (List.contains_iff_mem.mp hc))
      | false =>
        cases hc' : (bgsStage (b + 1)).2.contains w with
        | false => rfl
        | true =>
          exfalso
          rcases bgsStage_new_ge b w (List.contains_iff_mem.mp hc') with hold | hge
          · rw [List.contains_iff_mem.mpr hold] at hc
            exact Bool.noConfusion hc
          · omega

/-- Single computable Baker–Gill–Solovay separating oracle for unbounded-loop oracle Turing machines. -/
def bgsOracle (w : Word) : Bool :=
  (bgsStage (w.length + 1)).2.contains w

theorem bgsOracle_eq_stage {e : Nat} {w : Word} (hw : w.length < (bgsStage e).1) :
    bgsOracle w = (bgsStage e).2.contains w := by
  unfold bgsOracle
  by_cases h : e ≤ w.length + 1
  · exact bgsStage_stable_below h hw
  · have hle : w.length + 1 ≤ e := by omega
    have hw' : w.length < (bgsStage (w.length + 1)).1 := by
      have := bgsStage_len_gt_index (w.length + 1); omega
    exact (bgsStage_stable_below hle hw').symm

/-- No polynomial-time unbounded-loop oracle Turing machine decides `oracleSearchLang bgsOracle`. -/
theorem no_otm_decides_bgs : ¬ OracleP bgsOracle (oracleSearchLang bgsOracle) := by
  rintro ⟨n, p, start, accept, c, d, hdec⟩
  let s : OTMSpec := ⟨n, p, start, accept, c, d⟩
  let e := encodeSpec s
  let curLen := (bgsStage e).1
  let pos := (bgsStage e).2
  let L := diagLength curLen c d
  let x := List.replicate L false
  let O_e : Word → Bool := fun w => pos.contains w
  let budget := c * (L + 1) ^ d
  let r := otmTrace O_e p budget (otmInit start x)
  have hdec_e : decodeSpec e = some s := decodeSpec_encodeSpec s
  have hnext_eq : (bgsStage (e + 1)).1 = otmMaxQueryLen L r.2.2 + 1 := by
    rw [bgsStage_succ, hdec_e]
    exact bgsStep_fst curLen pos s
  have hnext_gt_q : ∀ q ∈ r.2.2, q.length < (bgsStage (e + 1)).1 := by
    intro q hq
    have := otmMaxQueryLen_ge_mem L r.2.2 q hq
    rw [hnext_eq]; omega
  have hnext_gt_L : L < (bgsStage (e + 1)).1 := by
    have := otmMaxQueryLen_ge_base L r.2.2
    rw [hnext_eq]; omega
  obtain ⟨zRun, kRun, qsRun, hrun, hkRun, hiffRun⟩ := hdec x
  have hxl : x.length = L := List.length_replicate
  have hk_le : kRun ≤ budget := by
    change kRun ≤ c * (L + 1) ^ d
    rw [← hxl]; exact hkRun
  have htrace_bgs : otmTrace bgsOracle p budget (otmInit start x) = (some zRun, kRun, qsRun) :=
    otmRun_trace hrun budget hk_le
  cases hr1 : r.1 with
  | none =>
    have hpos_eq : (bgsStage (e + 1)).2 = pos := by
      rw [bgsStage_succ, hdec_e]
      unfold bgsStep; dsimp only
      have hr1' : (otmTrace O_e p budget (otmInit start x)).1 = none := hr1
      rw [hr1']
    have hag : ∀ q ∈ r.2.2, O_e q = bgsOracle q := by
      intro q hq
      rw [bgsOracle_eq_stage (hnext_gt_q q hq), hpos_eq]
    have heq := otmTrace_agree O_e bgsOracle p budget (otmInit start x) hag
    rw [htrace_bgs] at heq
    have hcontra : r.1 = some zRun := congrArg Prod.fst heq
    rw [hr1] at hcontra
    cases hcontra
  | some z =>
    cases hacc : accept z.q with
    | true =>
      have hpos_eq : (bgsStage (e + 1)).2 = pos := by
        rw [bgsStage_succ, hdec_e]
        unfold bgsStep; dsimp only
        have hr1' : (otmTrace O_e p budget (otmInit start x)).1 = some z := hr1
        rw [hr1']; dsimp only
        change (if accept z.q = true then (otmMaxQueryLen L r.2.2 + 1, pos) else
          match firstUnqueried L r.2.2 with
          | some y => (otmMaxQueryLen L r.2.2 + 1, y :: pos)
          | none => (otmMaxQueryLen L r.2.2 + 1, pos)).2 = pos
        rw [hacc]; rfl
      have hag : ∀ q ∈ r.2.2, O_e q = bgsOracle q := by
        intro q hq
        rw [bgsOracle_eq_stage (hnext_gt_q q hq), hpos_eq]
      have heq := otmTrace_agree O_e bgsOracle p budget (otmInit start x) hag
      rw [htrace_bgs] at heq
      have hsome : some z = some zRun := by
        rw [← hr1]; exact congrArg Prod.fst heq
      injection hsome with hz_eq
      subst hz_eq
      obtain ⟨y, hyl, hyO⟩ := hiffRun.mpr hacc
      have hyl' : y.length = L := by rw [hyl, hxl]
      rw [bgsOracle_eq_stage (hyl' ▸ hnext_gt_L), hpos_eq] at hyO
      have hy_small : y.length < curLen := bgsStage_pos_lt_bound e y (List.contains_iff_mem.mp hyO)
      have hLgt := prev_lt_diagLength curLen c d
      omega
    | false =>
      have hqle : r.2.2.length ≤ budget :=
        Nat.le_trans (otmTrace_steps_le _ _ _ _).2 (otmTrace_steps_le _ _ _ _).1
      have hlt : r.2.2.length < 2 ^ L :=
        Nat.lt_of_le_of_lt hqle (poly_lt_two_pow_diagLength curLen c d)
      obtain ⟨y, hy_eq, hy_len, hy_notq⟩ := firstUnqueried_some hlt
      have hpos_eq : (bgsStage (e + 1)).2 = y :: pos := by
        rw [bgsStage_succ, hdec_e]
        unfold bgsStep; dsimp only
        have hr1' : (otmTrace O_e p budget (otmInit start x)).1 = some z := hr1
        rw [hr1']; dsimp only
        change (if accept z.q = true then _ else
          match firstUnqueried L r.2.2 with | some y => (_, y :: pos) | none => (_, pos)).2 = y :: pos
        rw [hacc]
        simp only [Bool.false_eq_true, if_false, hy_eq]
      have hag : ∀ q ∈ r.2.2, O_e q = bgsOracle q := by
        intro q hq
        rw [bgsOracle_eq_stage (hnext_gt_q q hq), hpos_eq]
        have hqy : q ≠ y := by
          intro hqeq; subst hqeq
          rw [List.contains_iff_mem.mpr hq] at hy_notq
          exact Bool.noConfusion hy_notq
        have hbf : (q == y) = false := beq_false_of_ne hqy
        dsimp only [O_e]
        rw [List.contains_cons, hbf, Bool.false_or]
      have heq := otmTrace_agree O_e bgsOracle p budget (otmInit start x) hag
      rw [htrace_bgs] at heq
      have hsome : some z = some zRun := by
        rw [← hr1]; exact congrArg Prod.fst heq
      injection hsome with hz_eq
      subst hz_eq
      have hy_in_bgs : bgsOracle y = true := by
        rw [bgsOracle_eq_stage (hy_len ▸ hnext_gt_L), hpos_eq]
        simp
      have hsearch : oracleSearchLang bgsOracle x := ⟨y, by rw [hy_len, hxl], hy_in_bgs⟩
      have htrue : accept z.q = true := hiffRun.mp hsearch
      rw [hacc] at htrue
      exact Bool.noConfusion htrue

/-- **Unbounded-Loop Baker–Gill–Solovay Relativized Separation (`DER-44987`):**
    There exists a computable oracle `B : Word → Bool` extending `StandardTapeClasses` (`DER-16233`)
    such that `oracleSearchLang B` lies in `OracleNP B` but not in `OracleP B`, hence
    `¬ OraclePEqualsNP B`, while at the empty oracle `OracleP (fun _ => false) ↔ StandardP`
    and `OracleNP (fun _ => false) ↔ StandardNP`. -/
theorem bgs_separating_oracle :
    ∃ B : Word → Bool,
      OracleNP B (oracleSearchLang B) ∧
      ¬ OracleP B (oracleSearchLang B) ∧
      ¬ OraclePEqualsNP B :=
  ⟨bgsOracle, searchLang_in_OracleNP bgsOracle, no_otm_decides_bgs,
    fun h => no_otm_decides_bgs (h _ (searchLang_in_OracleNP bgsOracle))⟩

/-! ## Part 6. Constructive Collapsing Oracle (`bgsCollapseOracle`) & Two-Sided Relativization -/

/-- Every query word `q` emitted during `fuel` steps from `c` satisfies `q.length + 1 ≤ c.oracle.length + fuel`. -/
theorem otmTrace_query_len_bound {n : Nat} (O : Word → Bool) (p : OTMProgram n) :
    ∀ (fuel : Nat) (c : OTMConfig n) (q : Word),
      q ∈ (otmTrace O p fuel c).2.2 → q.length + 1 ≤ c.oracle.length + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro c q hq
    unfold otmTrace at hq
    cases hst : otmStep O p c with
    | none => rw [hst] at hq; cases hq
    | some _ => rw [hst] at hq; cases hq
  | succ t ih =>
    intro c q hq
    unfold otmTrace otmStep at hq
    cases hp : p c.q c.head with
    | none =>
      rw [hp] at hq; exact nomatch hq
    | some instr =>
      rw [hp] at hq
      cases instr with
      | tape q' s =>
        cases s with
        | write b =>
          have h := ih _ q hq; dsimp only at h; omega
        | moveLeft =>
          have h := ih _ q hq; dsimp only at h; omega
        | moveRight =>
          have h := ih _ q hq; dsimp only at h; omega
      | writeOracle q' b =>
        have h := ih _ q hq
        simp only [List.length_cons] at h
        omega
      | clearOracle q' =>
        have h := ih _ q hq
        simp only [List.length_nil, Nat.zero_add] at h
        omega
      | query qYes qNo =>
        dsimp only at hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · rw [List.length_reverse]; omega
        · have h := ih _ q hq'
          simp only [List.length_nil, Nat.zero_add] at h
          omega

/-- Starting from `otmInit start u` (empty oracle tape), every query emitted within `T` steps
    has length strictly less than `T`. -/
theorem otmTrace_init_query_len_lt {n : Nat} (O : Word → Bool) (p : OTMProgram n)
    (start : Fin n) (u : Word) (T : Nat) {q : Word}
    (hq : q ∈ (otmTrace O p T (otmInit start u)).2.2) : q.length < T := by
  have hb := otmTrace_query_len_bound O p T (otmInit start u) q hq
  simp only [otmInit, List.length_nil, Nat.zero_add] at hb
  omega

theorem encode_decodeWord (m : Nat) : encodeWord (decodeWord m) = m := by
  refine Nat.strongRecOn (motive := fun k => encodeWord (decodeWord k) = k) m (fun k ih => ?_)
  rw [decodeWord]
  by_cases h0 : k = 0
  · subst h0; rfl
  · rw [dif_neg h0]
    by_cases h1 : k % 2 = 1
    · rw [if_pos h1, encodeWord, ih ((k - 1) / 2) (by omega)]
      omega
    · rw [if_neg h1, encodeWord, ih ((k - 2) / 2) (by omega)]
      omega

def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | k + 1 => (wordsOfLen k).map (false :: ·) ++ (wordsOfLen k).map (true :: ·)

theorem mem_wordsOfLen_iff : ∀ (k : Nat) (y : Word), y ∈ wordsOfLen k ↔ y.length = k
  | 0, [] => ⟨fun _ => rfl, fun _ => List.mem_singleton_self []⟩
  | 0, _ :: _ => by
    constructor
    · intro h; cases List.mem_singleton.mp h
    · intro h; cases h
  | k + 1, [] => by
    constructor
    · intro h
      rw [wordsOfLen, List.mem_append, List.mem_map, List.mem_map] at h
      rcases h with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> cases heq
    · intro h; cases h
  | k + 1, false :: ys => by
    rw [wordsOfLen, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨u, hu, heq⟩ | ⟨u, _, heq⟩)
      · injection heq with _ hu_eq
        subst hu_eq
        simp only [List.length_cons, (mem_wordsOfLen_iff k u).mp hu]
      · injection heq with hb _; cases hb
    · intro hl
      have hys : ys.length = k := Nat.succ.inj hl
      exact Or.inl ⟨ys, (mem_wordsOfLen_iff k ys).mpr hys, rfl⟩
  | k + 1, true :: ys => by
    rw [wordsOfLen, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨u, _, heq⟩ | ⟨u, hu, heq⟩)
      · injection heq with hb _; cases hb
      · injection heq with _ hu_eq
        subst hu_eq
        simp only [List.length_cons, (mem_wordsOfLen_iff k u).mp hu]
    · intro hl
      have hys : ys.length = k := Nat.succ.inj hl
      exact Or.inr ⟨ys, (mem_wordsOfLen_iff k ys).mpr hys, rfl⟩

def wordsUpTo : Nat → List Word
  | 0 => [[]]
  | k + 1 => wordsUpTo k ++ wordsOfLen (k + 1)

theorem mem_wordsUpTo_iff : ∀ (B : Nat) (y : Word), y ∈ wordsUpTo B ↔ y.length ≤ B
  | 0, [] => ⟨fun _ => Nat.le_refl 0, fun _ => List.mem_singleton_self []⟩
  | 0, _ :: _ => by
    constructor
    · intro h; cases List.mem_singleton.mp h
    · intro h; exact absurd h (Nat.not_succ_le_zero _)
  | k + 1, y => by
    rw [wordsUpTo, List.mem_append, mem_wordsUpTo_iff k y, mem_wordsOfLen_iff (k + 1) y]
    constructor
    · rintro (h | h)
      · exact Nat.le_succ_of_le h
      · exact h ▸ Nat.le_refl _
    · intro h
      by_cases hle : y.length ≤ k
      · exact Or.inl hle
      · exact Or.inr (by omega)

def encodeNPSpec (s : OTMSpec) (cw dw : Nat) : Nat :=
  encodeNatList [encodeSpec s, cw, dw]

def decodeNPSpec (e : Nat) : Option (OTMSpec × Nat × Nat) :=
  match decodeNatList e with
  | [es, cw, dw] =>
    match decodeSpec es with
    | some s => some (s, cw, dw)
    | none => none
  | _ => none

theorem decodeNPSpec_encodeNPSpec (s : OTMSpec) (cw dw : Nat) :
    decodeNPSpec (encodeNPSpec s cw dw) = some (s, cw, dw) := by
  unfold encodeNPSpec decodeNPSpec
  rw [decode_encodeNatList]
  dsimp only
  rw [decodeSpec_encodeSpec]

def npWitBound (cw dw m : Nat) : Nat := cw * (m + 1) ^ dw

def npStepBound (cv dv cw dw m : Nat) : Nat :=
  cv * (2 * m + 2 + npWitBound cw dw m + 1) ^ dv

theorem verifier_budget_le_npStepBound (cv dv cw dw : Nat) (x y : Word)
    (hy : y.length ≤ npWitBound cw dw x.length) :
    cv * ((tpair x y).length + 1) ^ dv ≤ npStepBound cv dv cw dw x.length := by
  have htp : (tpair x y).length + 1 ≤ 2 * x.length + 2 + npWitBound cw dw x.length + 1 := by
    have hl : (tpair x y).length = 2 * x.length + 2 + y.length := by
      simp [tpair, dbl_length]
      omega
    omega
  exact Nat.mul_le_mul_left cv (Nat.pow_le_pow_left htp dv)

/-- Length-padded collapsing query word `tpair (decodeWord e) (tpair x (replicate pad true))`. -/
def collapseQueryWord (e : Nat) (x : Word) (pad : Nat) : Word :=
  tpair (decodeWord e) (tpair x (List.replicate pad true))

theorem collapseQueryWord_len_gt (e : Nat) (x : Word) (M : Nat) :
    M < (collapseQueryWord e x (M + 1)).length := by
  unfold collapseQueryWord
  simp [tpair, dbl_length]
  omega

/-- Fuel-recursive collapsing oracle testing bounded-witness acceptance on queries strictly shorter
    than the padded query word. -/
def bgsCollapseFuel : Nat → Word → Bool
  | 0, _ => false
  | fuel + 1, w =>
    let p1 := dec w
    let e := encodeWord p1.1
    let x := (dec p1.2).1
    match decodeNPSpec e with
    | none => false
    | some (s, cw, dw) =>
      let B := npWitBound cw dw x.length
      let T := npStepBound s.c s.d cw dw x.length
      if T < w.length ∧ T ≤ fuel then
        (wordsUpTo B).any (fun y =>
          match (otmTrace (bgsCollapseFuel fuel) s.p T (otmInit s.start (tpair x y))).1 with
          | some z => s.accept z.q
          | none => false)
      else
        false

private theorem list_any_congr {α : Type} (xs : List α) (f g : α → Bool)
    (hfg : ∀ a ∈ xs, f a = g a) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.any_cons]
    rw [hfg a (List.mem_cons_self ..), ih (fun b hb => hfg b (List.mem_cons_of_mem _ hb))]

theorem bgsCollapseFuel_stabilize :
    ∀ (f₁ f₂ : Nat) (w : Word), w.length ≤ f₁ → w.length ≤ f₂ →
      bgsCollapseFuel f₁ w = bgsCollapseFuel f₂ w := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ w hw₁ _
    have hw0 : w.length = 0 := Nat.le_zero.mp hw₁
    cases f₂ with
    | zero => rfl
    | succ t₂ =>
      unfold bgsCollapseFuel
      dsimp only
      cases decodeNPSpec (encodeWord (dec w).1) with
      | none => rfl
      | some scd =>
        rcases scd with ⟨s, cw, dw⟩
        dsimp only
        rw [if_neg (by omega)]
  | succ t₁ ih =>
    intro f₂ w hw₁ hw₂
    cases f₂ with
    | zero =>
      have hw0 : w.length = 0 := Nat.le_zero.mp hw₂
      unfold bgsCollapseFuel
      dsimp only
      cases decodeNPSpec (encodeWord (dec w).1) with
      | none => rfl
      | some scd =>
        rcases scd with ⟨s, cw, dw⟩
        dsimp only
        rw [if_neg (by omega)]
    | succ t₂ =>
      unfold bgsCollapseFuel
      dsimp only
      cases decodeNPSpec (encodeWord (dec w).1) with
      | none => rfl
      | some scd =>
        rcases scd with ⟨s, cw, dw⟩
        dsimp only
        by_cases hT : npStepBound s.c s.d cw dw (dec (dec w).2).1.length < w.length
        · have hc₁ : npStepBound s.c s.d cw dw (dec (dec w).2).1.length < w.length ∧
              npStepBound s.c s.d cw dw (dec (dec w).2).1.length ≤ t₁ := ⟨hT, by omega⟩
          have hc₂ : npStepBound s.c s.d cw dw (dec (dec w).2).1.length < w.length ∧
              npStepBound s.c s.d cw dw (dec (dec w).2).1.length ≤ t₂ := ⟨hT, by omega⟩
          rw [if_pos hc₁, if_pos hc₂]
          apply list_any_congr
          intro y _
          have hag : ∀ q ∈ (otmTrace (bgsCollapseFuel t₁) s.p
              (npStepBound s.c s.d cw dw (dec (dec w).2).1.length)
              (otmInit s.start (tpair (dec (dec w).2).1 y))).2.2,
              bgsCollapseFuel t₁ q = bgsCollapseFuel t₂ q := by
            intro q hq
            have hqlt := otmTrace_init_query_len_lt (bgsCollapseFuel t₁) s.p s.start
              (tpair (dec (dec w).2).1 y) _ hq
            exact ih t₂ q (by omega) (by omega)
          rw [otmTrace_agree (bgsCollapseFuel t₁) (bgsCollapseFuel t₂) s.p _ _ hag]
        · rw [if_neg (fun h => hT h.1), if_neg (fun h => hT h.1)]

/-- Computable collapsing Baker–Gill–Solovay oracle (`P^A = NP^A`). -/
def bgsCollapseOracle (w : Word) : Bool :=
  bgsCollapseFuel w.length w

theorem bgsCollapseOracle_query (s : OTMSpec) (cw dw M : Nat) (x : Word)
    (hM : npStepBound s.c s.d cw dw x.length ≤ M) :
    bgsCollapseOracle (collapseQueryWord (encodeNPSpec s cw dw) x (M + 1)) =
      (wordsUpTo (npWitBound cw dw x.length)).any (fun y =>
        match (otmTrace bgsCollapseOracle s.p (npStepBound s.c s.d cw dw x.length)
            (otmInit s.start (tpair x y))).1 with
        | some z => s.accept z.q
        | none => false) := by
  let w := collapseQueryWord (encodeNPSpec s cw dw) x (M + 1)
  change bgsCollapseFuel w.length w = _
  have hMlt : M < w.length := collapseQueryWord_len_gt (encodeNPSpec s cw dw) x M
  have hTlt : npStepBound s.c s.d cw dw x.length < w.length := Nat.lt_of_le_of_lt hM hMlt
  have hwpos : 0 < w.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hMlt
  have hlen_succ : w.length = (w.length - 1) + 1 := by omega
  rw [hlen_succ]
  unfold bgsCollapseFuel
  have hp1 : dec w = (decodeWord (encodeNPSpec s cw dw), tpair x (List.replicate (M + 1) true)) := by
    unfold w collapseQueryWord; exact dec_tpair _ _
  have hp2 : dec (tpair x (List.replicate (M + 1) true)) = (x, List.replicate (M + 1) true) :=
    dec_tpair _ _
  dsimp only
  rw [hp1]
  dsimp only
  rw [encode_decodeWord, decodeNPSpec_encodeNPSpec, hp2]
  dsimp only
  have hc : npStepBound s.c s.d cw dw x.length < w.length ∧
      npStepBound s.c s.d cw dw x.length ≤ w.length - 1 := ⟨hTlt, by omega⟩
  rw [if_pos hc]
  apply list_any_congr
  intro y _
  have hag : ∀ q ∈ (otmTrace (bgsCollapseFuel (w.length - 1)) s.p
      (npStepBound s.c s.d cw dw x.length) (otmInit s.start (tpair x y))).2.2,
      bgsCollapseFuel (w.length - 1) q = bgsCollapseOracle q := by
    intro q hq
    have hqlt := otmTrace_init_query_len_lt (bgsCollapseFuel (w.length - 1)) s.p s.start
      (tpair x y) _ hq
    exact bgsCollapseFuel_stabilize (w.length - 1) q.length q (by omega) (Nat.le_refl _)
  rw [otmTrace_agree (bgsCollapseFuel (w.length - 1)) bgsCollapseOracle s.p _ _ hag]

/-- 4-state postlude appended to a `CleanProgram` `cp`:
    when `cp.machine` halts on the blank before `(cp.result w).1`, step right across the output
    word copying each bit onto the oracle tape, then issue a single `.query` and halt. -/
def cleanQueryProg (cp : CleanProgram) : OTMProgram (cp.states + 4) :=
  fun i a =>
    Fin.addCases
      (fun q =>
        match cp.machine q a with
        | some (q', act) => some (.tape (Fin.castAdd 4 q') act)
        | none => some (.tape (Fin.natAdd cp.states ⟨0, by decide⟩) .moveRight))
      (fun s =>
        match s.val, a with
        | 0, some b => some (.writeOracle (Fin.natAdd cp.states ⟨1, by decide⟩) b)
        | 0, none =>
          some (.query (Fin.natAdd cp.states ⟨2, by decide⟩) (Fin.natAdd cp.states ⟨3, by decide⟩))
        | 1, _ => some (.tape (Fin.natAdd cp.states ⟨0, by decide⟩) .moveRight)
        | _, _ => none)
      i

private def liftCleanCfg (cp : CleanProgram) (c : Config cp.states) : OTMConfig (cp.states + 4) :=
  ⟨Fin.castAdd 4 c.q, c.head, c.left, c.right, []⟩

private theorem cleanQuery_sim_seg (O : Word → Bool) (cp : CleanProgram) :
    ∀ {c z : Config cp.states} {t : Nat},
      Run cp.machine c t z →
      OTMSeg O (cleanQueryProg cp) (liftCleanCfg cp c) t (liftCleanCfg cp z) [] := by
  intro c z t hrun
  induction hrun with
  | stop _ => exact .refl _
  | @advance c d z t hs _ ih =>
    rcases c with ⟨q, a, l, r⟩
    have hstep : otmStep O (cleanQueryProg cp) (liftCleanCfg cp ⟨q, a, l, r⟩) =
        some (liftCleanCfg cp d, none) := by
      unfold step at hs
      unfold otmStep cleanQueryProg liftCleanCfg
      dsimp only
      rw [Fin.addCases_left]
      cases hm : cp.machine q a with
      | none => rw [hm] at hs; cases hs
      | some pair =>
        rcases pair with ⟨q', act⟩
        rw [hm] at hs
        cases act <;> (cases hs; rfl)
    exact .step hstep ih

private theorem cleanQuery_copy_seg (O : Word → Bool) (cp : CleanProgram) :
    ∀ (u : Word) (left : List Cell) (hi : Nat) (ora : Word),
      OTMSeg O (cleanQueryProg cp)
        ⟨Fin.natAdd cp.states ⟨0, by decide⟩,
          (u.map some ++ List.replicate hi none).headD none,
          left,
          (u.map some ++ List.replicate hi none).tail,
          ora⟩
        (2 * u.length)
        ⟨Fin.natAdd cp.states ⟨0, by decide⟩,
          none,
          u.reverse.map some ++ left,
          List.replicate (hi - 1) none,
          u.reverse ++ ora⟩
        [] := by
  intro u
  induction u with
  | nil =>
    intro left hi ora
    simp only [List.map_nil, List.nil_append, List.length_nil, Nat.mul_zero,
      List.reverse_nil, headD_replicate_none, tail_replicate_none]
    exact .refl _
  | cons b u ih =>
    intro left hi ora
    simp only [List.map_cons, List.cons_append, List.headD_cons, List.tail_cons]
    have hs1 : otmStep O (cleanQueryProg cp)
        ⟨Fin.natAdd cp.states ⟨0, by decide⟩, some b, left,
          u.map some ++ List.replicate hi none, ora⟩ =
        some (⟨Fin.natAdd cp.states ⟨1, by decide⟩, some b, left,
          u.map some ++ List.replicate hi none, b :: ora⟩, none) := by
      unfold otmStep cleanQueryProg
      dsimp only
      rw [Fin.addCases_right]
      rfl
    have hs2 : otmStep O (cleanQueryProg cp)
        ⟨Fin.natAdd cp.states ⟨1, by decide⟩, some b, left,
          u.map some ++ List.replicate hi none, b :: ora⟩ =
        some (⟨Fin.natAdd cp.states ⟨0, by decide⟩,
          (u.map some ++ List.replicate hi none).headD none,
          some b :: left,
          (u.map some ++ List.replicate hi none).tail,
          b :: ora⟩, none) := by
      unfold otmStep cleanQueryProg
      dsimp only
      rw [Fin.addCases_right]
      rfl
    have hrec := ih (some b :: left) hi (b :: ora)
    have hrev1 : (b :: u).reverse.map some ++ left = u.reverse.map some ++ (some b :: left) := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    have hrev2 : (b :: u).reverse ++ ora = u.reverse ++ (b :: ora) := by
      simp [List.reverse_cons, List.append_assoc]
    have hlen : 2 * (b :: u).length = (2 * u.length + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hlen, hrev1, hrev2]
    exact .step hs1 (.step hs2 hrec)

/-- Any polynomial-time `CleanProgram` with polynomially bounded output length induces an
    `OracleP O` decider for `fun w => O (cp.result w).1 = true`. -/
theorem oracleP_of_cleanQuery (O : Word → Bool) (cp : CleanProgram)
    (hpoly : PolyProg model cp)
    (houtLen : ∃ co do_, ∀ w : Word, ((cp.result w).1).length ≤ co * (w.length + 1) ^ do_) :
    OracleP O (fun w => O (cp.result w).1 = true) := by
  obtain ⟨ct, dt, htime⟩ := hpoly
  obtain ⟨co, do_, hlen⟩ := houtLen
  have htot : PolyBounded (fun m => ct * (m + 1) ^ dt + 2 * (co * (m + 1) ^ do_) + 2) :=
    polyBounded_add
      (polyBounded_add (polyBounded_powBound ct dt)
        (polyBounded_mul (polyBounded_const 2) (polyBounded_powBound co do_)))
      (polyBounded_const 2)
  obtain ⟨cf, df, hcf⟩ := htot
  refine ⟨cp.states + 4, cleanQueryProg cp, Fin.castAdd 4 cp.entry,
    (fun q => decide (q.val = cp.states + 2)), cf, df, fun w => ?_⟩
  obtain ⟨halt, lo, hi, hrun⟩ := cp.runs w 0 0
  have hstop : cp.machine halt none = none := by
    have hterm : ∀ {a b : Config cp.states} {k : Nat}, Run cp.machine a k b → step cp.machine b = none := by
      intro a b k hr; induction hr with | stop s => exact s | advance _ _ ih => exact ih
    have heq := hterm hrun
    cases hm : cp.machine halt none with
    | none => rfl
    | some v => obtain ⟨s, act⟩ := v; cases act <;> simp [step, ready, hm] at heq
  have hseg1 := cleanQuery_sim_seg O cp hrun
  have hinit_eq : liftCleanCfg cp (ready cp.entry w 0 0) = otmInit (Fin.castAdd 4 cp.entry) w := by
    unfold liftCleanCfg ready otmInit; simp
  rw [hinit_eq] at hseg1
  let out := (cp.result w).1
  have hs_enter : otmStep O (cleanQueryProg cp) (liftCleanCfg cp (ready halt out lo hi)) =
      some (⟨Fin.natAdd cp.states ⟨0, by decide⟩,
        (out.map some ++ List.replicate hi none).headD none,
        none :: List.replicate lo none,
        (out.map some ++ List.replicate hi none).tail,
        []⟩, none) := by
    unfold otmStep cleanQueryProg liftCleanCfg ready
    dsimp only
    rw [Fin.addCases_left, hstop]
  have hseg2 := cleanQuery_copy_seg O cp out (none :: List.replicate lo none) hi []
  rw [List.append_nil] at hseg2
  let qEnd : Fin (cp.states + 4) :=
    if O out then Fin.natAdd cp.states ⟨2, by decide⟩ else Fin.natAdd cp.states ⟨3, by decide⟩
  have hs_query : otmStep O (cleanQueryProg cp)
      ⟨Fin.natAdd cp.states ⟨0, by decide⟩, none,
        out.reverse.map some ++ (none :: List.replicate lo none),
        List.replicate (hi - 1) none, out.reverse⟩ =
      some (⟨qEnd, none,
        out.reverse.map some ++ (none :: List.replicate lo none),
        List.replicate (hi - 1) none, []⟩, some out) := by
    unfold otmStep cleanQueryProg qEnd
    dsimp only
    rw [Fin.addCases_right]
    simp [List.reverse_reverse]
  have hs_halt : otmStep O (cleanQueryProg cp)
      ⟨qEnd, none,
        out.reverse.map some ++ (none :: List.replicate lo none),
        List.replicate (hi - 1) none, []⟩ = none := by
    unfold otmStep cleanQueryProg qEnd
    cases ho : O out <;> (simp only [Bool.false_eq_true, if_false, if_true]; rw [Fin.addCases_right]; rfl)
  have htail : OTMRun O (cleanQueryProg cp)
      (liftCleanCfg cp (ready halt out lo hi)) (2 * out.length + 2)
      ⟨qEnd, none,
        out.reverse.map some ++ (none :: List.replicate lo none),
        List.replicate (hi - 1) none, []⟩ [out] := by
    have hqrun : OTMRun O (cleanQueryProg cp)
        ⟨Fin.natAdd cp.states ⟨0, by decide⟩, none,
          out.reverse.map some ++ (none :: List.replicate lo none),
          List.replicate (hi - 1) none, out.reverse⟩ 1 _ [out] :=
      .advance hs_query (.stop hs_halt)
    have hcopy_run := otmSeg_to_run hseg2 hqrun
    rw [List.nil_append] at hcopy_run
    exact .advance hs_enter hcopy_run
  have hfull := otmSeg_to_run hseg1 htail
  rw [List.nil_append] at hfull
  refine ⟨_, (cp.result w).2 + (2 * out.length + 2), [out], hfull, ?_, ?_⟩
  · have ht1 : (cp.result w).2 ≤ ct * (w.length + 1) ^ dt := htime w
    have hl1 : out.length ≤ co * (w.length + 1) ^ do_ := hlen w
    have hcfw := hcf w.length
    dsimp only at hcfw ⊢
    omega
  · dsimp only [qEnd]
    cases ho : O out <;> simp [Fin.natAdd]

section CollapseStackBuilder

open OmegaCodex.Computation.BinaryStackTape
open OmegaCodex.Computation.StackRoutines
open OmegaCodex.Computation.StackTransfers
open OmegaCodex.Computation.StackCounting
open OmegaCodex.Computation.TapePairMap
open OmegaCodex.Computation.UnaryWitnessBudget

private def pushWord0 : Word → Routine 7
  | [] => skip 7
  | b :: bs => seq (pushWord0 bs) (push (0 : Fin 7) b)

private theorem pushWord0_done :
    ∀ (hdr : Word) (tail : List Word),
      ∃ t, t ≤ 2 * hdr.length ∧ (pushWord0 hdr).Done ([] :: tail) (hdr :: tail) t
  | [], tail => ⟨0, Nat.le_refl 0, skip_done ([] :: tail)⟩
  | b :: bs, tail => by
    obtain ⟨t, ht, hbs⟩ := pushWord0_done bs tail
    have hb := push_done [] tail bs b (0 : Fin 7) rfl
    exact ⟨t + 1 + 1, by simp only [List.length_cons]; omega, seq_done hbs hb⟩

private def collapseQueryRoutine (hdr : Word) (C D : Nat) : Routine 7 :=
  seq (prepare C D)
    (seq (clear (3 : Fin 7))
      (seq (push (2 : Fin 7) true)
        (seq (reverseOnto false (2 : Fin 7) (4 : Fin 7))
          (seq (joinPair 1)
            (seq (reverseOnto false (0 : Fin 7) (4 : Fin 7))
              (seq (pushWord0 hdr) (joinPair 1)))))))

private theorem collapseQueryRoutine_done (hdr : Word) (C D : Nat) (x : Word) :
    let M := C * (x.length + 1) ^ D
    ∃ t,
      t ≤ prepareTicks C D x.length + 60 * (hdr.length + x.length + M + 1) ∧
      (collapseQueryRoutine hdr C D).Done
        (cells 6 x)
        (cells 6 (tpair hdr (tpair x (tokens (M + 1)))))
        t := by
  intro M
  have h1 := prepare_done C D x []
  have h2 := clear_done (3 : Fin 7) [x, [], tokens M] (tokens (x.length + 1)) [[], [], []] rfl
  have h3 := push_done [x, []] [[], [], [], []] (tokens M) true (2 : Fin 7) rfl
  have h4 := transfer_done false (2 : Fin 7) (4 : Fin 7)
    (fun s d => [x, [], s, [], d, [], []])
    (fun d => ⟨[x, []], [[], d, [], []], rfl, fun _ => rfl⟩)
    (fun s => ⟨[x, [], s, []], [[], []], rfl, fun _ => rfl⟩)
    (tokens (M + 1)) []
  simp only [copyBits, Bool.false_eq_true, if_false, List.append_nil, tokens,
    List.length_replicate] at h2 h3 h4
  obtain ⟨t5, ht5, h5⟩ := join_done 1 x (List.replicate (M + 1) true) [[]]
  let u := tpair x (List.replicate (M + 1) true)
  have h6 := transfer_done false (0 : Fin 7) (4 : Fin 7)
    (fun s d => [s, [], [], [], d, [], []])
    (fun d => ⟨[], [[], [], [], d, [], []], rfl, fun _ => rfl⟩)
    (fun s => ⟨[s, [], [], []], [[], []], rfl, fun _ => rfl⟩)
    u []
  simp only [copyBits, Bool.false_eq_true, if_false, List.append_nil] at h6
  obtain ⟨t7, ht7, h7⟩ := pushWord0_done hdr [[], [], [], u.reverse, [], []]
  obtain ⟨t8, ht8, h8⟩ := join_done 1 hdr u [[]]
  have hcells_in : cells 6 x = layout x [] [] [] [] [] [] := rfl
  have hcells_out : frame (tpair hdr u) [] [] [[]] =
      cells 6 (tpair hdr (tpair x (List.replicate (M + 1) true))) := rfl
  have hall := seq_done h1 (seq_done h2 (seq_done h3 (seq_done h4
    (seq_done h5 (seq_done h6 (seq_done h7 h8))))))
  rw [← hcells_in] at hall
  change (collapseQueryRoutine hdr C D).Done (cells 6 x)
    (frame (tpair hdr u) [] [] [[]]) _ at hall
  rw [hcells_out] at hall
  have hu_len : u.length = 2 * x.length + 2 + (M + 1) := by
    dsimp only [u]; simp [tpair, dbl_length]; omega
  refine ⟨_, ?_, hall⟩
  simp only [List.length_replicate] at ht5
  omega

private def collapseQueryContract (e C D : Nat) :
    Contract (k := 6) (collapseQueryRoutine (decodeWord e) C D) where
  output x := collapseQueryWord e x (C * (x.length + 1) ^ D + 1)
  limit x :=
    prepareTicks C D x.length +
      60 * ((decodeWord e).length + x.length + C * (x.length + 1) ^ D + 1)
  terminates x := collapseQueryRoutine_done (decodeWord e) C D x

def collapseQueryClean (e C D : Nat) : CleanProgram :=
  program (collapseQueryRoutine (decodeWord e) C D) (collapseQueryContract e C D)

theorem collapseQueryClean_out (e C D : Nat) (x : Word) :
    ((collapseQueryClean e C D).result x).1 =
      collapseQueryWord e x (C * (x.length + 1) ^ D + 1) :=
  program_output _ (collapseQueryContract e C D) x

theorem collapseQueryClean_poly (e C D : Nat) :
    PolyProg model (collapseQueryClean e C D) := by
  let f : Nat → Nat := fun m =>
    prepareTicks C D m + 60 * ((decodeWord e).length + m + C * (m + 1) ^ D + 1)
  have hf : PolyBounded f :=
    polyBounded_add (prepare_poly C D)
      (polyBounded_mul (polyBounded_const 60)
        (polyBounded_add
          (polyBounded_add
            (polyBounded_add (polyBounded_const (decodeWord e).length) polyBounded_id)
            (polyBounded_powBound C D))
          (polyBounded_const 1)))
  exact program_poly _ (collapseQueryContract e C D) f hf (fun _ => Nat.le_refl _)

theorem collapseQueryClean_out_len (e C D : Nat) :
    ∃ co do_, ∀ w : Word, (((collapseQueryClean e C D).result w).1).length ≤ co * (w.length + 1) ^ do_ := by
  have hpb : PolyBounded (fun m =>
      2 * (decodeWord e).length + 2 * m + C * (m + 1) ^ D + 5) :=
    polyBounded_add
      (polyBounded_add
        (polyBounded_add (polyBounded_const (2 * (decodeWord e).length))
          (polyBounded_mul (polyBounded_const 2) polyBounded_id))
        (polyBounded_powBound C D))
      (polyBounded_const 5)
  obtain ⟨co, do_, hco⟩ := hpb
  refine ⟨co, do_, fun w => ?_⟩
  rw [collapseQueryClean_out]
  have hl : (collapseQueryWord e w (C * (w.length + 1) ^ D + 1)).length =
      2 * (decodeWord e).length + 2 * w.length + C * (w.length + 1) ^ D + 5 := by
    unfold collapseQueryWord
    simp [tpair, dbl_length]
    omega
  rw [hl]
  exact hco w.length

end CollapseStackBuilder

private theorem polyBounded_pow_nat {f : Nat → Nat} (hf : PolyBounded f) :
    ∀ d : Nat, PolyBounded (fun m => (f m) ^ d)
  | 0 => polyBounded_const 1
  | d + 1 => by
    have hrec := polyBounded_pow_nat hf d
    obtain ⟨c, k, hck⟩ := polyBounded_mul hrec hf
    exact ⟨c, k, fun m => by dsimp only; rw [Nat.pow_succ]; exact hck m⟩

private theorem npStepBound_poly (cv dv cw dw : Nat) :
    PolyBounded (npStepBound cv dv cw dw) := by
  have hinner : PolyBounded (fun m => 2 * m + 2 + npWitBound cw dw m + 1) :=
    polyBounded_add
      (polyBounded_add
        (polyBounded_add (polyBounded_mul (polyBounded_const 2) polyBounded_id)
          (polyBounded_const 2))
        (polyBounded_powBound cw dw))
      (polyBounded_const 1)
  exact polyBounded_mul (polyBounded_const cv) (polyBounded_pow_nat hinner dv)

/-- **Unbounded-Loop Baker–Gill–Solovay Collapsing Oracle (`DER-44987`):**
    Under the computable length-padded bounded-halting oracle `bgsCollapseOracle`,
    every `OracleNP bgsCollapseOracle` language belongs to `OracleP bgsCollapseOracle`
    (`P^A = NP^A`). -/
theorem bgs_collapsing_oracle : OraclePEqualsNP bgsCollapseOracle := by
  intro lang hnp
  obtain ⟨cw, dw, v, hv, hlang⟩ := hnp
  obtain ⟨nv, pv, startv, accv, cv, dv, hvdec⟩ := hv
  let s : OTMSpec := ⟨nv, pv, startv, accv, cv, dv⟩
  let e := encodeNPSpec s cw dw
  obtain ⟨C, D, hCD⟩ := npStepBound_poly cv dv cw dw
  have horacleP := oracleP_of_cleanQuery bgsCollapseOracle (collapseQueryClean e C D)
    (collapseQueryClean_poly e C D) (collapseQueryClean_out_len e C D)
  obtain ⟨nq, pq, startq, accq, cq, dq, hqdec⟩ := horacleP
  refine ⟨nq, pq, startq, accq, cq, dq, fun x => ?_⟩
  obtain ⟨zq, kq, qsq, hrunq, hkq, hiffq⟩ := hqdec x
  refine ⟨zq, kq, qsq, hrunq, hkq, ?_⟩
  rw [← hiffq]
  dsimp only
  rw [collapseQueryClean_out]
  let M := C * (x.length + 1) ^ D
  have hM : npStepBound s.c s.d cw dw x.length ≤ M := hCD x.length
  rw [bgsCollapseOracle_query s cw dw M x hM, List.any_eq_true]
  rw [hlang x]
  constructor
  · rintro ⟨y, hyl, hvy⟩
    have hy_mem : y ∈ wordsUpTo (npWitBound cw dw x.length) :=
      (mem_wordsUpTo_iff _ y).mpr hyl
    obtain ⟨zv, kv, qsv, hrunv, hkv, hiffv⟩ := hvdec (tpair x y)
    have hkv_le : kv ≤ npStepBound s.c s.d cw dw x.length :=
      Nat.le_trans hkv (verifier_budget_le_npStepBound cv dv cw dw x y hyl)
    have htr := otmRun_trace hrunv (npStepBound s.c s.d cw dw x.length) hkv_le
    refine ⟨y, hy_mem, ?_⟩
    rw [htr]
    exact hiffv.mp hvy
  · rintro ⟨y, hy_mem, hacc⟩
    have hyl : y.length ≤ npWitBound cw dw x.length :=
      (mem_wordsUpTo_iff _ y).mp hy_mem
    obtain ⟨zv, kv, qsv, hrunv, hkv, hiffv⟩ := hvdec (tpair x y)
    have hkv_le : kv ≤ npStepBound s.c s.d cw dw x.length :=
      Nat.le_trans hkv (verifier_budget_le_npStepBound cv dv cw dw x y hyl)
    have htr := otmRun_trace hrunv (npStepBound s.c s.d cw dw x.length) hkv_le
    rw [htr] at hacc
    exact ⟨y, hyl, hiffv.mpr hacc⟩

/-- **Full Two-Sided Baker–Gill–Solovay Relativization (`DER-44987`):**
    Over the same unbounded-loop oracle Turing-machine model extending `StandardTapeClasses`
    (`DER-16233`), there exist computable oracles `B` and `A` such that `P^B ≠ NP^B` and
    `P^A = NP^A`. -/
theorem bgs_full_relativization :
    (∃ B : Word → Bool, ¬ OraclePEqualsNP B) ∧
    (∃ A : Word → Bool, OraclePEqualsNP A) :=
  ⟨⟨bgsOracle, fun h => no_otm_decides_bgs (h _ (searchLang_in_OracleNP bgsOracle))⟩,
   ⟨bgsCollapseOracle, bgs_collapsing_oracle⟩⟩

end OmegaCodex.Computation.OracleTapeBGS

