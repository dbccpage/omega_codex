import computation.PolyTimeClasses
import computation.ErasureCountingAndBarriers

/-!
# Cost-Model Independence & Bounded-Query Oracle Separation for `PEqualsNP` (`OWE-51` Barrier)

Slice 5 of the Witnessed-Difference Erasure campaign (`OWE-51`).
Paired with `Computation.PolyTimeClasses.fnModel_PEqualsNP` (DER-191), establishes that the
proposition `PEqualsNP M pair` is **independent** of the four declared cost-model and pairing
structures (`CostModel`, `PairLen`, `Projection`, `PairTransport`):

1. **Positive side (already in DER-191):** `fnModel` with `tpair` satisfies `CostModel`,
   `PairLen`, `Projection`, and `PairTransport`, and satisfies `PEqualsNP fnModel tpair`.
2. **Negative side (new here):** For every oracle `O : Word → Bool`, the finite-AST adaptive
   oracle-query algebra `OProg` (closed under `id`, `const`, `proj1`, `querySameLen`, `pmap`,
   `guard`, `comp`, and `branch`) instantiates all four structures (`oModel O`, `fnPairLen`,
   `oProjection O`, `oPairTransport O`).
   - Every `OProg` makes at most `queryBudget p` oracle queries (`queries_le_budget`), and its
     output and query log depend only on oracle answers at queried strings (`evalWithLog_agree`).
   - Using an explicit total encoding/decoding `encodeOProg`/`decodeOProg` and constructive
     length-separated stage diagonalization (no `Classical.choice`), we construct a single fixed
     computable oracle `diagOracle : Word → Bool` such that:
       * `searchLang diagOracle` lies in `NP (oModel diagOracle) tpair` (checked by `querySameLen`
         with 1 oracle query and linear cost);
       * no `p : OProg` decides `searchLang diagOracle` (`no_oprog_decides_diag`), hence
         `¬ InP (oModel diagOracle) (searchLang diagOracle)` and `¬ PEqualsNP (oModel diagOracle) tpair`.
3. **Exact scope boundary (Claim Hygiene):** This establishes independence of `PEqualsNP` from the
   abstract `CostModel` + pairing axioms via a bounded-query-per-program oracle algebra; it is
   **not** a full Turing-machine Baker–Gill–Solovay theorem with unbounded-loop oracle Turing
   machines (which remains an explicit follow-up on `StandardTapeClasses`), and `OWE-51` remains
   `OPEN`.

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.CostModelIndependence

open OmegaCodex.Computation.PolyTimeClasses
open OmegaCodex.Computation.ErasureCountingAndBarriers

/-! ## Part 1. Positive-integer bijection `(a, b) ↦ 2^a * (2*b + 1)` and `Word` coding -/

def pairPos (a b : Nat) : Nat := (2 ^ a) * (2 * b + 1)

def factor2 (m : Nat) : Nat × Nat :=
  if h : m > 0 ∧ m % 2 = 0 then
    have hlt : m / 2 < m := Nat.div_lt_self h.1 (by decide)
    let r := factor2 (m / 2)
    (r.1 + 1, r.2)
  else
    (0, m / 2)
termination_by m

theorem factor2_pairPos (a b : Nat) : factor2 (pairPos a b) = (a, b) := by
  induction a with
  | zero =>
    unfold pairPos
    rw [Nat.pow_zero, Nat.one_mul, factor2]
    have hodd : (2 * b + 1) % 2 ≠ 0 := by omega
    have hcond : ¬ (2 * b + 1 > 0 ∧ (2 * b + 1) % 2 = 0) := fun h => hodd h.2
    rw [dif_neg hcond]
    have hdiv : (2 * b + 1) / 2 = b := by omega
    rw [hdiv]
  | succ a ih =>
    unfold pairPos at ih ⊢
    rw [Nat.pow_succ, Nat.mul_right_comm, factor2]
    have hpos : 0 < 2 ^ a * (2 * b + 1) * 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (a := 2) (n := a) (by decide)) (Nat.succ_pos _)) (by decide)
    have heven : (2 ^ a * (2 * b + 1) * 2) % 2 = 0 := by omega
    have hcond : 2 ^ a * (2 * b + 1) * 2 > 0 ∧ (2 ^ a * (2 * b + 1) * 2) % 2 = 0 := ⟨hpos, heven⟩
    rw [dif_pos hcond]
    have hdiv : (2 ^ a * (2 * b + 1) * 2) / 2 = 2 ^ a * (2 * b + 1) := by omega
    have hr : factor2 (2 ^ a * (2 * b + 1) * 2 / 2) = (a, b) := by rw [hdiv]; exact ih
    dsimp only
    rw [hr]

theorem fst_factor2_lt {m : Nat} (hm : 0 < m) : (factor2 m).1 < m := by
  refine Nat.strongRecOn (motive := fun m => 0 < m → (factor2 m).1 < m) m (fun k ih hk => ?_) hm
  rw [factor2]
  by_cases hc : k > 0 ∧ k % 2 = 0
  · rw [dif_pos hc]
    have hlt : k / 2 < k := Nat.div_lt_self hk (by decide)
    have hdiv_pos : 0 < k / 2 := by omega
    have hrec := ih (k / 2) hlt hdiv_pos
    dsimp only
    omega
  · rw [dif_neg hc]; exact hk

theorem snd_factor2_lt {m : Nat} (hm : 0 < m) : (factor2 m).2 < m := by
  refine Nat.strongRecOn (motive := fun m => 0 < m → (factor2 m).2 < m) m (fun k ih hk => ?_) hm
  rw [factor2]
  by_cases hc : k > 0 ∧ k % 2 = 0
  · rw [dif_pos hc]
    have hlt : k / 2 < k := Nat.div_lt_self hk (by decide)
    have hdiv_pos : 0 < k / 2 := by omega
    have hrec := ih (k / 2) hlt hdiv_pos
    dsimp only
    omega
  · rw [dif_neg hc]; dsimp only; omega

def encodeWord : Word → Nat
  | [] => 0
  | false :: rest => 2 * encodeWord rest + 1
  | true :: rest => 2 * encodeWord rest + 2

def decodeWord (n : Nat) : Word :=
  if h : n = 0 then []
  else if n % 2 = 1 then
    have : (n - 1) / 2 < n := by omega
    false :: decodeWord ((n - 1) / 2)
  else
    have : (n - 2) / 2 < n := by omega
    true :: decodeWord ((n - 2) / 2)
termination_by n

theorem decode_encodeWord (w : Word) : decodeWord (encodeWord w) = w := by
  induction w with
  | nil => rw [encodeWord, decodeWord]; rfl
  | cons b rest ih =>
    cases b
    · rw [encodeWord, decodeWord]
      have hne : 2 * encodeWord rest + 1 ≠ 0 := by omega
      have hmod : (2 * encodeWord rest + 1) % 2 = 1 := by omega
      have hdiv : (2 * encodeWord rest + 1 - 1) / 2 = encodeWord rest := by omega
      rw [dif_neg hne, if_pos hmod, hdiv, ih]
    · rw [encodeWord, decodeWord]
      have hne : 2 * encodeWord rest + 2 ≠ 0 := by omega
      have hmod : (2 * encodeWord rest + 2) % 2 ≠ 1 := by omega
      have hdiv : (2 * encodeWord rest + 2 - 2) / 2 = encodeWord rest := by omega
      rw [dif_neg hne, if_neg hmod, hdiv, ih]

/-! ## Part 2. Finite-AST adaptive oracle-query algebra `OProg` -/

inductive OProg where
  | id
  | const (w : Word)
  | proj1
  | querySameLen
  | pmap (p : OProg)
  | guard (c k : Nat) (p : OProg)
  | comp (q p : OProg)
  | branch (cond t f : OProg)
  deriving DecidableEq

/-- Static upper bound on the number of oracle queries a program can issue on any input. -/
def queryBudget : OProg → Nat
  | .id => 0
  | .const _ => 0
  | .proj1 => 0
  | .querySameLen => 1
  | .pmap p => queryBudget p
  | .guard _ _ p => queryBudget p
  | .comp q p => queryBudget p + queryBudget q
  | .branch cond t f => queryBudget cond + max (queryBudget t) (queryBudget f)

/-- Evaluate an oracle program returning `(outputWord, stepCost, queriedWords)`. -/
def evalWithLog (O : Word → Bool) : OProg → Word → Word × Nat × List Word
  | .id, w => (w, 0, [])
  | .const v, _ => (v, v.length, [])
  | .proj1, w => ((dec w).1, w.length + 1, [])
  | .querySameLen, w =>
    let xy := dec w
    if xy.1.length == xy.2.length then
      (if O xy.2 then [true] else [], w.length + 1, [xy.2])
    else
      ([], w.length + 1, [])
  | .pmap p, w =>
    let xy := dec w
    let r := evalWithLog O p xy.1
    (tpair r.1 xy.2, 2 * r.2.1 + 2 * w.length + 2, r.2.2)
  | .guard c k p, w =>
    let xy := dec w
    if xy.2.length ≤ c * (xy.1.length + 1) ^ k then
      let r := evalWithLog O p w
      (r.1, r.2.1 + w.length + 1, r.2.2)
    else
      ([], w.length + 1, [])
  | .comp q p, w =>
    let r1 := evalWithLog O p w
    let r2 := evalWithLog O q r1.1
    (r2.1, r1.2.1 + r2.2.1, r1.2.2 ++ r2.2.2)
  | .branch cond t f, w =>
    let rc := evalWithLog O cond w
    if rc.1 == [true] then
      let rt := evalWithLog O t w
      (rt.1, rc.2.1 + rt.2.1, rc.2.2 ++ rt.2.2)
    else
      let rf := evalWithLog O f w
      (rf.1, rc.2.1 + rf.2.1, rc.2.2 ++ rf.2.2)

theorem evalWithLog_size_law (O : Word → Bool) (p : OProg) :
    ∀ w : Word, (evalWithLog O p w).1.length ≤ (evalWithLog O p w).2.1 + w.length := by
  induction p with
  | id => intro w; simp only [evalWithLog, Nat.zero_add]; exact Nat.le_refl _
  | const v => intro w; simp [evalWithLog]
  | proj1 =>
    intro w
    have h1 := (dec_length w).1
    simp only [evalWithLog]; omega
  | querySameLen =>
    intro w
    simp only [evalWithLog]
    split
    · split <;> simp only [List.length_cons, List.length_nil] <;> omega
    · simp only [List.length_nil]; omega
  | pmap p ih =>
    intro w
    have h1 := ih (dec w).1
    have hd := dec_length w
    simp only [evalWithLog, tpair, List.length_append, dbl_length, List.length_cons]
    omega
  | guard c k p ih =>
    intro w
    simp only [evalWithLog]
    split
    · have h1 := ih w; dsimp only; omega
    · simp only [List.length_nil]; omega
  | comp q p ihq ihp =>
    intro w
    have h1 := ihp w
    have h2 := ihq (evalWithLog O p w).1
    simp only [evalWithLog]
    omega
  | branch cond t f _ iht ihf =>
    intro w
    simp only [evalWithLog]
    split
    · have h1 := iht w; dsimp only; omega
    · have h1 := ihf w; dsimp only; omega

theorem queries_le_budget (O : Word → Bool) (p : OProg) :
    ∀ w : Word, (evalWithLog O p w).2.2.length ≤ queryBudget p := by
  induction p with
  | id => intro _; exact Nat.le_refl 0
  | const _ => intro _; exact Nat.le_refl 0
  | proj1 => intro _; exact Nat.le_refl 0
  | querySameLen =>
    intro w
    simp only [evalWithLog, queryBudget]
    split <;> simp
  | pmap p ih =>
    intro w
    simpa [evalWithLog, queryBudget] using ih (dec w).1
  | guard c k p ih =>
    intro w
    simp only [evalWithLog, queryBudget]
    split
    · exact ih w
    · exact Nat.zero_le _
  | comp q p ihq ihp =>
    intro w
    simp only [evalWithLog, queryBudget, List.length_append]
    have h1 := ihp w
    have h2 := ihq (evalWithLog O p w).1
    omega
  | branch cond t f ihc iht ihf =>
    intro w
    simp only [evalWithLog, queryBudget]
    have hc := ihc w
    split
    · simp only [List.length_append]
      have ht := iht w
      have hm : queryBudget t ≤ max (queryBudget t) (queryBudget f) := Nat.le_max_left ..
      omega
    · simp only [List.length_append]
      have hf := ihf w
      have hm : queryBudget f ≤ max (queryBudget t) (queryBudget f) := Nat.le_max_right ..
      omega

/-- Exact oracle-query locality: two oracles agreeing on every word queried during a run produce
    identical output, cost, and query log. -/
theorem evalWithLog_agree (O₁ O₂ : Word → Bool) (p : OProg) :
    ∀ w : Word,
      (∀ q ∈ (evalWithLog O₁ p w).2.2, O₁ q = O₂ q) →
      evalWithLog O₁ p w = evalWithLog O₂ p w := by
  induction p with
  | id => intro _ _; rfl
  | const _ => intro _ _; rfl
  | proj1 => intro _ _; rfl
  | querySameLen =>
    intro w hag
    simp only [evalWithLog] at hag ⊢
    split at hag
    · rename_i hc
      rw [if_pos hc, if_pos hc]
      have hq : O₁ (dec w).2 = O₂ (dec w).2 := hag (dec w).2 (List.mem_cons_self ..)
      rw [hq]
    · rename_i hc
      rw [if_neg hc, if_neg hc]
  | pmap p ih =>
    intro w hag
    simp only [evalWithLog] at hag ⊢
    rw [ih (dec w).1 hag]
  | guard c k p ih =>
    intro w hag
    simp only [evalWithLog] at hag ⊢
    split at hag
    · rename_i hc
      rw [if_pos hc, if_pos hc, ih w hag]
    · rename_i hc
      rw [if_neg hc, if_neg hc]
  | comp q p ihq ihp =>
    intro w hag
    simp only [evalWithLog] at hag ⊢
    have h1 : evalWithLog O₁ p w = evalWithLog O₂ p w :=
      ihp w (fun u hu => hag u (List.mem_append_left _ hu))
    have h2 : evalWithLog O₁ q (evalWithLog O₁ p w).1 = evalWithLog O₂ q (evalWithLog O₁ p w).1 :=
      ihq (evalWithLog O₁ p w).1 (fun u hu => hag u (List.mem_append_right _ hu))
    rw [← h1, h2]
  | branch cond t f ihc iht ihf =>
    intro w hag
    simp only [evalWithLog] at hag ⊢
    split at hag
    · rename_i hc
      have h1 : evalWithLog O₁ cond w = evalWithLog O₂ cond w :=
        ihc w (fun u hu => hag u (List.mem_append_left _ hu))
      have h2 : evalWithLog O₁ t w = evalWithLog O₂ t w :=
        iht w (fun u hu => hag u (List.mem_append_right _ hu))
      rw [if_pos hc, ← h1, if_pos hc, h2]
    · rename_i hc
      have h1 : evalWithLog O₁ cond w = evalWithLog O₂ cond w :=
        ihc w (fun u hu => hag u (List.mem_append_left _ hu))
      have h2 : evalWithLog O₁ f w = evalWithLog O₂ f w :=
        ihf w (fun u hu => hag u (List.mem_append_right _ hu))
      rw [if_neg hc, ← h1, if_neg hc, h2]

/-! ## Part 3. Instantiating `CostModel`, `Projection`, and `PairTransport` for every oracle `O` -/

def oModel (O : Word → Bool) : CostModel where
  Prog := OProg
  run p w := let r := evalWithLog O p w; (r.1, r.2.1)
  comp := OProg.comp
  κ := 1
  comp_out _ _ _ := rfl
  comp_cost q p x := by
    simp only [evalWithLog, Nat.one_mul]
    omega
  size_law p x := evalWithLog_size_law O p x

def oProjection (O : Word → Bool) : Projection (oModel O) tpair where
  fst := .proj1
  proj_out x y := by
    show (dec (tpair x y)).1 = x
    rw [dec_tpair]
  proj_poly := ⟨1, 1, fun w => by
    show w.length + 1 ≤ 1 * (w.length + 1) ^ 1
    rw [Nat.pow_one, Nat.one_mul]
    exact Nat.le_refl _⟩

def oPairTransport (O : Word → Bool) : PairTransport (oModel O) tpair where
  pmap := OProg.pmap
  pmap_out h x y := by
    show tpair (evalWithLog O h (dec (tpair x y)).1).1 (dec (tpair x y)).2 =
      tpair (evalWithLog O h x).1 y
    rw [dec_tpair]
  pmap_poly h hh := by
    obtain ⟨c, k, hb⟩ := hh
    have hpoly : PolyBounded (fun n => 2 * (c * (n + 1) ^ k) + 2 * n + 2) :=
      polyBounded_add
        (polyBounded_add
          (polyBounded_mul (polyBounded_const 2) (polyBounded_powBound c k))
          (polyBounded_mul (polyBounded_const 2) polyBounded_id))
        (polyBounded_const 2)
    obtain ⟨c', k', hF⟩ := hpoly
    refine ⟨c', k', fun w => Nat.le_trans ?_ (hF w.length)⟩
    dsimp only [CostModel.steps, oModel, evalWithLog]
    have h1 : (evalWithLog O h (dec w).1).2.1 ≤ c * (w.length + 1) ^ k :=
      Nat.le_trans (hb (dec w).1) (powBound_mono c k (dec_length w).1)
    omega
  guard := OProg.guard
  guard_out c k e x y := by
    dsimp only [CostModel.out, oModel, evalWithLog]
    rw [dec_tpair]
    split <;> rfl
  guard_poly c k e he := by
    obtain ⟨ce, ke, hbe⟩ := he
    have hpoly : PolyBounded (fun n => ce * (n + 1) ^ ke + n + 1) :=
      polyBounded_add (polyBounded_add (polyBounded_powBound ce ke) polyBounded_id) (polyBounded_const 1)
    obtain ⟨c', k', hF⟩ := hpoly
    refine ⟨c', k', fun w => Nat.le_trans ?_ (hF w.length)⟩
    have h1 := hbe w
    dsimp only [CostModel.steps, oModel, evalWithLog] at h1 ⊢
    split <;> dsimp only <;> omega

/-! ## Part 4. Unary-length oracle search language lies in `NP (oModel O) tpair` -/

def searchLang (O : Word → Bool) (x : Word) : Prop :=
  ∃ y : Word, y.length = x.length ∧ O y = true

theorem searchLang_in_NP (O : Word → Bool) :
    NP (oModel O) tpair (searchLang O) := by
  let V : Word → Prop := fun w => (dec w).1.length = (dec w).2.length ∧ O (dec w).2 = true
  have hV_inP : InP (oModel O) V := by
    refine ⟨.querySameLen, ⟨1, 1, fun w => ?_⟩, fun w => ?_⟩
    · dsimp only [CostModel.steps, oModel, evalWithLog]
      split <;> dsimp only <;> (rw [Nat.pow_one, Nat.one_mul]; exact Nat.le_refl _)
    · dsimp only [CostModel.out, oModel, evalWithLog, V]
      cases hlen : ((dec w).1.length == (dec w).2.length) with
      | false =>
        have hne : (dec w).1.length ≠ (dec w).2.length := fun h => by
          rw [beq_iff_eq.mpr h] at hlen; exact Bool.noConfusion hlen
        simp [hne]
      | true =>
        have heq : (dec w).1.length = (dec w).2.length := beq_iff_eq.mp hlen
        cases hO : O (dec w).2 <;> simp [heq]
  refine ⟨1, 1, V, hV_inP, fun x => ?_⟩
  constructor
  · rintro ⟨y, hyl, hyO⟩
    refine ⟨y, ?_, ?_⟩
    · rw [Nat.pow_one, Nat.one_mul]; omega
    · unfold V; rw [dec_tpair]; exact ⟨hyl.symm, hyO⟩
  · rintro ⟨y, _, hV⟩
    unfold V at hV
    rw [dec_tpair] at hV
    exact ⟨y, hV.1.symm, hV.2⟩

/-! ## Part 5. Explicit total coding of `OProg` into `Nat` (for constructive diagonalization) -/

def encodeOProg : OProg → Nat
  | .id => 0
  | .const w => 8 * encodeWord w + 1
  | .proj1 => 2
  | .querySameLen => 3
  | .pmap p => 8 * encodeOProg p + 4
  | .guard c k p => 8 * pairPos c (pairPos k (encodeOProg p)) + 5
  | .comp q p => 8 * pairPos (encodeOProg q) (encodeOProg p) + 6
  | .branch cond t f => 8 * pairPos (encodeOProg cond) (pairPos (encodeOProg t) (encodeOProg f)) + 7

def decodeOProg (n : Nat) : Option OProg :=
  let payload := n / 8
  match n % 8 with
  | 0 => if payload = 0 then some .id else none
  | 1 => some (.const (decodeWord payload))
  | 2 => if payload = 0 then some .proj1 else none
  | 3 => if payload = 0 then some .querySameLen else none
  | 4 =>
    if hlt : payload < n then
      (decodeOProg payload).map OProg.pmap
    else none
  | 5 =>
    if hpos : 0 < payload then
      let r1 := factor2 payload
      if hpos2 : 0 < r1.2 then
        let r2 := factor2 r1.2
        have hlt1 : r1.2 < payload := snd_factor2_lt hpos
        have hlt2 : r2.2 < r1.2 := snd_factor2_lt hpos2
        have : r2.2 < n := by omega
        (decodeOProg r2.2).map (OProg.guard r1.1 r2.1)
      else none
    else none
  | 6 =>
    if hpos : 0 < payload then
      let r := factor2 payload
      have hlt1 : r.1 < payload := fst_factor2_lt hpos
      have hlt2 : r.2 < payload := snd_factor2_lt hpos
      have : r.1 < n := by omega
      have : r.2 < n := by omega
      match decodeOProg r.1, decodeOProg r.2 with
      | some q, some p => some (.comp q p)
      | _, _ => none
    else none
  | _ =>
    if hpos : 0 < payload then
      let r1 := factor2 payload
      if hpos2 : 0 < r1.2 then
        let r2 := factor2 r1.2
        have hltc : r1.1 < payload := fst_factor2_lt hpos
        have hlt1 : r1.2 < payload := snd_factor2_lt hpos
        have hltt : r2.1 < r1.2 := fst_factor2_lt hpos2
        have hltf : r2.2 < r1.2 := snd_factor2_lt hpos2
        have : r1.1 < n := by omega
        have : r2.1 < n := by omega
        have : r2.2 < n := by omega
        match decodeOProg r1.1, decodeOProg r2.1, decodeOProg r2.2 with
        | some cond, some t, some f => some (.branch cond t f)
        | _, _, _ => none
      else none
    else none
termination_by n

private theorem pairPos_pos (a b : Nat) : 0 < pairPos a b :=
  Nat.mul_pos (Nat.pow_pos (a := 2) (n := a) (by decide)) (Nat.succ_pos _)

theorem decode_encodeOProg (p : OProg) : decodeOProg (encodeOProg p) = some p := by
  induction p with
  | id => rw [encodeOProg, decodeOProg]; rfl
  | const w =>
    rw [encodeOProg, decodeOProg]
    have hdiv : (8 * encodeWord w + 1) / 8 = encodeWord w := by omega
    have hmod : (8 * encodeWord w + 1) % 8 = 1 := by omega
    simp only [hdiv, hmod, decode_encodeWord]
  | proj1 => rw [encodeOProg, decodeOProg]; rfl
  | querySameLen => rw [encodeOProg, decodeOProg]; rfl
  | pmap p ih =>
    rw [encodeOProg, decodeOProg]
    have hdiv : (8 * encodeOProg p + 4) / 8 = encodeOProg p := by omega
    have hmod : (8 * encodeOProg p + 4) % 8 = 4 := by omega
    have hlt : encodeOProg p < 8 * encodeOProg p + 4 := by omega
    simp only [hdiv, hmod, hlt, dite_true, ih, Option.map_some]
  | guard c k p ih =>
    rw [encodeOProg, decodeOProg]
    have hdiv : (8 * pairPos c (pairPos k (encodeOProg p)) + 5) / 8 =
        pairPos c (pairPos k (encodeOProg p)) := by omega
    have hmod : (8 * pairPos c (pairPos k (encodeOProg p)) + 5) % 8 = 5 := by omega
    have hp1 := pairPos_pos c (pairPos k (encodeOProg p))
    have hp2 := pairPos_pos k (encodeOProg p)
    simp only [hdiv, hmod, hp1, dite_true, factor2_pairPos, hp2, ih, Option.map_some]
  | comp q p ihq ihp =>
    rw [encodeOProg, decodeOProg]
    have hdiv : (8 * pairPos (encodeOProg q) (encodeOProg p) + 6) / 8 =
        pairPos (encodeOProg q) (encodeOProg p) := by omega
    have hmod : (8 * pairPos (encodeOProg q) (encodeOProg p) + 6) % 8 = 6 := by omega
    have hp1 := pairPos_pos (encodeOProg q) (encodeOProg p)
    simp only [hdiv, hmod, hp1, dite_true, factor2_pairPos, ihq, ihp]
  | branch cond t f ihc iht ihf =>
    rw [encodeOProg, decodeOProg]
    have hdiv : (8 * pairPos (encodeOProg cond) (pairPos (encodeOProg t) (encodeOProg f)) + 7) / 8 =
        pairPos (encodeOProg cond) (pairPos (encodeOProg t) (encodeOProg f)) := by omega
    have hmod : (8 * pairPos (encodeOProg cond) (pairPos (encodeOProg t) (encodeOProg f)) + 7) % 8 = 7 := by omega
    have hp1 := pairPos_pos (encodeOProg cond) (pairPos (encodeOProg t) (encodeOProg f))
    have hp2 := pairPos_pos (encodeOProg t) (encodeOProg f)
    simp only [hdiv, hmod, hp1, dite_true, factor2_pairPos, hp2, ihc, iht, ihf]

/-! ## Part 6. Constructive pigeonhole & stage-by-stage diagonalizing oracle `diagOracle` -/

private theorem allBitsHead_card (n : Nat) : (allBitsHead n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBitsHead, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

private theorem filter_beq_nil_of_not_mem {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {a : α}
    (h : a ∉ xs) : xs.filter (· == a) = [] := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have hba : b ≠ a := fun he => h (he ▸ List.mem_cons_self ..)
    have hbf : (b == a) = false := beq_false_of_ne hba
    simp only [List.filter_cons, hbf, Bool.false_eq_true, if_false]
    exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

private theorem filter_beq_nodup_le_one {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (hnd : xs.Nodup) (q : α) : (xs.filter (· == q)).length ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le 1
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases h : (a == q) with
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false]
      exact ih hnd.2
    | true =>
      have haq : a = q := beq_iff_eq.mp h
      subst haq
      have hzero : (rest.filter (· == a)).length = 0 := by
        rw [filter_beq_nil_of_not_mem hnd.1]; rfl
      simp only [List.filter_cons, h, if_true, List.length_cons, hzero]
      exact Nat.le_refl 1

private theorem filter_contains_le {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (hnd : xs.Nodup) (qs : List α) :
    (xs.filter fun y => qs.contains y).length ≤ qs.length := by
  induction qs with
  | nil =>
    have hnil : ∀ ys : List α, (ys.filter fun _ => false) = [] := fun ys => by
      induction ys with
      | nil => rfl
      | cons _ _ ih => simp only [List.filter_cons, Bool.false_eq_true, if_false, ih]
    simp only [List.contains_nil, hnil xs, List.length_nil]
    exact Nat.le_refl 0
  | cons q rest ih =>
    have hsplit : ∀ {ys : List α},
        (ys.filter fun y => (q :: rest).contains y).length ≤
        (ys.filter (· == q)).length + (ys.filter fun y => rest.contains y).length := by
      intro ys
      induction ys with
      | nil => exact Nat.le_refl 0
      | cons y ys ihy =>
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        have hhead : (q :: rest).contains y = (y == q || rest.contains y) := List.contains_cons
        rw [hhead]
        cases h1 : (y == q) <;> cases h2 : rest.contains y <;>
          simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true,
            List.length_cons] <;> omega
    have h1 := filter_beq_nodup_le_one hnd q
    have h2 := hsplit (ys := xs)
    simp only [List.length_cons]
    omega

private theorem filter_compl_sum {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega

/-- Constructive choice of the first length-`L` word not occurring in `qs`. -/
def firstUnqueried (L : Nat) (qs : List Word) : Option Word :=
  ((allBitsHead L).filter fun y => !(qs.contains y)).head?

theorem firstUnqueried_some {L : Nat} {qs : List Word} (hlt : qs.length < 2 ^ L) :
    ∃ y, firstUnqueried L qs = some y ∧ y.length = L ∧ qs.contains y = false := by
  have hle := filter_contains_le (allBitsHead_nodup L) qs
  have hcard := allBitsHead_card L
  have hsum : ((allBitsHead L).filter fun y => qs.contains y).length +
      ((allBitsHead L).filter fun y => !(qs.contains y)).length = 2 ^ L := by
    rw [← hcard]; exact filter_compl_sum (allBitsHead L) (fun y => qs.contains y)
  have hpos : 0 < ((allBitsHead L).filter fun y => !(qs.contains y)).length :=
    Nat.lt_of_add_lt_add_left (n := ((allBitsHead L).filter fun y => qs.contains y).length)
      (by rw [Nat.add_zero, hsum]; exact Nat.lt_of_le_of_lt hle hlt)
  unfold firstUnqueried
  cases hf : ((allBitsHead L).filter fun y => !(qs.contains y)) with
  | nil => rw [hf] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  | cons y rest =>
    have hmem : y ∈ (allBitsHead L).filter fun y => !(qs.contains y) := by
      rw [hf]; exact List.mem_cons_self ..
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hmem
    refine ⟨y, rfl, allBitsHead_length L y h1, ?_⟩
    cases hc : qs.contains y
    · rfl
    · rw [hc] at h2; exact Bool.noConfusion h2

def maxQueryLen (base : Nat) (qs : List Word) : Nat :=
  qs.foldl (fun acc w => max acc w.length) base

private theorem maxQueryLen_ge_base (base : Nat) (qs : List Word) :
    base ≤ maxQueryLen base qs := by
  unfold maxQueryLen
  induction qs generalizing base with
  | nil => exact Nat.le_refl base
  | cons w ws ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left base w.length) (ih (max base w.length))

private theorem maxQueryLen_ge_mem (base : Nat) (qs : List Word) :
    ∀ w ∈ qs, w.length ≤ maxQueryLen base qs := by
  unfold maxQueryLen
  induction qs generalizing base with
  | nil => intro _ h; exact nomatch h
  | cons u us ih =>
    intro w hw
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Nat.le_trans (Nat.le_max_right base w.length) (maxQueryLen_ge_base (max base w.length) us)
    · exact ih (max base u.length) w hw'

/-- Stage-by-stage diagonalization state `(nextFreeLen, positiveWitnesses)`.
    All positive witnesses added before stage `e` have length `< (stage e).1`. -/
def stage : Nat → Nat × List Word
  | 0 => (1, [])
  | e + 1 =>
    let prev := stage e
    let curLen := prev.1
    let pos := prev.2
    match decodeOProg e with
    | none => (curLen + 1, pos)
    | some p =>
      let L := curLen + queryBudget p + 1
      let x := List.replicate L false
      let O_e : Word → Bool := fun w => pos.contains w
      let r := evalWithLog O_e p x
      let nextLen := maxQueryLen L r.2.2 + 1
      if r.1 == [true] then
        (nextLen, pos)
      else
        match firstUnqueried L r.2.2 with
        | some y => (nextLen, y :: pos)
        | none => (nextLen, pos)

private theorem stage_succ (e : Nat) :
    stage (e + 1) =
      let prev := stage e
      let curLen := prev.1
      let pos := prev.2
      match decodeOProg e with
      | none => (curLen + 1, pos)
      | some p =>
        let L := curLen + queryBudget p + 1
        let x := List.replicate L false
        let O_e : Word → Bool := fun w => pos.contains w
        let r := evalWithLog O_e p x
        let nextLen := maxQueryLen L r.2.2 + 1
        if r.1 == [true] then
          (nextLen, pos)
        else
          match firstUnqueried L r.2.2 with
          | some y => (nextLen, y :: pos)
          | none => (nextLen, pos) := rfl

theorem stage_len_lt_succ (e : Nat) : (stage e).1 < (stage (e + 1)).1 := by
  rw [stage_succ]
  dsimp only
  cases decodeOProg e with
  | none => exact Nat.lt_succ_self _
  | some p =>
    dsimp only
    have hge := maxQueryLen_ge_base ((stage e).1 + queryBudget p + 1)
      (evalWithLog (fun w => (stage e).2.contains w) p (List.replicate ((stage e).1 + queryBudget p + 1) false)).2.2
    split
    · dsimp only; omega
    · cases firstUnqueried ((stage e).1 + queryBudget p + 1)
        (evalWithLog (fun w => (stage e).2.contains w) p
          (List.replicate ((stage e).1 + queryBudget p + 1) false)).2.2 <;> dsimp only <;> omega

theorem stage_len_mono {a b : Nat} (h : a ≤ b) : (stage a).1 ≤ (stage b).1 := by
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.mp h
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · have hle : a ≤ b := by omega
      exact Nat.le_trans (ih hle) (Nat.le_of_lt (stage_len_lt_succ b))

theorem stage_len_gt_index (e : Nat) : e < (stage e).1 := by
  induction e with
  | zero => exact Nat.zero_lt_one
  | succ e ih =>
    have hlt := stage_len_lt_succ e
    omega

theorem stage_pos_subset (e : Nat) : ∀ w ∈ (stage e).2, w ∈ (stage (e + 1)).2 := by
  intro w hw
  rw [stage_succ]
  dsimp only
  cases decodeOProg e with
  | none => exact hw
  | some p =>
    dsimp only
    split
    · exact hw
    · cases firstUnqueried ((stage e).1 + queryBudget p + 1)
        (evalWithLog (fun w => (stage e).2.contains w) p
          (List.replicate ((stage e).1 + queryBudget p + 1) false)).2.2 with
      | none => exact hw
      | some y => exact List.mem_cons_of_mem y hw

theorem stage_pos_mono {a b : Nat} (h : a ≤ b) : ∀ w ∈ (stage a).2, w ∈ (stage b).2 := by
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.mp h
    subst this; exact fun _ hw => hw
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact fun _ hw => hw
    · have hle : a ≤ b := by omega
      intro w hw
      exact stage_pos_subset b w (ih hle w hw)

theorem stage_new_ge (e : Nat) : ∀ w ∈ (stage (e + 1)).2, w ∈ (stage e).2 ∨ (stage e).1 ≤ w.length := by
  intro w hw
  rw [stage_succ] at hw
  dsimp only at hw
  cases hdec : decodeOProg e with
  | none =>
    rw [hdec] at hw
    exact Or.inl hw
  | some p =>
    rw [hdec] at hw
    dsimp only at hw
    split at hw
    · exact Or.inl hw
    · rename_i hne
      let L := (stage e).1 + queryBudget p + 1
      have hqb := queries_le_budget (fun u => (stage e).2.contains u) p (List.replicate L false)
      have hpow : queryBudget p < 2 ^ L := by
        have hs := self_lt_two_pow L
        omega
      have hlt : (evalWithLog (fun u => (stage e).2.contains u) p (List.replicate L false)).2.2.length < 2 ^ L :=
        Nat.lt_of_le_of_lt hqb hpow
      obtain ⟨y, hy_eq, hy_len, _⟩ := firstUnqueried_some hlt
      rw [hy_eq] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · right; omega
      · exact Or.inl hw'

theorem stage_pos_lt_bound (e : Nat) : ∀ w ∈ (stage e).2, w.length < (stage e).1 := by
  induction e with
  | zero => intro _ h; exact nomatch h
  | succ e ih =>
    intro w hw
    rw [stage_succ] at hw ⊢
    dsimp only at hw ⊢
    cases hdec : decodeOProg e with
    | none =>
      rw [hdec] at hw
      dsimp only at hw ⊢
      exact Nat.lt_succ_of_lt (ih w hw)
    | some p =>
      rw [hdec] at hw
      dsimp only at hw ⊢
      let L := (stage e).1 + queryBudget p + 1
      let r := evalWithLog (fun u => (stage e).2.contains u) p (List.replicate L false)
      have hLge : (stage e).1 < maxQueryLen L r.2.2 + 1 := by
        have := maxQueryLen_ge_base L r.2.2
        omega
      cases hcond : ((evalWithLog (fun u => (stage e).2.contains u) p
          (List.replicate ((stage e).1 + queryBudget p + 1) false)).1 == [true]) with
      | true =>
        simp only [hcond, if_true] at hw ⊢
        exact Nat.lt_trans (ih w hw) hLge
      | false =>
        simp only [hcond, Bool.false_eq_true, if_false] at hw ⊢
        have hqb := queries_le_budget (fun u => (stage e).2.contains u) p (List.replicate L false)
        have hpow : queryBudget p < 2 ^ L := by
          have hs := self_lt_two_pow L
          omega
        obtain ⟨y, hy_eq, hy_len, _⟩ := firstUnqueried_some (Nat.lt_of_le_of_lt hqb hpow)
        rw [hy_eq] at hw ⊢
        dsimp only at hw ⊢
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_succ_of_le (hy_len ▸ maxQueryLen_ge_base _ _)
        · exact Nat.lt_trans (ih w hw') hLge

theorem stage_stable_below {a b : Nat} (h : a ≤ b) {w : Word} (hw : w.length < (stage a).1) :
    (stage b).2.contains w = (stage a).2.contains w := by
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.mp h
    subst this; rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; rfl
    · have hle : a ≤ b := by omega
      have hwb : w.length < (stage b).1 := Nat.lt_of_lt_of_le hw (stage_len_mono hle)
      have hprev := ih hle
      rw [← hprev]
      cases hc : (stage b).2.contains w with
      | true =>
        have hm : w ∈ (stage b).2 := List.contains_iff_mem.mp hc
        exact List.contains_iff_mem.mpr (stage_pos_subset b w hm)
      | false =>
        cases hc' : (stage (b + 1)).2.contains w with
        | false => rfl
        | true =>
          exfalso
          have hm : w ∈ (stage (b + 1)).2 := List.contains_iff_mem.mp hc'
          rcases stage_new_ge b w hm with hold | hge
          · rw [List.contains_iff_mem.mpr hold] at hc
            exact Bool.noConfusion hc
          · omega

/-- The single computable diagonalizing oracle `diagOracle`: frozen on every word `w` by stage `w.length + 1`. -/
def diagOracle (w : Word) : Bool :=
  (stage (w.length + 1)).2.contains w

theorem diagOracle_eq_stage {e : Nat} {w : Word} (hw : w.length < (stage e).1) :
    diagOracle w = (stage e).2.contains w := by
  unfold diagOracle
  by_cases h : e ≤ w.length + 1
  · exact stage_stable_below h hw
  · have hle : w.length + 1 ≤ e := by omega
    have hw' : w.length < (stage (w.length + 1)).1 := stage_len_gt_index (w.length + 1) |> fun hlt => by omega
    exact (stage_stable_below hle hw').symm

/-- No `p : OProg` decides `searchLang diagOracle` (regardless of cost bound). -/
theorem no_oprog_decides_diag (p : OProg) :
    ¬ Decides (oModel diagOracle) p (searchLang diagOracle) := by
  intro hdec
  let e := encodeOProg p
  let curLen := (stage e).1
  let pos := (stage e).2
  let L := curLen + queryBudget p + 1
  let x := List.replicate L false
  let O_e : Word → Bool := fun w => pos.contains w
  let r := evalWithLog O_e p x
  have hdec_e : decodeOProg e = some p := decode_encodeOProg p
  have hqb := queries_le_budget O_e p x
  have hpow : queryBudget p < 2 ^ L := by
    have hs := self_lt_two_pow L
    omega
  have hlt_q : r.2.2.length < 2 ^ L := Nat.lt_of_le_of_lt hqb hpow
  -- Bound on `(stage (e + 1)).1`: strictly above `L` and every queried word's length.
  have hnext_gt_q : ∀ q ∈ r.2.2, q.length < (stage (e + 1)).1 := by
    intro q hq
    have hmq := maxQueryLen_ge_mem L r.2.2 q hq
    have hst : (stage (e + 1)).1 = maxQueryLen L r.2.2 + 1 := by
      rw [stage_succ]
      dsimp only
      rw [hdec_e]
      dsimp only
      split
      · rfl
      · cases firstUnqueried L r.2.2 <;> rfl
    rw [hst]; omega
  have hnext_gt_L : L < (stage (e + 1)).1 := by
    have hmq := maxQueryLen_ge_base L r.2.2
    have hst : (stage (e + 1)).1 = maxQueryLen L r.2.2 + 1 := by
      rw [stage_succ]
      dsimp only
      rw [hdec_e]
      dsimp only
      split
      · rfl
      · cases firstUnqueried L r.2.2 <;> rfl
    rw [hst]; omega
  cases hout : (r.1 == [true]) with
  | true =>
    have hr1 : r.1 = [true] := beq_iff_eq.mp hout
    have hpos_eq : (stage (e + 1)).2 = pos := by
      rw [stage_succ]; dsimp only; rw [hdec_e]; dsimp only; rw [if_pos hout]
    have hag : ∀ q ∈ r.2.2, O_e q = diagOracle q := by
      intro q hq
      rw [diagOracle_eq_stage (hnext_gt_q q hq), hpos_eq]
    have hrun : evalWithLog diagOracle p x = r := (evalWithLog_agree O_e diagOracle p x hag).symm
    have htrue : (oModel diagOracle).out p x = [true] := by
      show (evalWithLog diagOracle p x).1 = [true]
      rw [hrun, hr1]
    obtain ⟨y, hyl, hyO⟩ := (hdec x).mpr htrue
    have hyl' : y.length = L := by simpa [x] using hyl
    have hy_lt : y.length < (stage (e + 1)).1 := hyl' ▸ hnext_gt_L
    rw [diagOracle_eq_stage hy_lt, hpos_eq] at hyO
    have hymem : y ∈ pos := List.contains_iff_mem.mp hyO
    have hy_small : y.length < curLen := stage_pos_lt_bound e y hymem
    omega
  | false =>
    obtain ⟨y, hy_eq, hy_len, hy_notq⟩ := firstUnqueried_some hlt_q
    have hpos_eq : (stage (e + 1)).2 = y :: pos := by
      rw [stage_succ]; dsimp only; rw [hdec_e]; dsimp only
      have hcond : ¬ ((r.1 == [true]) = true) := by rw [hout]; exact Bool.noConfusion
      rw [if_neg hcond, hy_eq]
    have hag : ∀ q ∈ r.2.2, O_e q = diagOracle q := by
      intro q hq
      rw [diagOracle_eq_stage (hnext_gt_q q hq), hpos_eq]
      have hqy : q ≠ y := by
        intro heq; subst heq
        rw [List.contains_iff_mem.mpr hq] at hy_notq
        exact Bool.noConfusion hy_notq
      have hbf : (q == y) = false := beq_false_of_ne hqy
      dsimp only [O_e]
      rw [List.contains_cons, hbf, Bool.false_or]
    have hrun : evalWithLog diagOracle p x = r := (evalWithLog_agree O_e diagOracle p x hag).symm
    have hy_in_diag : diagOracle y = true := by
      rw [diagOracle_eq_stage (hy_len ▸ hnext_gt_L), hpos_eq]
      simp
    have hsearch : searchLang diagOracle x := ⟨y, by simpa [x] using hy_len, hy_in_diag⟩
    have htrue : (oModel diagOracle).out p x = [true] := (hdec x).mp hsearch
    have hr1 : r.1 = [true] := by
      have : (evalWithLog diagOracle p x).1 = [true] := htrue
      rw [hrun] at this; exact this
    rw [hr1] at hout
    exact Bool.noConfusion hout

theorem searchLang_not_in_P_diag : ¬ InP (oModel diagOracle) (searchLang diagOracle) := by
  rintro ⟨p, _, hdec⟩
  exact no_oprog_decides_diag p hdec

/-- Separating model: `oModel diagOracle` satisfies all four `PolyTimeClasses` laws yet
    `¬ PEqualsNP (oModel diagOracle) tpair`. -/
theorem diag_not_PEqualsNP : ¬ PEqualsNP (oModel diagOracle) tpair := by
  intro hpeq
  exact searchLang_not_in_P_diag (hpeq (searchLang diagOracle) (searchLang_in_NP diagOracle))

/-- **Cost-Model Independence Theorem:**
    `PEqualsNP M pair` is independent of the four declared structures `CostModel`, `PairLen`,
    `Projection`, and `PairTransport`: `fnModel` satisfies all four with `PEqualsNP`, while
    `oModel diagOracle` satisfies all four with `¬ PEqualsNP`. -/
theorem pequalsnp_independent_of_costmodel_laws :
    (∃ (M : CostModel) (pair : Word → Word → Word),
      Nonempty (PairLen pair) ∧ Nonempty (Projection M pair) ∧ Nonempty (PairTransport M pair) ∧
      PEqualsNP M pair) ∧
    (∃ (M : CostModel) (pair : Word → Word → Word),
      Nonempty (PairLen pair) ∧ Nonempty (Projection M pair) ∧ Nonempty (PairTransport M pair) ∧
      ¬ PEqualsNP M pair) :=
  ⟨⟨fnModel, tpair, ⟨fnPairLen⟩, ⟨fnProjection⟩, ⟨fnTransport⟩, fnModel_PEqualsNP⟩,
   ⟨oModel diagOracle, tpair, ⟨fnPairLen⟩, ⟨oProjection diagOracle⟩, ⟨oPairTransport diagOracle⟩,
    diag_not_PEqualsNP⟩⟩

end OmegaCodex.Computation.CostModelIndependence
