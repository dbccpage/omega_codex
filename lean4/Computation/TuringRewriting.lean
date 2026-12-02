import Computation.Rewriting

/-!
# Turing machines by word rewriting (TM0 simulation, halting as irreducible reach)

Source: TFQM clone at revision fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d, file
`lean4/GenesisCompTM.lean` (namespace `GenesisComputation.TMEncoding`: `Sym`, `cfgWord`, `Rep`,
`Rules`, `split_st`, `rep_exists`, `rep_unique`, `step_fwd`, `step_bwd`, `reaches_fwd`,
`reach_bwd`, `Halts`, `halts_iff`, `runner`, `runner_step`, `runner_unbounded`, `card_sym`,
`ruleList`, `mem_ruleList`, `reach_ruleList_iff`, `writeOne_halts`), and the atlas text
`atlas/090_computation_complexity_pvnp/computation_proofs.md` section 1.6 and the runner part of
section 1.5. Core-only restatement in Lean 4.33; the shared base `Computation.Rewriting`
supplies `Step`, `Reach`, `inRules`, `Irreducible`.

Layer: operational specification (a declared machine model and a declared word encoding; the
theorems state that the encoding is a step-for-step simulation). No physical reading.

## Model (own core TM0, replacing Mathlib's `Turing.TM0`)

* Tape alphabet `Γ` with the declared blank `default` (an `[Inhabited Γ]` instance); states `Λ`.
* `Machine Γ Λ := Λ → Γ → Option (Λ × Stmt Γ)`, `Stmt Γ = write b | moveLeft | moveRight`.
* A configuration `Cfg` is a state, a head symbol and two cell lists `left`, `right`, both
  listed nearest cell first. A step past the end of a list reads a blank (`headD default`).
* Blank convention (the choice this module makes): configurations are plain lists, and two
  configurations are identified up to trailing blanks by the relation `CfgEq` (same state, same
  head, `BlankEq` on each half, where `BlankEq l l'` means `l ++ bⁿ = l' ++ bᵐ` for some `n, m`).
  `BlankEq` is the least equivalence relation relating `l` and `l ++ bⁿ` (`blankEq_pad`,
  `blankEq_least`, `blankEq_equivalence`), the relation by which Mathlib's `ListBlank` is
  defined; no bridge theorem to Mathlib itself is stated. The machine step respects `CfgEq`
  (`step_congr`, `step_congr_none`), so halting is invariant under it (`halts_congr`).
* A word represents a configuration (`Rep c w`) when it is the configuration word of some
  configuration `CfgEq` to `c` (extra blanks at the far ends allowed, as in the legacy `Rep`).
  Then a word represents at most one configuration up to `CfgEq` (`rep_unique`), and exactly one
  list configuration with no padding (`cfgWord_injective`).

## Carried

1. Marks `Sym Γ Λ = lend | rend | st q | sym a`; configuration word
   `⊢ left^rev q a right ⊣` (`cfgWord`); `rep_exists`, `rep_unique`, `cfgWord_injective`,
   `rep_congr`.
2. Rules (`Rules`): write, move right with an inner cell and at the right end marker (inserting
   one blank), move left with an inner cell and at the left end marker (inserting one blank).
   Forward and backward single-step simulation, exact (`word_step_fwd`, `word_step_bwd`) and up
   to blanks (`step_fwd`, `step_bwd`); `word_step_deterministic`; `irreducible_iff_halted`.
3. Closures: `reaches_fwd`, `reach_bwd`; `halts_iff`: the machine halts from `c` iff some word
   reachable from a word representing `c` is irreducible.
4. For explicit lists `gs`, `qs` covering `Γ` and `Λ`: the finite rule list `ruleList` is
   equivalent to `Rules` (`mem_ruleList_sound`, `mem_ruleList_complete`, `inRules_ruleList_iff`,
   `reach_ruleList_iff`); the mark list `allMarks gs qs` has length `|gs| + |qs| + 2`, contains
   every mark, and has no duplicates when `gs`, `qs` have none (`allMarks_length`,
   `mem_allMarks`, `allMarks_nodup`).
5. The right-runner (`runner`, one state, always move right) reaches words of every length
   (`runner_unbounded`), so no length bound holds on its reach set (`runner_not_reachBounded`,
   also for the finite rule list); it never halts (`runner_never_halts`). Positive control:
   `writeOne` halts (`writeOne_halts`) and reaches an irreducible word (`writeOne_irreducible`).

Countermodels for dropped hypotheses: `halts_iff_needs_rep` (the empty word is irreducible for
the runner, which never halts), `step_bwd_needs_rep`, `ruleList_needs_cover`, `ruleList_needs_state_cover`,
`rep_unique_not_eq`.

## Admissions

`S0_lean_core_host`; the declared machine model above (own TM0 with list tapes and blank
`default`); the chosen blank convention `CfgEq`; the chosen word encoding with two end markers;
explicit enumerations `gs`, `qs` in place of `Fintype`. No minimum or lower bound is claimed
(the mark count is an exact count of the declared mark type, not a minimum over encodings).

## Differences from the legacy statement

* Mathlib's `Turing.TM0`, `Tape`, `ListBlank`, `Dir` are replaced by the own model above;
  `Tape.move` is restated as `headD default` / `tail` / `cons` on lists, and the quotient tape
  as the relation `CfgEq`. The legacy `rep_unique` concludes equality of Mathlib configurations;
  here it concludes `CfgEq`, which is that equality transported (plus `cfgWord_injective` for
  the unpadded words).
* `card_sym` (a `Fintype.card`) is restated as `allMarks_length` with `mem_allMarks` and
  `allMarks_nodup` for explicit lists; `ruleList` takes the explicit lists and its completeness
  carries the coverage hypotheses.
* The legacy `runner_not_closed` and `runner_unboundedSupply` refer to the bounded-search
  `Closed` and `UnboundedSupply` of `GenesisComputation`; here the statement is the local
  `ReachBounded` (every reachable word has length at most `L`), which every closed bounded reach
  set at bound `L` implies; the link to the bounded verdict belongs to the word-rewriting slice.
-/

namespace OmegaCodex.Computation.TuringRewriting

set_option linter.unusedSectionVars false

open OmegaCodex.Computation.Rewriting

universe u v

/-! ### The machine model -/

/-- A TM0 statement: write a symbol, or move the head. -/
inductive Stmt (Γ : Type u) where
  | write (b : Γ)
  | moveLeft
  | moveRight

/-- A TM0 machine: a partial transition function. `none` means halt. -/
def Machine (Γ : Type u) (Λ : Type v) : Type (max u v) := Λ → Γ → Option (Λ × Stmt Γ)

/-- A configuration: state, scanned symbol, left and right cells (nearest cell first). -/
structure Cfg (Γ : Type u) (Λ : Type v) where
  q : Λ
  head : Γ
  left : List Γ
  right : List Γ

variable {Γ : Type u} {Λ : Type v} [Inhabited Γ]

/-- One machine step; moving past the end of a list reads the blank `default`. -/
def step (M : Machine Γ Λ) (c : Cfg Γ Λ) : Option (Cfg Γ Λ) :=
  match M c.q c.head with
  | none => none
  | some (q', .write b) => some ⟨q', b, c.left, c.right⟩
  | some (q', .moveRight) => some ⟨q', c.right.headD default, c.head :: c.left, c.right.tail⟩
  | some (q', .moveLeft) => some ⟨q', c.left.headD default, c.left.tail, c.head :: c.right⟩

/-- Reachability of configurations, grown at the end. -/
inductive Reaches (M : Machine Γ Λ) : Cfg Γ Λ → Cfg Γ Λ → Prop where
  | refl (c : Cfg Γ Λ) : Reaches M c c
  | tail {a b c : Cfg Γ Λ} : Reaches M a b → step M b = some c → Reaches M a c

/-- The machine halts from `c`: some reachable configuration has no transition. -/
def Halts (M : Machine Γ Λ) (c : Cfg Γ Λ) : Prop :=
  ∃ c', Reaches M c c' ∧ step M c' = none

/-! ### The blank convention -/

/-- Two cell lists agree up to trailing blanks. -/
def BlankEq (l l' : List Γ) : Prop :=
  ∃ n m, l ++ List.replicate n default = l' ++ List.replicate m default

/-- Two configurations agree up to trailing blanks on both halves of the tape. -/
def CfgEq (c d : Cfg Γ Λ) : Prop :=
  c.q = d.q ∧ c.head = d.head ∧ BlankEq c.left d.left ∧ BlankEq c.right d.right

theorem BlankEq.rfl_of (l : List Γ) : BlankEq l l := ⟨0, 0, rfl⟩

theorem BlankEq.symm_of {l l' : List Γ} (h : BlankEq l l') : BlankEq l' l := by
  obtain ⟨n, m, h⟩ := h
  exact ⟨m, n, h.symm⟩

theorem BlankEq.trans_of {l1 l2 l3 : List Γ} (h1 : BlankEq l1 l2) (h2 : BlankEq l2 l3) :
    BlankEq l1 l3 := by
  obtain ⟨a, b, h1⟩ := h1
  obtain ⟨c, d, h2⟩ := h2
  refine ⟨a + c, d + b, ?_⟩
  rw [← List.replicate_append_replicate, ← List.replicate_append_replicate,
    ← List.append_assoc, h1, List.append_assoc, List.replicate_append_replicate,
    Nat.add_comm b c, ← List.replicate_append_replicate, ← List.append_assoc, h2,
    List.append_assoc, List.replicate_append_replicate]

theorem BlankEq.cons {l l' : List Γ} (x : Γ) (h : BlankEq l l') : BlankEq (x :: l) (x :: l') := by
  obtain ⟨n, m, h⟩ := h
  exact ⟨n, m, by simp [h]⟩

/-- Reading the nearest cell and dropping it both respect trailing blanks. -/
theorem BlankEq.headD_tail {l l' : List Γ} (h : BlankEq l l') :
    l.headD default = l'.headD default ∧ BlankEq l.tail l'.tail := by
  obtain ⟨n, m, h⟩ := h
  cases l with
  | nil =>
      cases l' with
      | nil => exact ⟨rfl, BlankEq.rfl_of _⟩
      | cons y l' =>
          cases n with
          | zero => simp at h
          | succ n =>
              simp only [List.nil_append, List.replicate_succ, List.cons_append,
                List.cons.injEq] at h
              exact ⟨h.1, n, m, by simpa using h.2⟩
  | cons x l =>
      cases l' with
      | nil =>
          cases m with
          | zero => simp at h
          | succ m =>
              simp only [List.nil_append, List.replicate_succ, List.cons_append,
                List.cons.injEq] at h
              exact ⟨h.1, n, m, by simpa using h.2⟩
      | cons y l' =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ⟨h.1, n, m, h.2⟩

theorem CfgEq.rfl_of (c : Cfg Γ Λ) : CfgEq c c :=
  ⟨rfl, rfl, BlankEq.rfl_of _, BlankEq.rfl_of _⟩

theorem CfgEq.symm_of {c d : Cfg Γ Λ} (h : CfgEq c d) : CfgEq d c :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm_of, h.2.2.2.symm_of⟩

theorem CfgEq.trans_of {c d e : Cfg Γ Λ} (h1 : CfgEq c d) (h2 : CfgEq d e) : CfgEq c e :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans_of h2.2.2.1, h1.2.2.2.trans_of h2.2.2.2⟩

theorem blankEq_equivalence : Equivalence (BlankEq : List Γ → List Γ → Prop) :=
  ⟨BlankEq.rfl_of, BlankEq.symm_of, BlankEq.trans_of⟩

theorem cfgEq_equivalence : Equivalence (CfgEq : Cfg Γ Λ → Cfg Γ Λ → Prop) :=
  ⟨CfgEq.rfl_of, CfgEq.symm_of, CfgEq.trans_of⟩

/-- Generator: padding with blanks. -/
theorem blankEq_pad (l : List Γ) (n : Nat) : BlankEq l (l ++ List.replicate n default) :=
  ⟨n, 0, by simp⟩

/-- Minimality: every equivalence relation containing the padding pairs contains `BlankEq`. -/
theorem blankEq_least {E : List Γ → List Γ → Prop} (hE : Equivalence E)
    (hpad : ∀ l n, E l (l ++ List.replicate n default)) {l l' : List Γ} (h : BlankEq l l') :
    E l l' := by
  obtain ⟨n, m, h⟩ := h
  exact hE.trans (hpad l n) (h ▸ hE.symm (hpad l' m))

/-- The machine step respects the blank convention. -/
theorem step_congr {M : Machine Γ Λ} {c d c' : Cfg Γ Λ} (h : CfgEq c d)
    (hs : step M c = some c') : ∃ d', step M d = some d' ∧ CfgEq c' d' := by
  obtain ⟨q, a, L, R⟩ := c
  obtain ⟨q2, a2, L2, R2⟩ := d
  obtain ⟨hq, ha, hL, hR⟩ := h
  dsimp only at hq ha hL hR
  subst hq ha
  unfold step at hs ⊢
  dsimp only at hs ⊢
  cases hM : M q a with
  | none => rw [hM] at hs; cases hs
  | some p =>
      obtain ⟨q', s⟩ := p
      rw [hM] at hs
      cases s with
      | write b =>
          cases hs
          exact ⟨_, rfl, rfl, rfl, hL, hR⟩
      | moveRight =>
          cases hs
          obtain ⟨h1, h2⟩ := hR.headD_tail
          exact ⟨_, rfl, rfl, h1, hL.cons a, h2⟩
      | moveLeft =>
          cases hs
          obtain ⟨h1, h2⟩ := hL.headD_tail
          exact ⟨_, rfl, rfl, h1, h2, hR.cons a⟩

theorem step_congr_none {M : Machine Γ Λ} {c d : Cfg Γ Λ} (h : CfgEq c d)
    (hs : step M c = none) : step M d = none := by
  obtain ⟨q, a, L, R⟩ := c
  obtain ⟨q2, a2, L2, R2⟩ := d
  obtain ⟨hq, ha, -, -⟩ := h
  dsimp only at hq ha
  subst hq ha
  unfold step at hs ⊢
  dsimp only at hs ⊢
  cases hM : M q a with
  | none => rfl
  | some p =>
      obtain ⟨q', s⟩ := p
      rw [hM] at hs
      cases s <;> cases hs

theorem reaches_congr {M : Machine Γ Λ} {c d c' : Cfg Γ Λ} (hr : Reaches M c c')
    (h : CfgEq c d) : ∃ d', Reaches M d d' ∧ CfgEq c' d' := by
  induction hr with
  | refl => exact ⟨d, Reaches.refl d, h⟩
  | tail _ hs ih =>
      obtain ⟨d1, hd1, he1⟩ := ih
      obtain ⟨d2, hd2, he2⟩ := step_congr he1 hs
      exact ⟨d2, Reaches.tail hd1 hd2, he2⟩

/-- Halting is invariant under the blank convention. -/
theorem halts_congr {M : Machine Γ Λ} {c d : Cfg Γ Λ} (h : CfgEq c d) (hc : Halts M c) :
    Halts M d := by
  obtain ⟨c', hr, hn⟩ := hc
  obtain ⟨d', hd, he⟩ := reaches_congr hr h
  exact ⟨d', hd, step_congr_none he hn⟩

/-! ### Marks and configuration words -/

/-- Marks: left end marker, right end marker, state marks, tape-symbol marks. -/
inductive Sym (Γ : Type u) (Λ : Type v) where
  | lend
  | rend
  | st (q : Λ)
  | sym (a : Γ)

/-- The configuration word `⊢ left^rev q a right ⊣`. -/
def cfgWord (c : Cfg Γ Λ) : List (Sym Γ Λ) :=
  Sym.lend :: (c.left.reverse.map Sym.sym ++
    (Sym.st c.q :: Sym.sym c.head :: (c.right.map Sym.sym ++ [Sym.rend])))

/-- `w` represents `c`: it is the word of a configuration equal to `c` up to trailing blanks. -/
def Rep (c : Cfg Γ Λ) (w : List (Sym Γ Λ)) : Prop :=
  ∃ d, CfgEq c d ∧ w = cfgWord d

/-- A list with no state mark. -/
def NoSt (l : List (Sym Γ Λ)) : Prop := ∀ x, x ∈ l → ∀ q, x ≠ Sym.st q

theorem noSt_map_sym (l : List Γ) : NoSt (l.map (Sym.sym : Γ → Sym Γ Λ)) := by
  intro x hx q hxq
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  cases hxq

theorem noSt_prefix (L : List Γ) :
    NoSt (Sym.lend :: L.reverse.map (Sym.sym : Γ → Sym Γ Λ)) := by
  intro x hx q hxq
  rcases List.mem_cons.1 hx with rfl | hx
  · cases hxq
  · exact noSt_map_sym _ x hx q hxq

theorem noSt_suffix (a : Γ) (R : List Γ) :
    NoSt (Sym.sym a :: (R.map (Sym.sym : Γ → Sym Γ Λ) ++ [Sym.rend])) := by
  intro x hx q hxq
  rcases List.mem_cons.1 hx with rfl | hx
  · cases hxq
  · rcases List.mem_append.1 hx with hx | hx
    · exact noSt_map_sym _ x hx q hxq
    · rcases List.mem_singleton.1 hx with rfl
      cases hxq

/-- The state mark is located uniquely against a split with exactly one state mark. -/
theorem split_st {A B P S : List (Sym Γ Λ)} {q0 q : Λ} (hP : NoSt P) (hS : NoSt S)
    (h : A ++ Sym.st q0 :: B = P ++ Sym.st q :: S) : A = P ∧ q0 = q ∧ B = S := by
  induction A generalizing P with
  | nil =>
      cases P with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, Sym.st.injEq] at h
          exact ⟨rfl, h.1, h.2⟩
      | cons x P' =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact absurd h.1.symm (hP x (List.mem_cons_self) q0)
  | cons y A ih =>
      cases P with
      | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          obtain ⟨-, h2⟩ := h
          exact absurd rfl (hS (Sym.st q0) (by rw [← h2]; simp) q0)
      | cons x P' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          obtain ⟨h3, h4, h5⟩ := ih (fun z hz => hP z (List.mem_cons_of_mem _ hz)) h2
          exact ⟨by rw [h3], h4, h5⟩

theorem cfgWord_eq (c : Cfg Γ Λ) :
    cfgWord c = (Sym.lend :: c.left.reverse.map Sym.sym) ++
      Sym.st c.q :: (Sym.sym c.head :: (c.right.map Sym.sym ++ [Sym.rend])) := by
  simp [cfgWord]

theorem map_sym_inj {l l' : List Γ}
    (h : l.map (Sym.sym : Γ → Sym Γ Λ) = l'.map Sym.sym) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => cases h
  | cons x l ih => cases l' with
    | nil => cases h
    | cons y l' =>
        simp only [List.map_cons, List.cons.injEq, Sym.sym.injEq] at h
        rw [h.1, ih h.2]

/-- Unpadded words: the configuration word determines the list configuration. -/
theorem cfgWord_injective {c d : Cfg Γ Λ} (h : cfgWord c = cfgWord d) : c = d := by
  obtain ⟨q, a, L, R⟩ := c
  obtain ⟨q', a', L', R'⟩ := d
  rw [cfgWord_eq, cfgWord_eq] at h
  obtain ⟨h1, h2, h3⟩ := split_st (noSt_prefix L') (noSt_suffix a' R') h
  simp only [List.cons.injEq, Sym.sym.injEq, true_and] at h1 h3
  obtain ⟨h4, h5⟩ := h3
  have hL : L = L' := by
    have := map_sym_inj h1
    rw [← List.reverse_reverse L, this, List.reverse_reverse]
  have hR : R = R' := map_sym_inj (List.append_cancel_right h5)
  dsimp only at h2
  subst h2 h4 hL hR
  rfl

/-- Every configuration has a word. -/
theorem rep_exists (c : Cfg Γ Λ) : Rep c (cfgWord c) := ⟨c, CfgEq.rfl_of c, rfl⟩

/-- A word represents at most one configuration, up to trailing blanks. -/
theorem rep_unique {c c' : Cfg Γ Λ} {w : List (Sym Γ Λ)} (h : Rep c w) (h' : Rep c' w) :
    CfgEq c c' := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨d', hd', hw⟩ := h'
  rw [cfgWord_injective hw] at hd
  exact hd.trans_of hd'.symm_of

/-- The set of configurations a word represents is exactly a `CfgEq` class. -/
theorem rep_congr {c c' : Cfg Γ Λ} {w : List (Sym Γ Λ)} (h : Rep c w) (he : CfgEq c c') :
    Rep c' w := by
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨d, he.symm_of.trans_of hd, rfl⟩

/-! ### The rules -/

/-- The rewriting rules of a machine; the end rules insert one blank. -/
inductive Rules (M : Machine Γ Λ) : List (Sym Γ Λ) → List (Sym Γ Λ) → Prop where
  | write {q a q' b} (h : M q a = some (q', .write b)) :
      Rules M [.st q, .sym a] [.st q', .sym b]
  | right {q a q' c} (h : M q a = some (q', .moveRight)) :
      Rules M [.st q, .sym a, .sym c] [.sym a, .st q', .sym c]
  | rightEnd {q a q'} (h : M q a = some (q', .moveRight)) :
      Rules M [.st q, .sym a, .rend] [.sym a, .st q', .sym default, .rend]
  | left {q a q' c} (h : M q a = some (q', .moveLeft)) :
      Rules M [.sym c, .st q, .sym a] [.st q', .sym c, .sym a]
  | leftEnd {q a q'} (h : M q a = some (q', .moveLeft)) :
      Rules M [.lend, .st q, .sym a] [.lend, .st q', .sym default, .sym a]

/-! ### One step, exact words -/

/-- Forward simulation on unpadded words: a machine step is one rewrite step. -/
theorem word_step_fwd {M : Machine Γ Λ} {c c' : Cfg Γ Λ} (hs : step M c = some c') :
    Step (Rules M) (cfgWord c) (cfgWord c') := by
  obtain ⟨q, a, L, R⟩ := c
  unfold step at hs
  dsimp only at hs
  cases hM : M q a with
  | none => rw [hM] at hs; cases hs
  | some p =>
      obtain ⟨q', s⟩ := p
      rw [hM] at hs
      cases s with
      | write b =>
          cases hs
          exact ⟨Sym.lend :: L.reverse.map Sym.sym, R.map Sym.sym ++ [Sym.rend], _, _,
            Rules.write hM, by simp [cfgWord], by simp [cfgWord]⟩
      | moveRight =>
          cases hs
          cases R with
          | nil =>
              exact ⟨Sym.lend :: L.reverse.map Sym.sym, [], _, _,
                Rules.rightEnd hM, by simp [cfgWord], by simp [cfgWord]⟩
          | cons x R' =>
              exact ⟨Sym.lend :: L.reverse.map Sym.sym, R'.map Sym.sym ++ [Sym.rend], _, _,
                Rules.right (c := x) hM, by simp [cfgWord], by simp [cfgWord]⟩
      | moveLeft =>
          cases hs
          cases L with
          | nil =>
              exact ⟨[], R.map Sym.sym ++ [Sym.rend], _, _,
                Rules.leftEnd hM, by simp [cfgWord], by simp [cfgWord]⟩
          | cons x L' =>
              exact ⟨Sym.lend :: L'.reverse.map Sym.sym, R.map Sym.sym ++ [Sym.rend], _, _,
                Rules.left (c := x) hM, by simp [cfgWord], by simp [cfgWord]⟩

theorem snoc_inj {α : Type u} {a b : List α} {x y : α} (h : a ++ [x] = b ++ [y]) :
    a = b ∧ x = y := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  exact ⟨h1, by simpa using h2⟩

theorem prefix_snoc (x : Γ) (L : List Γ) :
    (Sym.lend :: (x :: L).reverse.map (Sym.sym : Γ → Sym Γ Λ)) =
      (Sym.lend :: L.reverse.map Sym.sym) ++ [Sym.sym x] := by
  simp

/-- Backward simulation on unpadded words: every rewrite step of a configuration word is the
machine step. -/
theorem word_step_bwd {M : Machine Γ Λ} {c : Cfg Γ Λ} {w' : List (Sym Γ Λ)}
    (hs : Step (Rules M) (cfgWord c) w') : ∃ c', step M c = some c' ∧ w' = cfgWord c' := by
  obtain ⟨q, a, L, R⟩ := c
  obtain ⟨u, v, l, r, hrule, hw, rfl⟩ := hs
  rw [cfgWord_eq] at hw
  dsimp only at hw
  cases hrule with
  | write hM =>
      rename_i q0 a0 q' b
      obtain ⟨h1, rfl, h3⟩ := split_st (A := u) (B := Sym.sym a0 :: v) (q0 := q0)
        (noSt_prefix L) (noSt_suffix a R) (by rw [hw]; simp)
      simp only [List.cons.injEq, Sym.sym.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      subst h1
      exact ⟨⟨q', b, L, R⟩, by simp [step, hM], by simp [cfgWord]⟩
  | right hM =>
      rename_i q0 a0 q' c0
      obtain ⟨h1, rfl, h3⟩ := split_st (A := u) (B := Sym.sym a0 :: Sym.sym c0 :: v) (q0 := q0)
        (noSt_prefix L) (noSt_suffix a R) (by rw [hw]; simp)
      simp only [List.cons.injEq, Sym.sym.injEq] at h3
      obtain ⟨rfl, h3⟩ := h3
      subst h1
      cases R with
      | nil => simp at h3
      | cons x R' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq, Sym.sym.injEq] at h3
          obtain ⟨rfl, rfl⟩ := h3
          exact ⟨⟨q', c0, a0 :: L, R'⟩, by simp [step, hM], by simp [cfgWord]⟩
  | rightEnd hM =>
      rename_i q0 a0 q'
      obtain ⟨h1, rfl, h3⟩ := split_st (A := u) (B := Sym.sym a0 :: Sym.rend :: v) (q0 := q0)
        (noSt_prefix L) (noSt_suffix a R) (by rw [hw]; simp)
      simp only [List.cons.injEq, Sym.sym.injEq] at h3
      obtain ⟨rfl, h3⟩ := h3
      subst h1
      cases R with
      | nil =>
          simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at h3
          subst h3
          exact ⟨⟨q', default, a0 :: L, []⟩, by simp [step, hM], by simp [cfgWord]⟩
      | cons x R' => simp at h3
  | left hM =>
      rename_i q0 a0 q' c0
      obtain ⟨h1, rfl, h3⟩ := split_st (A := u ++ [Sym.sym c0]) (B := Sym.sym a0 :: v) (q0 := q0)
        (noSt_prefix L) (noSt_suffix a R) (by rw [hw]; simp)
      simp only [List.cons.injEq, Sym.sym.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      cases L with
      | nil =>
          have := (snoc_inj (b := []) (by simpa using h1)).2
          cases this
      | cons x L' =>
          rw [prefix_snoc] at h1
          obtain ⟨rfl, h2⟩ := snoc_inj h1
          simp only [Sym.sym.injEq] at h2
          subst h2
          exact ⟨⟨q', c0, L', a0 :: R⟩, by simp [step, hM], by simp [cfgWord]⟩
  | leftEnd hM =>
      rename_i q0 a0 q'
      obtain ⟨h1, rfl, h3⟩ := split_st (A := u ++ [Sym.lend]) (B := Sym.sym a0 :: v) (q0 := q0)
        (noSt_prefix L) (noSt_suffix a R) (by rw [hw]; simp)
      simp only [List.cons.injEq, Sym.sym.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      cases L with
      | nil =>
          have hu : u = [] := by simpa using h1
          subst hu
          exact ⟨⟨q', default, [], a0 :: R⟩, by simp [step, hM], by simp [cfgWord]⟩
      | cons x L' =>
          rw [prefix_snoc] at h1
          have := (snoc_inj h1).2
          cases this

/-- The rewriting is deterministic on configuration words: two steps from the word of `c`
land on the same word. -/
theorem word_step_deterministic {M : Machine Γ Λ} {c : Cfg Γ Λ} {w1 w2 : List (Sym Γ Λ)}
    (h1 : Step (Rules M) (cfgWord c) w1) (h2 : Step (Rules M) (cfgWord c) w2) : w1 = w2 := by
  obtain ⟨c1, hc1, rfl⟩ := word_step_bwd h1
  obtain ⟨c2, hc2, rfl⟩ := word_step_bwd h2
  rw [hc1] at hc2
  cases hc2
  rfl

/-! ### One step, words up to blanks -/

/-- Forward simulation: a machine step is matched by a rewrite step from every word that
represents the configuration, landing on a word that represents the next configuration. -/
theorem step_fwd {M : Machine Γ Λ} {c c' : Cfg Γ Λ} {w : List (Sym Γ Λ)}
    (hs : step M c = some c') (hr : Rep c w) :
    ∃ w', Rep c' w' ∧ Step (Rules M) w w' := by
  obtain ⟨d, hd, rfl⟩ := hr
  obtain ⟨d', hs', he⟩ := step_congr hd hs
  exact ⟨cfgWord d', ⟨d', he, rfl⟩, word_step_fwd hs'⟩

/-- Backward simulation: every rewrite step from a represented word comes from the machine
step, and lands on a word representing the next configuration. -/
theorem step_bwd {M : Machine Γ Λ} {c : Cfg Γ Λ} {w w' : List (Sym Γ Λ)}
    (hr : Rep c w) (hs : Step (Rules M) w w') :
    ∃ c', step M c = some c' ∧ Rep c' w' := by
  obtain ⟨d, hd, rfl⟩ := hr
  obtain ⟨d', hs', rfl⟩ := word_step_bwd hs
  obtain ⟨c', hc', he⟩ := step_congr hd.symm_of hs'
  exact ⟨c', hc', ⟨d', he.symm_of, rfl⟩⟩

/-- A represented word is irreducible exactly when the machine has no transition. -/
theorem irreducible_iff_halted {M : Machine Γ Λ} {c : Cfg Γ Λ} {w : List (Sym Γ Λ)}
    (hr : Rep c w) : Irreducible (Rules M) w ↔ step M c = none := by
  constructor
  · intro hirr
    cases hs : step M c with
    | none => rfl
    | some c' =>
        obtain ⟨w', _, hst⟩ := step_fwd hs hr
        exact absurd hst (hirr w')
  · intro hn w' hst
    obtain ⟨c', hc', _⟩ := step_bwd hr hst
    rw [hn] at hc'
    cases hc'

/-! ### Closures and halting -/

theorem reaches_fwd {M : Machine Γ Λ} {c c' : Cfg Γ Λ} (h : Reaches M c c')
    {w : List (Sym Γ Λ)} (hr : Rep c w) : ∃ w', Rep c' w' ∧ Reach (Rules M) w w' := by
  induction h with
  | refl => exact ⟨w, hr, Reach.refl w⟩
  | tail _ hs ih =>
      obtain ⟨w1, hr1, hR1⟩ := ih
      obtain ⟨w2, hr2, hs2⟩ := step_fwd hs hr1
      exact ⟨w2, hr2, Reach.tail hR1 hs2⟩

theorem reach_bwd {M : Machine Γ Λ} {c : Cfg Γ Λ} {w w' : List (Sym Γ Λ)}
    (hr : Rep c w) (h : Reach (Rules M) w w') : ∃ c', Rep c' w' ∧ Reaches M c c' := by
  induction h with
  | refl => exact ⟨c, hr, Reaches.refl c⟩
  | tail _ hs ih =>
      obtain ⟨c1, hr1, hR1⟩ := ih
      obtain ⟨c2, hstep, hr2⟩ := step_bwd hr1 hs
      exact ⟨c2, hr2, Reaches.tail hR1 hstep⟩

/-- The machine halts from `c` iff some word reachable from a word representing `c` is
irreducible. -/
theorem halts_iff {M : Machine Γ Λ} {c : Cfg Γ Λ} {w : List (Sym Γ Λ)} (hr : Rep c w) :
    Halts M c ↔ ∃ w', Reach (Rules M) w w' ∧ Irreducible (Rules M) w' := by
  constructor
  · rintro ⟨c', hc, hn⟩
    obtain ⟨w', hr', hR⟩ := reaches_fwd hc hr
    exact ⟨w', hR, (irreducible_iff_halted hr').2 hn⟩
  · rintro ⟨w', hR, hirr⟩
    obtain ⟨c', hr', hc⟩ := reach_bwd hr hR
    exact ⟨c', hc, (irreducible_iff_halted hr').1 hirr⟩

/-! ### A finite rule list and the mark count, for explicit enumerations -/

/-- All marks for enumerations `gs` of `Γ` and `qs` of `Λ`. -/
def allMarks (gs : List Γ) (qs : List Λ) : List (Sym Γ Λ) :=
  Sym.lend :: Sym.rend :: (qs.map Sym.st ++ gs.map Sym.sym)

/-- The mark count `|Γ| + |Λ| + 2`. -/
theorem allMarks_length (gs : List Γ) (qs : List Λ) :
    (allMarks gs qs).length = gs.length + qs.length + 2 := by
  simp only [allMarks, List.length_cons, List.length_append, List.length_map]
  omega

theorem mem_allMarks {gs : List Γ} {qs : List Λ} (hg : ∀ a, a ∈ gs) (hq : ∀ q, q ∈ qs)
    (x : Sym Γ Λ) : x ∈ allMarks gs qs := by
  cases x with
  | lend => simp [allMarks]
  | rend => simp [allMarks]
  | st q => simp only [allMarks, List.mem_cons, List.mem_append, List.mem_map]
            exact Or.inr (Or.inr (Or.inl ⟨q, hq q, rfl⟩))
  | sym a => simp only [allMarks, List.mem_cons, List.mem_append, List.mem_map]
             exact Or.inr (Or.inr (Or.inr ⟨a, hg a, rfl⟩))

theorem nodup_map_of_inj {α : Type u} {β : Type v} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih h.2⟩
      obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hm
      exact h.1 (hf _ _ hxy ▸ hy)

/-- With duplicate-free enumerations the mark list has no duplicates, so the count is exact. -/
theorem allMarks_nodup {gs : List Γ} {qs : List Λ} (hg : gs.Nodup) (hq : qs.Nodup) :
    (allMarks gs qs).Nodup := by
  have hst : (qs.map (Sym.st : Λ → Sym Γ Λ)).Nodup :=
    nodup_map_of_inj (fun x y h => by cases h; rfl) hq
  have hsy : (gs.map (Sym.sym : Γ → Sym Γ Λ)).Nodup :=
    nodup_map_of_inj (fun x y h => by cases h; rfl) hg
  have happ : (qs.map (Sym.st : Λ → Sym Γ Λ) ++ gs.map Sym.sym).Nodup := by
    rw [List.nodup_append]
    refine ⟨hst, hsy, fun x hx y hy hxy => ?_⟩
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy
    cases hxy
  rw [allMarks, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, happ⟩
  · intro hm
    rcases List.mem_cons.1 hm with h | hm
    · cases h
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨_, _, h⟩ := List.mem_map.1 hm; cases h
      · obtain ⟨_, _, h⟩ := List.mem_map.1 hm; cases h
  · intro hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨_, _, h⟩ := List.mem_map.1 hm; cases h
    · obtain ⟨_, _, h⟩ := List.mem_map.1 hm; cases h

/-- The rules for the transition at `(q, a)`. -/
def rulesAt (M : Machine Γ Λ) (gs : List Γ) (q : Λ) (a : Γ) :
    List (List (Sym Γ Λ) × List (Sym Γ Λ)) :=
  match M q a with
  | none => []
  | some (q', .write b) => [([.st q, .sym a], [.st q', .sym b])]
  | some (q', .moveRight) =>
      ([.st q, .sym a, .rend], [.sym a, .st q', .sym default, .rend]) ::
        gs.map fun c => ([.st q, .sym a, .sym c], [.sym a, .st q', .sym c])
  | some (q', .moveLeft) =>
      ([.lend, .st q, .sym a], [.lend, .st q', .sym default, .sym a]) ::
        gs.map fun c => ([.sym c, .st q, .sym a], [.st q', .sym c, .sym a])

/-- The finite rule list of a machine over explicit enumerations. -/
def ruleList (M : Machine Γ Λ) (gs : List Γ) (qs : List Λ) :
    List (List (Sym Γ Λ) × List (Sym Γ Λ)) :=
  qs.flatMap fun q => gs.flatMap fun a => rulesAt M gs q a

theorem mem_ruleList_sound {M : Machine Γ Λ} {gs : List Γ} {qs : List Λ}
    {l r : List (Sym Γ Λ)} (h : (l, r) ∈ ruleList M gs qs) : Rules M l r := by
  simp only [ruleList, List.mem_flatMap] at h
  obtain ⟨q, _, a, _, h⟩ := h
  unfold rulesAt at h
  cases hM : M q a with
  | none => rw [hM] at h; cases h
  | some p =>
      obtain ⟨q', s⟩ := p
      rw [hM] at h
      cases s with
      | write b =>
          rcases List.mem_singleton.1 h with h
          cases h
          exact Rules.write hM
      | moveRight =>
          rcases List.mem_cons.1 h with h | h
          · cases h; exact Rules.rightEnd hM
          · obtain ⟨c, _, h⟩ := List.mem_map.1 h
            cases h; exact Rules.right hM
      | moveLeft =>
          rcases List.mem_cons.1 h with h | h
          · cases h; exact Rules.leftEnd hM
          · obtain ⟨c, _, h⟩ := List.mem_map.1 h
            cases h; exact Rules.left hM

theorem mem_ruleList_complete {M : Machine Γ Λ} {gs : List Γ} {qs : List Λ}
    (hg : ∀ a, a ∈ gs) (hq : ∀ q, q ∈ qs) {l r : List (Sym Γ Λ)} (h : Rules M l r) :
    (l, r) ∈ ruleList M gs qs := by
  simp only [ruleList, List.mem_flatMap]
  cases h with
  | write hM =>
      rename_i q a _ _
      exact ⟨q, hq q, a, hg a, by unfold rulesAt; rw [hM]; simp⟩
  | right hM =>
      rename_i q a _ c
      exact ⟨q, hq q, a, hg a, by
        unfold rulesAt; rw [hM]
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, hg c, rfl⟩)⟩
  | rightEnd hM =>
      rename_i q a _
      exact ⟨q, hq q, a, hg a, by unfold rulesAt; rw [hM]; simp⟩
  | left hM =>
      rename_i q a _ c
      exact ⟨q, hq q, a, hg a, by
        unfold rulesAt; rw [hM]
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, hg c, rfl⟩)⟩
  | leftEnd hM =>
      rename_i q a _
      exact ⟨q, hq q, a, hg a, by unfold rulesAt; rw [hM]; simp⟩

theorem inRules_ruleList_iff {M : Machine Γ Λ} {gs : List Γ} {qs : List Λ}
    (hg : ∀ a, a ∈ gs) (hq : ∀ q, q ∈ qs) (l r : List (Sym Γ Λ)) :
    inRules (ruleList M gs qs) l r ↔ Rules M l r :=
  ⟨mem_ruleList_sound, mem_ruleList_complete hg hq⟩

theorem step_mono {α : Type u} {R R' : List α → List α → Prop} (hR : ∀ l r, R l r → R' l r)
    {w w' : List α} (h : Step R w w') : Step R' w w' := by
  obtain ⟨u, v, l, r, h, h1, h2⟩ := h
  exact ⟨u, v, l, r, hR l r h, h1, h2⟩

theorem reach_mono {α : Type u} {R R' : List α → List α → Prop} (hR : ∀ l r, R l r → R' l r)
    {w w' : List α} (h : Reach R w w') : Reach R' w w' := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact Reach.tail ih (step_mono hR hs)

theorem reach_ruleList_iff {M : Machine Γ Λ} {gs : List Γ} {qs : List Λ}
    (hg : ∀ a, a ∈ gs) (hq : ∀ q, q ∈ qs) (w w' : List (Sym Γ Λ)) :
    Reach (inRules (ruleList M gs qs)) w w' ↔ Reach (Rules M) w w' :=
  ⟨reach_mono (fun _ _ h => mem_ruleList_sound h),
   reach_mono (fun _ _ h => mem_ruleList_complete hg hq h)⟩

/-! ### The right-runner and a halting control -/

/-- One state, tape alphabet `Bool` (blank `false`), always move right. -/
def runner : Machine Bool Unit := fun _ _ => some ((), .moveRight)

/-- The runner after `n` steps from the blank tape. -/
def runnerCfg (n : Nat) : Cfg Bool Unit := ⟨(), false, List.replicate n false, []⟩

theorem runnerWord_length (n : Nat) : (cfgWord (runnerCfg n)).length = n + 4 := by
  simp only [cfgWord, runnerCfg, List.length_cons, List.length_append, List.length_map,
    List.length_reverse, List.length_replicate, List.map_nil, List.nil_append,
    List.length_nil]

theorem runner_cfg_step (n : Nat) : step runner (runnerCfg n) = some (runnerCfg (n + 1)) := by
  simp [step, runner, runnerCfg, List.replicate_succ]

theorem runner_step (n : Nat) :
    Step (Rules runner) (cfgWord (runnerCfg n)) (cfgWord (runnerCfg (n + 1))) :=
  word_step_fwd (runner_cfg_step n)

theorem runner_reach (n : Nat) :
    Reach (Rules runner) (cfgWord (runnerCfg 0)) (cfgWord (runnerCfg n)) := by
  induction n with
  | zero => exact Reach.refl _
  | succ n ih => exact Reach.tail ih (runner_step n)

/-- The runner reaches words of every length. -/
theorem runner_unbounded (L : Nat) :
    ∃ w, Reach (Rules runner) (cfgWord (runnerCfg 0)) w ∧ L < w.length :=
  ⟨cfgWord (runnerCfg L), runner_reach L, by rw [runnerWord_length]; omega⟩

/-- Every word reachable from `a` has length at most `L`. A closed bounded reach set at
bound `L` implies this. -/
def ReachBounded {α : Type u} (R : List α → List α → Prop) (a : List α) (L : Nat) : Prop :=
  ∀ w, Reach R a w → w.length ≤ L

/-- No length bound holds on the runner's reach set: it needs unboundedly many fresh blanks. -/
theorem runner_not_reachBounded (L : Nat) :
    ¬ ReachBounded (Rules runner) (cfgWord (runnerCfg 0)) L := by
  intro h
  obtain ⟨w, hw, hl⟩ := runner_unbounded L
  have := h w hw
  omega

/-- The same for the runner's finite rule list. -/
theorem runner_ruleList_not_reachBounded (L : Nat) :
    ¬ ReachBounded (inRules (ruleList runner [false, true] [()])) (cfgWord (runnerCfg 0)) L := by
  intro h
  apply runner_not_reachBounded L
  intro w hw
  refine h w ((reach_ruleList_iff ?_ ?_ _ _).2 hw)
  · intro a; cases a <;> simp
  · intro q; cases q; simp

theorem runner_never_halts (c : Cfg Bool Unit) : ¬ Halts runner c := by
  rintro ⟨c', _, h⟩
  simp [step, runner] at h

/-- Writes `true` in state `false`, then halts in state `true`. -/
def writeOne : Machine Bool Bool
  | false, _ => some (true, .write true)
  | true, _ => none

theorem writeOne_halts : Halts writeOne ⟨false, false, [], []⟩ :=
  ⟨⟨true, true, [], []⟩, Reaches.tail (Reaches.refl _) rfl, rfl⟩

theorem writeOne_irreducible :
    Reach (Rules writeOne) (cfgWord ⟨false, false, [], []⟩) (cfgWord ⟨true, true, [], []⟩) ∧
      Irreducible (Rules writeOne) (cfgWord (⟨true, true, [], []⟩ : Cfg Bool Bool)) :=
  ⟨Reach.single (word_step_fwd rfl),
   (irreducible_iff_halted (rep_exists _)).2 rfl⟩

/-! ### Countermodels for dropped hypotheses -/

/-- `halts_iff` needs `Rep`: the empty word is irreducible for the runner, which never halts. -/
theorem halts_iff_needs_rep :
    ¬ Halts runner (runnerCfg 0) ∧ Reach (Rules runner) [] [] ∧ Irreducible (Rules runner) [] := by
  refine ⟨runner_never_halts _, Reach.refl _, ?_⟩
  intro w' ⟨u, v, l, r, h, hw, _⟩
  cases h <;> simp at hw

/-- `step_bwd` needs `Rep`: a word without the left end marker steps to a word that represents
no configuration. -/
theorem step_bwd_needs_rep :
    Step (Rules runner) [.st (), .sym false, .rend] [.sym false, .st (), .sym false, .rend] ∧
      ∀ c, ¬ Rep c ([.sym false, .st (), .sym false, .rend] : List (Sym Bool Unit)) := by
  refine ⟨⟨[], [], _, _, Rules.rightEnd (q := ()) (a := false) (q' := ()) rfl, rfl, rfl⟩, ?_⟩
  rintro c ⟨d, _, h⟩
  simp [cfgWord] at h

/-- `mem_ruleList_complete` needs the coverage of `Γ`: with an empty symbol list the runner's
right-end rule is missing. -/
theorem ruleList_needs_cover :
    Rules runner [.st (), .sym false, .rend] [.sym false, .st (), .sym default, .rend] ∧
      ¬ inRules (ruleList runner [] [()]) [.st (), .sym false, .rend]
        [.sym false, .st (), .sym default, .rend] := by
  refine ⟨Rules.rightEnd (q := ()) (a := false) (q' := ()) rfl, ?_⟩
  simp [inRules, ruleList]

/-- `mem_ruleList_complete` needs the coverage of `Λ`: with an empty state list the rule list
is empty. -/
theorem ruleList_needs_state_cover :
    Rules runner [.st (), .sym false, .rend] [.sym false, .st (), .sym default, .rend] ∧
      ¬ inRules (ruleList runner [false, true] []) [.st (), .sym false, .rend]
        [.sym false, .st (), .sym default, .rend] := by
  refine ⟨Rules.rightEnd (q := ()) (a := false) (q' := ()) rfl, ?_⟩
  simp [inRules, ruleList]

/-- `rep_unique` cannot conclude equality: one word represents two distinct list
configurations that differ by a trailing blank. -/
theorem rep_unique_not_eq :
    Rep (⟨(), false, [], []⟩ : Cfg Bool Unit) (cfgWord ⟨(), false, [], []⟩) ∧
      Rep (⟨(), false, [false], []⟩ : Cfg Bool Unit) (cfgWord ⟨(), false, [], []⟩) ∧
      (⟨(), false, [], []⟩ : Cfg Bool Unit) ≠ ⟨(), false, [false], []⟩ := by
  refine ⟨rep_exists _, ⟨⟨(), false, [], []⟩, ⟨rfl, rfl, ⟨0, 1, rfl⟩, BlankEq.rfl_of _⟩, rfl⟩, ?_⟩
  intro h
  cases h

end OmegaCodex.Computation.TuringRewriting
