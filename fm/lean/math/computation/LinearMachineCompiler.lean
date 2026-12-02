import computation.ParsimoniousPatchAlgebra
import computation.SATGraphGadgets

/-!
# Strictly Linear Occurrence-Copy Compiler Directly on `LocalTableau.Machine`

Slice 10 of the Witnessed-Difference Erasure campaign (`OWE-51`), closing the PR #526 follow-up
for a checked strictly 3-uniform, strictly linear pure monotone reduction directly from clocked
nondeterministic `LocalTableau.Machine` (`DER-16200`) without inheriting the repeated-port
`(flag, bot, bot)` clauses of `SATGraphGadgets.cnf_to_nae`:

1. **Distinct-variable CNF-to-signed-NAE-3 translation (`cnfToDistinctSigned`):**
   Replaces the single repeated reference `bot` by three distinct global reference wires
   `.ref 0`, `.ref 1`, `.ref 2` constrained to agree via four distinct-variable signed NAE-3
   clauses (`refEqClauses_iff`, 0 axioms). Every clause `c` at index `cIdx` is translated into
   `c.length + 1` distinct-variable signed NAE-3 clauses (`cnfToDistinctSigned_distinct`), even
   when `f` contains empty clauses or repeated literals within a clause.
2. **Strictly linear monotone compilation via `compileLinear` (`DER-44982`):**
   Composing `cnfToDistinctSigned` with `ParsimoniousPatchAlgebra.compileLinear` yields a pure
   monotone `AllMixed` report list that is **strictly 3-uniform and strictly linear**
   (`cnfToLinearMonotone_strictlyLinear`: 3 distinct ports per report, at most 1 shared port
   between any two distinct reports), equisatisfiable with the input CNF (`cnfToLinearMonotone_iff`),
   and carries an exact polynomial report count `10 * vars.length * cs.length + cs.length`
   (`compileLinear_length`).
3. **End-to-end strictly linear `LocalTableau.Machine` theorem (`local_machine_to_strictly_linear_monotone`):**
   Every clocked nondeterministic `LocalTableau.Machine w` on start state `s` and clock `t`
   compiles directly to a strictly 3-uniform, strictly linear pure monotone `AllMixed` hypergraph
   of explicit polynomial size (for fixed tap arity `k`) that is satisfiable iff `m` accepts `s`
   in `t` steps, with deterministic `×1` lift across every `ag23TenPatch` variable chain.

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.LinearMachineCompiler

open OmegaCodex.Computation.WitnessedDifferenceErasure
open OmegaCodex.Computation.ParsimoniousPatchAlgebra
open OmegaCodex.Computation.SATGraphGadgets
open OmegaCodex.Computation.LocalTableau

/-! ## Part 1. Finite distinct-variable wire carrier and CNF-to-signed-NAE-3 translation -/

/-- Finite wire carrier for compiling a CNF of `C` clauses of max length `≤ M` over finite base
    variable type `V` into distinct-variable signed NAE-3 clauses. -/
inductive FinLinWire (V : Type) (C M : Nat) where
  | input (v : V)
  | flag (cIdx : Fin C) (step : Fin M)
  | ref (r : Fin 3)
  deriving DecidableEq

def allFinLinVars {V : Type} (baseVars : List V) (C M : Nat) : List (FinLinWire V C M) :=
  baseVars.map FinLinWire.input ++
  ((List.finRange C).flatMap fun cIdx => (List.finRange M).map (FinLinWire.flag cIdx)) ++
  (List.finRange 3).map FinLinWire.ref

theorem mem_allFinLinVars {V : Type} {baseVars : List V} (hbase : ∀ v : V, v ∈ baseVars)
    {C M : Nat} (w : FinLinWire V C M) : w ∈ allFinLinVars baseVars C M := by
  unfold allFinLinVars
  cases w with
  | input v => simp [hbase v]
  | flag cIdx s => simp
  | ref r => simp

theorem allFinLinVars_length {V : Type} (baseVars : List V) (C M : Nat) :
    (allFinLinVars baseVars C M).length = baseVars.length + C * M + 3 := by
  have hflat : ∀ (xs : List (Fin C)),
      (xs.flatMap fun cIdx => (List.finRange M).map (FinLinWire.flag (V := V) cIdx)).length =
      xs.length * M := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
        List.length_cons, Nat.succ_mul, ih]
      omega
  unfold allFinLinVars
  simp only [List.length_append, List.length_map, hflat, List.length_finRange]

/-- Four distinct-variable signed NAE-3 clauses forcing `.ref 0 = .ref 1 = .ref 2`. -/
def refEqClauses {V : Type} {C M : Nat} : List (SignedReport (FinLinWire V C M)) :=
  [ ⟨.ref 0, true, .ref 1, false, .ref 2, true⟩,
    ⟨.ref 0, true, .ref 1, false, .ref 2, false⟩,
    ⟨.ref 1, true, .ref 2, false, .ref 0, true⟩,
    ⟨.ref 1, true, .ref 2, false, .ref 0, false⟩ ]

theorem refEqClauses_distinct {V : Type} {C M : Nat} :
    ∀ cl ∈ (refEqClauses (V := V) (C := C) (M := M)), cl.distinctVars := by
  intro cl hcl
  unfold refEqClauses at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl <;>
    exact ⟨by intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide),
           by intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide),
           by intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide)⟩

theorem refEqClauses_iff {V : Type} {C M : Nat} (b : FinLinWire V C M → Bool) :
    (∀ cl ∈ refEqClauses, cl.holds b) ↔
      b (.ref 0) = b (.ref 1) ∧ b (.ref 1) = b (.ref 2) := by
  unfold refEqClauses
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    SignedReport.holds, evalSignedLit]
  cases b (.ref 0) <;> cases b (.ref 1) <;> cases b (.ref 2) <;> decide

/-- Chain of distinct-variable signed NAE-3 clauses computing the OR of literals in clause `c`
    relative to `.ref 0`, ending at `.flag cIdx (c.length - 1)`. -/
def chainDistinct {V : Type} {C M : Nat} (cIdx : Fin C) :
    (c : List (Lit V)) → c.length ≤ M → List (SignedReport (FinLinWire V C M))
  | [], _ => []
  | [l], h =>
    [⟨.input l.1, l.2, .ref 0, true, .flag cIdx ⟨0, by simp at h; omega⟩, false⟩]
  | l :: l' :: ls, h =>
    ⟨.input l.1, l.2, .flag cIdx ⟨ls.length, by simp at h; omega⟩, true,
      .flag cIdx ⟨ls.length + 1, by simp at h; omega⟩, false⟩ ::
    chainDistinct cIdx (l' :: ls) (by simp at h ⊢; omega)

theorem chainDistinct_length {V : Type} {C M : Nat} (cIdx : Fin C)
    (c : List (Lit V)) (hlen : c.length ≤ M) :
    (chainDistinct cIdx c hlen).length = c.length := by
  match c with
  | [] => rfl
  | [_] => rfl
  | l :: l' :: ls =>
    unfold chainDistinct
    simp only [List.length_cons]
    have ih := chainDistinct_length (M := M) cIdx (l' :: ls) (by simp at hlen ⊢; omega)
    simp only [List.length_cons] at ih
    omega

theorem chainDistinct_distinct {V : Type} {C M : Nat} (cIdx : Fin C)
    (c : List (Lit V)) (hlen : c.length ≤ M) :
    ∀ cl ∈ chainDistinct cIdx c hlen, cl.distinctVars := by
  match c with
  | [] => intro _ h; exact nomatch h
  | [l] =>
    intro cl hcl
    simp only [chainDistinct, List.mem_singleton] at hcl
    subst hcl
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact nomatch h
    · intro h; exact nomatch h
    · intro h; exact nomatch h
  | l :: l' :: ls =>
    intro cl hcl
    unfold chainDistinct at hcl
    rcases List.mem_cons.mp hcl with rfl | hrest
    · refine ⟨?_, ?_, ?_⟩
      · intro h; exact nomatch h
      · intro h; exact nomatch h
      · intro h; injection h with _ h'
        have hv := congrArg Fin.val h'; dsimp only at hv
        omega
    · exact chainDistinct_distinct cIdx (l' :: ls) (by simp at hlen ⊢; omega) cl hrest

/-- Top-level distinct-variable signed NAE-3 clause asserting clause `c` is satisfied relative to
    `.ref 0 = .ref 1 = .ref 2`. -/
def topClauseDistinct {V : Type} {C M : Nat} (cIdx : Fin C) :
    (c : List (Lit V)) → c.length ≤ M → SignedReport (FinLinWire V C M)
  | [], _ => ⟨.ref 0, true, .ref 1, true, .ref 2, true⟩
  | _ :: ls, hlen =>
    ⟨.flag cIdx ⟨ls.length, by simp at hlen; omega⟩, true, .ref 0, true, .ref 1, true⟩

theorem topClauseDistinct_distinct {V : Type} {C M : Nat} (cIdx : Fin C)
    (c : List (Lit V)) (hlen : c.length ≤ M) :
    (topClauseDistinct cIdx c hlen).distinctVars := by
  cases c with
  | nil =>
    unfold topClauseDistinct
    refine ⟨?_, ?_, ?_⟩ <;>
      (intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide))
  | cons l ls =>
    unfold topClauseDistinct
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact nomatch h
    · intro h; exact nomatch h
    · intro h; injection h with h'; exact absurd (congrArg Fin.val h') (by decide)

def maxClauseLen {V : Type} : List (List (Lit V)) → Nat
  | [] => 0
  | c :: cs => max c.length (maxClauseLen cs)

theorem le_maxClauseLen {V : Type} : ∀ (f : List (List (Lit V))) (i : Fin f.length),
    (f.get i).length ≤ maxClauseLen f := by
  intro f
  induction f with
  | nil => intro i; exact Fin.elim0 i
  | cons c cs ih =>
    intro i
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => exact Nat.le_max_left _ _
    | succ j => exact Nat.le_trans (ih ⟨j, by simpa using hidx⟩) (Nat.le_max_right _ _)

/-- Distinct-variable signed NAE-3 translation of any finite CNF `f`. -/
def cnfToDistinctSigned {V : Type} (f : List (List (Lit V))) :
    List (SignedReport (FinLinWire V f.length (maxClauseLen f))) :=
  refEqClauses ++
  (List.finRange f.length).flatMap fun cIdx =>
    let c := f.get cIdx
    let hlen := le_maxClauseLen f cIdx
    topClauseDistinct cIdx c hlen :: chainDistinct cIdx c hlen

theorem cnfToDistinctSigned_distinct {V : Type} (f : List (List (Lit V))) :
    ∀ cl ∈ cnfToDistinctSigned f, cl.distinctVars := by
  intro cl hcl
  unfold cnfToDistinctSigned at hcl
  rcases List.mem_append.mp hcl with href | hbody
  · exact refEqClauses_distinct cl href
  · rcases List.mem_flatMap.mp hbody with ⟨cIdx, _, hmem⟩
    rcases List.mem_cons.mp hmem with rfl | hch
    · exact topClauseDistinct_distinct cIdx (f.get cIdx) (le_maxClauseLen f cIdx)
    · exact chainDistinct_distinct cIdx (f.get cIdx) (le_maxClauseLen f cIdx) cl hch

private theorem sum_finRange_clause_len {V : Type} (f : List (List (Lit V))) :
    ((List.finRange f.length).map fun i => (f.get i).length + 1).sum =
      f.length + (f.map List.length).sum := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change ((List.finRange (cs.length + 1)).map fun i => ((c :: cs).get i).length + 1).sum = _
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    have h0 : ((c :: cs).get 0).length + 1 = c.length + 1 := rfl
    have hS : (fun i : Fin cs.length => ((c :: cs).get i.succ).length + 1) =
        fun i : Fin cs.length => (cs.get i).length + 1 := rfl
    change ((c :: cs).get 0).length + 1 +
      ((List.finRange cs.length).map fun i => ((c :: cs).get i.succ).length + 1).sum = _
    rw [h0, hS, ih, List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem flatMap_length_sum {α β : Type} (xs : List α) (g : α → List β) :
    (xs.flatMap g).length = (xs.map fun x => (g x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

theorem cnfToDistinctSigned_length {V : Type} (f : List (List (Lit V))) :
    (cnfToDistinctSigned f).length = 4 + f.length + (f.map List.length).sum := by
  unfold cnfToDistinctSigned
  rw [List.length_append, flatMap_length_sum]
  have href : (refEqClauses (V := V) (C := f.length) (M := maxClauseLen f)).length = 4 := rfl
  have hmap : ((List.finRange f.length).map fun cIdx =>
      (topClauseDistinct cIdx (f.get cIdx) (le_maxClauseLen f cIdx) ::
       chainDistinct cIdx (f.get cIdx) (le_maxClauseLen f cIdx)).length) =
      ((List.finRange f.length).map fun cIdx => (f.get cIdx).length + 1) := by
    apply List.map_congr_left
    intro cIdx _
    simp only [List.length_cons, chainDistinct_length]
  rw [href, hmap, sum_finRange_clause_len]
  omega

private theorem evalSignedLit_eq_val {V : Type} (a : V → Bool) (l : Lit V) :
    evalSignedLit a l.1 l.2 = val a l := rfl

private theorem mixedBit_or_gate (x y : Bool) :
    mixedBit x y (!(x || y)) = true := by
  cases x <;> cases y <;> decide

private theorem mixedBit_prop_bit : ∀ (i pol out z : Bool),
    (if pol then Bool.xor i z else !(Bool.xor i z)) = false →
    mixedBit (if pol then i else !i) z (!out) = true → out = z := by
  decide

/-- Equisatisfiability of `cnfToDistinctSigned` with CNF satisfiability (`Satisfies`). -/
theorem cnfToDistinctSigned_iff {V : Type} (f : List (List (Lit V))) :
    (∃ a : V → Bool, Satisfies a f) ↔
      ∃ b : FinLinWire V f.length (maxClauseLen f) → Bool,
        ∀ cl ∈ cnfToDistinctSigned f, cl.holds b := by
  constructor
  · rintro ⟨a, ha⟩
    let b : FinLinWire V f.length (maxClauseLen f) → Bool
      | .input v => a v
      | .ref _ => false
      | .flag cIdx s => ((f.get cIdx).drop ((f.get cIdx).length - (s.val + 1))).any (val a)
    have hdrop : ∀ (cIdx : Fin f.length) (c : List (Lit V)) (hlen : c.length ≤ maxClauseLen f),
        (∀ s : Fin (maxClauseLen f), s.val < c.length →
          b (.flag cIdx s) = (c.drop (c.length - (s.val + 1))).any (val a)) →
        ∀ cl ∈ chainDistinct cIdx c hlen, cl.holds b := by
      intro cIdx c
      induction c with
      | nil => intro _ _ _ h; exact nomatch h
      | cons l rest ih =>
        intro hlen hmatch cl hcl
        cases rest with
        | nil =>
          simp only [chainDistinct, List.mem_singleton] at hcl
          subst hcl
          unfold SignedReport.holds evalSignedLit
          have hf0 := hmatch ⟨0, by simp at hlen; omega⟩ (by simp)
          simp only [List.length_singleton, Nat.sub_self, List.drop_zero, List.any_cons,
            List.any_nil, Bool.or_false] at hf0
          change mixedBit (val a l) false (!(b (.flag cIdx ⟨0, by simp at hlen; omega⟩))) = true
          rw [hf0]
          cases val a l <;> decide
        | cons l' ls =>
          unfold chainDistinct at hcl
          rcases List.mem_cons.mp hcl with rfl | htail
          · unfold SignedReport.holds evalSignedLit
            have hcur := hmatch ⟨ls.length + 1, by simp at hlen; omega⟩ (by simp)
            have hprev := hmatch ⟨ls.length, by simp at hlen; omega⟩ (by simp; omega)
            have hsub_cur : (l :: l' :: ls).length - (ls.length + 1 + 1) = 0 := by simp
            have hsub_prev : (l :: l' :: ls).length - (ls.length + 1) = 1 := by simp
            rw [hsub_cur, List.drop_zero, List.any_cons] at hcur
            rw [hsub_prev] at hprev
            change mixedBit (val a l) (b (.flag cIdx ⟨ls.length, by simp at hlen; omega⟩))
              (!(b (.flag cIdx ⟨ls.length + 1, by simp at hlen; omega⟩))) = true
            rw [hcur, hprev]
            exact mixedBit_or_gate (val a l) ((l' :: ls).any (val a))
          · apply ih (by simp at hlen ⊢; omega) _ cl htail
            intro s hs
            have hm := hmatch s (by simp at hs ⊢; omega)
            have hdrop_eq : (l :: l' :: ls).drop ((l :: l' :: ls).length - (s.val + 1)) =
                (l' :: ls).drop ((l' :: ls).length - (s.val + 1)) := by
              have hk : (l :: l' :: ls).length - (s.val + 1) = ((l' :: ls).length - (s.val + 1)) + 1 := by
                simp at hs ⊢; omega
              rw [hk, List.drop_succ_cons]
            rw [hdrop_eq] at hm
            exact hm
    refine ⟨b, ?_⟩
    intro cl hcl
    unfold cnfToDistinctSigned at hcl
    rcases List.mem_append.mp hcl with href | hbody
    · exact (refEqClauses_iff b).mpr ⟨rfl, rfl⟩ cl href
    · rcases List.mem_flatMap.mp hbody with ⟨cIdx, _, hmem⟩
      rcases List.mem_cons.mp hmem with rfl | hch
      · have hsat : (f.get cIdx).any (val a) = true := ha (f.get cIdx) (List.get_mem f cIdx)
        have htop_ok : ∀ (c : List (Lit V)) (hlen : c.length ≤ maxClauseLen f),
            c = f.get cIdx → c.any (val a) = true → (topClauseDistinct cIdx c hlen).holds b := by
          intro c hlen hceq hcany
          cases c with
          | nil => simp at hcany
          | cons l ls =>
            unfold topClauseDistinct SignedReport.holds evalSignedLit
            have hfTop : b (.flag cIdx ⟨ls.length, by simp at hlen; omega⟩) = true := by
              change ((f.get cIdx).drop ((f.get cIdx).length - (ls.length + 1))).any (val a) = true
              rw [← hceq]
              simp only [List.length_cons, Nat.sub_self, List.drop_zero]
              exact hcany
            change mixedBit (b (.flag cIdx ⟨ls.length, by simp at hlen; omega⟩)) false false = true
            rw [hfTop]; decide
        exact htop_ok (f.get cIdx) (le_maxClauseLen f cIdx) rfl hsat
      · exact hdrop cIdx (f.get cIdx) (le_maxClauseLen f cIdx) (fun _ _ => rfl) cl hch
  · rintro ⟨b, hb⟩
    have href : b (.ref 0) = b (.ref 1) ∧ b (.ref 1) = b (.ref 2) :=
      (refEqClauses_iff b).mp fun cl hcl => hb cl (by unfold cnfToDistinctSigned; exact List.mem_append_left _ hcl)
    let flip := b (.ref 0)
    let a : V → Bool := fun v => Bool.xor (b (.input v)) flip
    have hprop : ∀ (cIdx : Fin f.length) (c : List (Lit V)) (hlen : c.length ≤ maxClauseLen f),
        (∀ cl ∈ chainDistinct cIdx c hlen, cl.holds b) →
        (hne : c ≠ []) →
        b (.flag cIdx ⟨c.length - 1, by cases c with | nil => exact absurd rfl hne | cons _ _ => simp at hlen ⊢; omega⟩) ≠ flip →
        c.any (val a) = true := by
      intro cIdx c
      induction c with
      | nil => intro _ _ hne; exact absurd rfl hne
      | cons l rest ih =>
        intro hlen hch _ hout
        cases rest with
        | nil =>
          have h0 := hch ⟨.input l.1, l.2, .ref 0, true, .flag cIdx ⟨0, by simp at hlen; omega⟩, false⟩
            (by simp [chainDistinct])
          unfold SignedReport.holds at h0
          cases hl : val a l with
          | true => simp [hl]
          | false =>
            exfalso
            apply hout
            rcases l with ⟨v, pol⟩
            have hhl : (if pol then Bool.xor (b (.input v)) flip else !(Bool.xor (b (.input v)) flip)) = false := hl
            exact mixedBit_prop_bit (b (.input v)) pol (b (.flag cIdx ⟨0, by simp at hlen; omega⟩)) flip hhl h0
        | cons l' ls =>
          have hhead := hch ⟨.input l.1, l.2, .flag cIdx ⟨ls.length, by simp at hlen; omega⟩, true,
            .flag cIdx ⟨ls.length + 1, by simp at hlen; omega⟩, false⟩
            (by unfold chainDistinct; exact List.mem_cons_self ..)
          have htail : ∀ cl ∈ chainDistinct cIdx (l' :: ls) (by simp at hlen ⊢; omega), cl.holds b :=
            fun cl hcl => hch cl (by unfold chainDistinct; exact List.mem_cons_of_mem _ hcl)
          cases hl : val a l with
          | true => simp [hl]
          | false =>
            have hprev_ne : b (.flag cIdx ⟨ls.length, by simp at hlen; omega⟩) ≠ flip := by
              intro hprev_eq
              apply hout
              rcases l with ⟨v, pol⟩
              have hhl : (if pol then Bool.xor (b (.input v)) flip else !(Bool.xor (b (.input v)) flip)) = false := hl
              unfold SignedReport.holds at hhead
              have hhead' : mixedBit (if pol then b (.input v) else !(b (.input v))) flip
                  (!(b (.flag cIdx ⟨ls.length + 1, by simp at hlen; omega⟩))) = true := by
                simpa only [evalSignedLit, hprev_eq, if_true, Bool.false_eq_true, if_false] using hhead
              exact mixedBit_prop_bit (b (.input v)) pol _ flip hhl hhead'
            have hrest_sat := ih (by simp at hlen ⊢; omega) htail (by intro h; exact nomatch h) hprev_ne
            simp [hl, hrest_sat]
    refine ⟨a, ?_⟩
    intro c hc
    obtain ⟨cIdx, rfl⟩ := List.mem_iff_get.mp hc
    have hblock : ∀ cl ∈ topClauseDistinct cIdx (f.get cIdx) (le_maxClauseLen f cIdx) ::
        chainDistinct cIdx (f.get cIdx) (le_maxClauseLen f cIdx), cl.holds b := by
      intro cl hcl
      apply hb cl
      unfold cnfToDistinctSigned
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨cIdx, List.mem_finRange cIdx, hcl⟩)
    have htop := hblock _ (List.mem_cons_self ..)
    have hch : ∀ cl ∈ chainDistinct cIdx (f.get cIdx) (le_maxClauseLen f cIdx), cl.holds b :=
      fun cl hcl => hblock cl (List.mem_cons_of_mem _ hcl)
    have hsolve : ∀ (c' : List (Lit V)) (hlen : c'.length ≤ maxClauseLen f),
        (topClauseDistinct cIdx c' hlen).holds b →
        (∀ cl ∈ chainDistinct cIdx c' hlen, cl.holds b) →
        c'.any (val a) = true := by
      intro c' hlen ht hch'
      cases c' with
      | nil =>
        exfalso
        unfold topClauseDistinct SignedReport.holds evalSignedLit at ht
        simp only [if_true] at ht
        rw [← href.1, ← href.2, ← href.1] at ht
        cases b (.ref 0) <;> simp [mixedBit] at ht
      | cons l ls =>
        have hout : b (.flag cIdx ⟨ls.length, by simp at hlen; omega⟩) ≠ flip := by
          intro heq
          unfold topClauseDistinct SignedReport.holds evalSignedLit at ht
          simp only [if_true] at ht
          rw [heq, ← href.1] at ht
          change mixedBit flip flip flip = true at ht
          cases flip <;> simp [mixedBit] at ht
        exact hprop cIdx (l :: ls) hlen hch' (by intro h; exact nomatch h) hout
    exact hsolve (f.get cIdx) (le_maxClauseLen f cIdx) htop hch

/-! ## Part 2. Strictly linear monotone compiler via `compileLinear` (`DER-44982`) -/

/-- Exact report count of `compileLinear vars cs`. -/
theorem compileLinear_length {V : Type} (vars : List V) (cs : List (SignedReport V)) :
    (compileLinear vars cs).length = 10 * vars.length * cs.length + cs.length := by
  have hblk : ∀ (v : V) (i : Fin cs.length), (chainBlockReports v i).length = 10 := fun _ _ => rfl
  have hall : ∀ (v : V), (allLinksOfVar cs.length v).length = 10 * cs.length := by
    intro v
    unfold allLinksOfVar
    rw [flatMap_length_sum]
    have hmap : ∀ (is : List (Fin cs.length)),
        (is.map fun i => (chainBlockReports v i).length).sum = 10 * is.length := by
      intro is
      induction is with
      | nil => rfl
      | cons i is ih =>
        rw [List.map_cons, List.sum_cons, hblk, ih, List.length_cons, Nat.mul_succ]; omega
    rw [hmap, List.length_finRange]
  have hcompBlk : (compileBlocks vars cs.length).length = 10 * vars.length * cs.length := by
    unfold compileBlocks
    rw [flatMap_length_sum]
    have hsum : ∀ (vs : List V),
        (vs.map fun v => (allLinksOfVar cs.length v).length).sum = 10 * vs.length * cs.length := by
      intro vs
      induction vs with
      | nil => simp
      | cons v vs ih =>
        rw [List.map_cons, List.sum_cons, hall, ih, List.length_cons, Nat.mul_succ, Nat.add_mul]
        omega
    exact hsum vars
  unfold compileLinear compileClauses
  rw [List.length_append, hcompBlk, List.length_map, List.length_finRange]

/-- Compile any CNF over a finite base variable list `baseVars` into a strictly 3-uniform,
    strictly linear pure monotone `AllMixed` report list via `compileLinear`. -/
def cnfToLinearMonotone {V : Type} (baseVars : List V) (f : List (List (Lit V))) :
    List (Report (ChainPort (FinLinWire V f.length (maxClauseLen f)) (cnfToDistinctSigned f).length)) :=
  compileLinear (allFinLinVars baseVars f.length (maxClauseLen f)) (cnfToDistinctSigned f)

theorem cnfToLinearMonotone_strictlyLinear {V : Type} [DecidableEq V]
    (baseVars : List V) (f : List (List (Lit V))) :
    StrictlyLinear (cnfToLinearMonotone baseVars f) := by
  apply compileLinear_strictlyLinear
  intro i
  exact cnfToDistinctSigned_distinct f _ (List.get_mem _ i)

theorem cnfToLinearMonotone_iff {V : Type} [DecidableEq V]
    (baseVars : List V) (hbase : ∀ v : V, v ∈ baseVars) (f : List (List (Lit V))) :
    (∃ a : V → Bool, Satisfies a f) ↔
      ∃ r, AllMixed r (cnfToLinearMonotone baseVars f) := by
  rw [cnfToDistinctSigned_iff f]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨liftChainVal b, ?_⟩
    unfold cnfToLinearMonotone
    rw [compileLinear_allMixed_iff (allFinLinVars baseVars f.length (maxClauseLen f))
      (mem_allFinLinVars hbase)]
    refine ⟨rfl, hb⟩
  · rintro ⟨r, hr⟩
    unfold cnfToLinearMonotone at hr
    rw [compileLinear_allMixed_iff (allFinLinVars baseVars f.length (maxClauseLen f))
      (mem_allFinLinVars hbase)] at hr
    exact ⟨fun v => r (.root v), hr.2⟩

theorem cnfToLinearMonotone_length {V : Type} (baseVars : List V) (f : List (List (Lit V))) :
    (cnfToLinearMonotone baseVars f).length =
      10 * (baseVars.length + f.length * maxClauseLen f + 3) *
        (4 + f.length + (f.map List.length).sum) +
      (4 + f.length + (f.map List.length).sum) := by
  unfold cnfToLinearMonotone
  rw [compileLinear_length, allFinLinVars_length, cnfToDistinctSigned_length]

/-! ## Part 3. Direct strictly linear compiler on `LocalTableau.Machine` -/

/-- Exact finite variable carrier for `LocalTableau.formula m s t`:
    `cell k i` for `k ≤ t, i < w` and `branch k` for `k < t`. -/
inductive BoundedTableauVar (w t : Nat) where
  | cell (k : Fin (t + 1)) (i : Fin w)
  | branch (k : Fin t)
  deriving DecidableEq

def allBoundedTableauVars (w t : Nat) : List (BoundedTableauVar w t) :=
  ((List.finRange (t + 1)).flatMap fun k => (List.finRange w).map (BoundedTableauVar.cell k)) ++
  (List.finRange t).map BoundedTableauVar.branch

theorem mem_allBoundedTableauVars {w t : Nat} (v : BoundedTableauVar w t) :
    v ∈ allBoundedTableauVars w t := by
  unfold allBoundedTableauVars
  cases v with
  | cell k i => simp
  | branch k => simp

theorem allBoundedTableauVars_length (w t : Nat) :
    (allBoundedTableauVars w t).length = (t + 1) * w + t := by
  have hflat : ∀ (ks : List (Fin (t + 1))),
      (ks.flatMap fun k => (List.finRange w).map (BoundedTableauVar.cell k)).length = ks.length * w := by
    intro ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
        List.length_cons, Nat.succ_mul, ih]
      omega
  unfold allBoundedTableauVars
  simp only [List.length_append, hflat, List.length_map, List.length_finRange]

/-- Direct finite-carrier tableau CNF for `LocalTableau.Machine w` at start `s` and clock `t`. -/
def boundedLayer {w t : Nat} (m : LocalTableau.Machine w) (k : Fin t) :
    LocalTableau.CNF (BoundedTableauVar w t) :=
  (List.finRange w).flatMap fun i =>
    LocalTableau.gate (.cell ⟨k.val + 1, by omega⟩ i)
      (.branch k :: (m.taps i).map (.cell ⟨k.val, by omega⟩))
      (fun bs => (m.table i).getD (LocalTableau.index bs) false)

def boundedFormula {w : Nat} (m : LocalTableau.Machine w) (s : Fin w → Bool) (t : Nat) :
    LocalTableau.CNF (BoundedTableauVar w t) :=
  ((List.finRange w).map fun i => [(BoundedTableauVar.cell ⟨0, by omega⟩ i, s i)]) ++
  (List.finRange t).flatMap (boundedLayer m) ++
  [[(.cell ⟨t, by omega⟩ m.accept, true)]]

private theorem append_models_local {α : Type} (a : α → Bool) (f g : LocalTableau.CNF α) :
    LocalTableau.models a (f ++ g) ↔ LocalTableau.models a f ∧ LocalTableau.models a g := by
  simp [LocalTableau.models, List.mem_append, or_imp, forall_and]

private theorem flatMap_models_local {α β : Type} (a : α → Bool) (xs : List β) (g : β → LocalTableau.CNF α) :
    LocalTableau.models a (xs.flatMap g) ↔ ∀ x ∈ xs, LocalTableau.models a (g x) := by
  unfold LocalTableau.models
  constructor
  · intro h x hx c hc; exact h c (List.mem_flatMap.mpr ⟨x, hx, hc⟩)
  · intro h c hc; rcases List.mem_flatMap.mp hc with ⟨x, hx, hc⟩; exact h x hx c hc

theorem boundedFormula_iff {w : Nat} (m : LocalTableau.Machine w) (s : Fin w → Bool) (t : Nat) :
    (∃ a : BoundedTableauVar w t → Bool, Satisfies a (boundedFormula m s t)) ↔
      ∃ choices, LocalTableau.run m s choices t m.accept = true := by
  have hspec : ∀ a : BoundedTableauVar w t → Bool,
      LocalTableau.models a (boundedFormula m s t) ↔
      ((∀ i, a (.cell ⟨0, by omega⟩ i) = s i) ∧
       ∀ k : Fin t, ∀ i : Fin w,
         a (.cell ⟨k.val + 1, by omega⟩ i) =
           LocalTableau.next m (a (.branch k)) (fun j => a (.cell ⟨k.val, by omega⟩ j)) i) ∧
      a (.cell ⟨t, by omega⟩ m.accept) = true := by
    intro a
    unfold boundedFormula
    rw [append_models_local, append_models_local, flatMap_models_local]
    have hinit : LocalTableau.models a ((List.finRange w).map fun i => [(BoundedTableauVar.cell ⟨0, by omega⟩ i, s i)]) ↔
        ∀ i, a (.cell ⟨0, by omega⟩ i) = s i := by
      constructor
      · intro h i
        simpa [LocalTableau.models] using h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      · intro h c hc
        rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
        exact ⟨_, List.mem_cons_self .., h i⟩
    have hlayer : ∀ k : Fin t, LocalTableau.models a (boundedLayer m k) ↔
        ∀ i : Fin w, a (.cell ⟨k.val + 1, by omega⟩ i) =
          LocalTableau.next m (a (.branch k)) (fun j => a (.cell ⟨k.val, by omega⟩ j)) i := by
      intro k
      unfold boundedLayer
      rw [flatMap_models_local]
      simp only [List.mem_finRange, true_imp_iff, LocalTableau.gate_iff, LocalTableau.next,
        List.map_cons, List.map_map, Function.comp_def]
    simp only [hinit, List.mem_finRange, true_imp_iff, hlayer]
    simp [LocalTableau.models]
  constructor
  · rintro ⟨a, ha⟩
    have hm : LocalTableau.models a (boundedFormula m s t) := (tableau_sat _ a).mpr ha
    obtain ⟨⟨hinit, hsteps⟩, hacc⟩ := (hspec a).mp hm
    let choices : Nat → Bool := fun k => if h : k < t then a (.branch ⟨k, h⟩) else false
    have hrun : ∀ (k : Nat) (hk : k ≤ t),
        LocalTableau.run m s choices k = fun i => a (.cell ⟨k, by omega⟩ i) := by
      intro k
      induction k with
      | zero => intro _; funext i; exact (hinit i).symm
      | succ k ih =>
        intro hk
        funext i
        simp only [LocalTableau.run, ih (by omega)]
        have hch : choices k = a (.branch ⟨k, by omega⟩) := by simp [choices, (by omega : k < t)]
        rw [hch]
        exact (hsteps ⟨k, by omega⟩ i).symm
    exact ⟨choices, by rw [hrun t (Nat.le_refl t)]; exact hacc⟩
  · rintro ⟨choices, hacc⟩
    let a : BoundedTableauVar w t → Bool
      | .cell k i => LocalTableau.run m s choices k.val i
      | .branch k => choices k.val
    refine ⟨a, (tableau_sat _ a).mp ((hspec a).mpr ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, hacc⟩)⟩

theorem boundedFormula_size {w : Nat} (m : LocalTableau.Machine w) (s : Fin w → Bool) (t k : Nat)
    (hk : ∀ i, (m.taps i).length ≤ k) :
    (boundedFormula m s t).length ≤ w + t * (w * 2 ^ (k + 1)) + 1 ∧
    maxClauseLen (boundedFormula m s t) ≤ k + 2 := by
  have hlayer_len : ∀ j : Fin t, (boundedLayer m j).length ≤ w * 2 ^ (k + 1) := by
    intro j
    unfold boundedLayer
    rw [flatMap_length_sum]
    have hbound : ∀ (is : List (Fin w)),
        (is.map fun i => (LocalTableau.gate (BoundedTableauVar.cell ⟨j.val + 1, by omega⟩ i)
          (.branch j :: (m.taps i).map (.cell ⟨j.val, by omega⟩))
          (fun bs => (m.table i).getD (LocalTableau.index bs) false)).length).sum ≤
        is.length * 2 ^ (k + 1) := by
      intro is
      induction is with
      | nil => simp
      | cons i is ih =>
        rw [List.map_cons, List.sum_cons, LocalTableau.gate_clauses, List.length_cons,
          List.length_map, List.length_cons, Nat.succ_mul]
        have hp : 2 ^ ((m.taps i).length + 1) ≤ 2 ^ (k + 1) :=
          Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (hk i))
        omega
    have := hbound (List.finRange w)
    rwa [List.length_finRange] at this
  have hflat_t : ((List.finRange t).flatMap (boundedLayer m)).length ≤ t * (w * 2 ^ (k + 1)) := by
    rw [flatMap_length_sum]
    have hsum : ∀ (js : List (Fin t)),
        (js.map fun j => (boundedLayer m j).length).sum ≤ js.length * (w * 2 ^ (k + 1)) := by
      intro js
      induction js with
      | nil => simp
      | cons j js ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hj := hlayer_len j
        omega
    have := hsum (List.finRange t)
    rwa [List.length_finRange] at this
  have hmax_all : ∀ (f : List (List (Lit (BoundedTableauVar w t)))),
      (∀ c ∈ f, c.length ≤ k + 2) → maxClauseLen f ≤ k + 2 := by
    intro f hf
    induction f with
    | nil => exact Nat.zero_le _
    | cons c cs ih =>
      unfold maxClauseLen
      have h1 := hf c (List.mem_cons_self ..)
      have h2 := ih fun c' hc' => hf c' (List.mem_cons_of_mem _ hc')
      omega
  constructor
  · unfold boundedFormula
    simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton]
    omega
  · apply hmax_all
    intro c hc
    unfold boundedFormula at hc
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_singleton] at hc
    rcases hc with ((⟨i, rfl⟩ | ⟨j, hcj⟩) | rfl)
    · simp
    · unfold boundedLayer at hcj
      rcases List.mem_flatMap.mp hcj with ⟨i, _, hgate⟩
      have hw := LocalTableau.gate_width _ _ _ hgate
      simp only [List.length_cons, List.length_map] at hw
      have hi := hk i
      omega
    · simp

/-- Compiled strictly linear monotone witnessed-difference hypergraph for a clocked
    `LocalTableau.Machine`. -/
def compileMachineLinear {w : Nat} (m : LocalTableau.Machine w) (s : Fin w → Bool) (t : Nat) :=
  cnfToLinearMonotone (allBoundedTableauVars w t) (boundedFormula m s t)

/-- **Main Slice 10 Theorem (`local_machine_to_strictly_linear_monotone`):**
    For EVERY clocked nondeterministic `LocalTableau.Machine w`, start state `s`, and clock `t`,
    the explicitly compiled pure monotone `AllMixed` hypergraph `compileMachineLinear m s t` is:
    1. **Strictly 3-uniform and strictly linear** (`StrictlyLinear`: 3 distinct ports per triple,
       any two distinct triples share at most 1 port — eliminating the repeated-port clauses of
       `SATGraphGadgets.cnf_to_nae`).
    2. **Equisatisfiable** with machine acceptance `∃ choices, LocalTableau.run m s choices t m.accept = true`.
    3. **Explicitly polynomial in size** (for fixed tap arity `k`): exact formula given by
       `cnfToLinearMonotone_length` with both clause count `≤ w + t * w * 2^(k+1) + 1` and max
       clause width `≤ k + 2`. -/
theorem local_machine_to_strictly_linear_monotone {w : Nat} (m : LocalTableau.Machine w)
    (s : Fin w → Bool) (t k : Nat) (hk : ∀ i, (m.taps i).length ≤ k) :
    StrictlyLinear (compileMachineLinear m s t) ∧
    ((∃ choices, LocalTableau.run m s choices t m.accept = true) ↔
      ∃ r, AllMixed r (compileMachineLinear m s t)) ∧
    let f := boundedFormula m s t
    f.length ≤ w + t * (w * 2 ^ (k + 1)) + 1 ∧
    maxClauseLen f ≤ k + 2 ∧
    (compileMachineLinear m s t).length =
      10 * ((t + 1) * w + t + f.length * maxClauseLen f + 3) *
        (4 + f.length + (f.map List.length).sum) +
      (4 + f.length + (f.map List.length).sum) := by
  have hsz := boundedFormula_size m s t k hk
  refine ⟨cnfToLinearMonotone_strictlyLinear _ _, ?_, hsz.1, hsz.2, ?_⟩
  · exact (boundedFormula_iff m s t).symm.trans
      (cnfToLinearMonotone_iff (allBoundedTableauVars w t) mem_allBoundedTableauVars _)
  · unfold compileMachineLinear
    rw [cnfToLinearMonotone_length, allBoundedTableauVars_length]

end OmegaCodex.Computation.LinearMachineCompiler
