/-! Hypothesis support, sound valuations and hitting sets of contradictions.

Adapted from dbccpage/19L57G1 at 217130a61a1c591d42f746f7508ffa27b6f7b03b,
research/x302_operational_reasoning/lean/OperationalReasoning.lean. -/

namespace Reasoning.SupportedDerivations

set_option linter.unusedVariables false

inductive Formula where
  | atom : Nat → Formula
  | notF : Formula → Formula
  | andF : Formula → Formula → Formula
  | orF : Formula → Formula → Formula
  | impliesF : Formula → Formula → Formula
  | eqVal : Nat → Nat → Formula  -- carrier variable = value
  | bot : Formula
  deriving DecidableEq, Repr

open Formula

structure Valuation where
  atomVal : Nat → Prop
  carrierVal : Nat → Nat

def evalFormula (v : Valuation) : Formula → Prop
  | .atom n => v.atomVal n
  | .notF f => ¬ (evalFormula v f)
  | .andF f1 f2 => evalFormula v f1 ∧ evalFormula v f2
  | .orF f1 f2 => evalFormula v f1 ∨ evalFormula v f2
  | .impliesF f1 f2 => evalFormula v f1 → evalFormula v f2
  | .eqVal var val => v.carrierVal var = val
  | .bot => False

variable (Axioms : Formula → Prop) (hypFormula : Nat → Formula)

inductive DerivTree : Formula → List Nat → Prop where
  | axiomLeaf (f : Formula) :
      Axioms f →
      DerivTree f []
  | hypLeaf (h : Nat) :
      DerivTree (hypFormula h) [h]
  | mpStep {f1 f2 : Formula} {s1 s2 : List Nat} :
      DerivTree (.impliesF f1 f2) s1 →
      DerivTree f1 s2 →
      DerivTree f2 (s1 ++ s2)
  | conjIntroStep {f1 f2 : Formula} {s1 s2 : List Nat} :
      DerivTree f1 s1 →
      DerivTree f2 s2 →
      DerivTree (.andF f1 f2) (s1 ++ s2)
  | conjElimLeftStep {f1 f2 : Formula} {s : List Nat} :
      DerivTree (.andF f1 f2) s →
      DerivTree f1 s
  | conjElimRightStep {f1 f2 : Formula} {s : List Nat} :
      DerivTree (.andF f1 f2) s →
      DerivTree f2 s
  | disjIntroLeftStep {f1 f2 : Formula} {s : List Nat} :
      DerivTree f1 s →
      DerivTree (.orF f1 f2) s
  | disjIntroRightStep {f1 f2 : Formula} {s : List Nat} :
      DerivTree f2 s →
      DerivTree (.orF f1 f2) s
  | directContraStep {f : Formula} {s1 s2 : List Nat} :
      DerivTree f s1 →
      DerivTree (.notF f) s2 →
      DerivTree .bot (s1 ++ s2)
  | valContraStep {var val1 val2 : Nat} {s1 s2 : List Nat} :
      DerivTree (.eqVal var val1) s1 →
      DerivTree (.eqVal var val2) s2 →
      val1 ≠ val2 →
      DerivTree .bot (s1 ++ s2)

open DerivTree

theorem axiom_leaf_support_empty (f : Formula) (h_ax : Axioms f) :
    DerivTree Axioms hypFormula f [] :=
  axiomLeaf f h_ax

theorem hyp_leaf_support_singleton (h : Nat) :
    DerivTree Axioms hypFormula (hypFormula h) [h] :=
  hypLeaf h

theorem mp_support_mem_left {f1 f2 : Formula} {s1 s2 : List Nat}
    (dt_imp : DerivTree Axioms hypFormula (.impliesF f1 f2) s1)
    (dt_arg : DerivTree Axioms hypFormula f1 s2)
    {h : Nat} (h_in : h ∈ s1) :
    h ∈ (s1 ++ s2) := by
  exact List.mem_append_left s2 h_in

theorem mp_support_mem_right {f1 f2 : Formula} {s1 s2 : List Nat}
    (dt_imp : DerivTree Axioms hypFormula (.impliesF f1 f2) s1)
    (dt_arg : DerivTree Axioms hypFormula f1 s2)
    {h : Nat} (h_in : h ∈ s2) :
    h ∈ (s1 ++ s2) := by
  exact List.mem_append_right s1 h_in

theorem conj_intro_support_mem {f1 f2 : Formula} {s1 s2 : List Nat}
    (dt1 : DerivTree Axioms hypFormula f1 s1)
    (dt2 : DerivTree Axioms hypFormula f2 s2) {h : Nat} :
    h ∈ (s1 ++ s2) ↔ h ∈ s1 ∨ h ∈ s2 := by
  exact List.mem_append

theorem conj_elim_support_eq {f1 f2 : Formula} {s : List Nat}
    (dt : DerivTree Axioms hypFormula (.andF f1 f2) s) :
    DerivTree Axioms hypFormula f1 s ∧ DerivTree Axioms hypFormula f2 s := by
  exact ⟨conjElimLeftStep dt, conjElimRightStep dt⟩

theorem direct_contradiction_conflict_set {f : Formula} {s1 s2 : List Nat}
    (dt_pos : DerivTree Axioms hypFormula f s1)
    (dt_neg : DerivTree Axioms hypFormula (.notF f) s2) :
    DerivTree Axioms hypFormula .bot (s1 ++ s2) :=
  directContraStep dt_pos dt_neg

theorem valuation_contradiction_conflict_set {var val1 val2 : Nat} {s1 s2 : List Nat}
    (dt1 : DerivTree Axioms hypFormula (.eqVal var val1) s1)
    (dt2 : DerivTree Axioms hypFormula (.eqVal var val2) s2)
    (h_ne : val1 ≠ val2) :
    DerivTree Axioms hypFormula .bot (s1 ++ s2) :=
  valContraStep dt1 dt2 h_ne

def DisjointFrom (s : List Nat) (R : List Nat) : Prop :=
  ∀ h ∈ s, h ∉ R

def IsHittingSet (R : List Nat) (conflicts : List (List Nat)) : Prop :=
  ∀ C ∈ conflicts, ∃ h ∈ C, h ∈ R

theorem hitting_set_invalidates_conflict {R : List Nat} {conflicts : List (List Nat)}
    (h_hit : IsHittingSet R conflicts) {C : List Nat} (h_in : C ∈ conflicts) :
    ¬ (DisjointFrom C R) := by
  intro h_disj
  have ⟨h, h_mem_C, h_mem_R⟩ := h_hit C h_in
  have h_not := h_disj h h_mem_C
  exact h_not h_mem_R

theorem derivation_soundness (v : Valuation)
    (h_axioms : ∀ f, Axioms f → evalFormula v f) :
    ∀ {f : Formula} {s : List Nat},
    DerivTree Axioms hypFormula f s →
    (∀ h ∈ s, evalFormula v (hypFormula h)) →
    evalFormula v f
  | _, _, axiomLeaf f h_ax, _ =>
      h_axioms f h_ax
  | _, _, hypLeaf h, h_supp =>
      h_supp h (List.Mem.head [])
  | _, _, mpStep dt_imp dt_arg, h_supp => by
      have h_s1 : ∀ h ∈ _, evalFormula v (hypFormula h) := fun h hh =>
        h_supp h (List.mem_append_left _ hh)
      have h_s2 : ∀ h ∈ _, evalFormula v (hypFormula h) := fun h hh =>
        h_supp h (List.mem_append_right _ hh)
      have ev_imp := derivation_soundness v h_axioms dt_imp h_s1
      have ev_arg := derivation_soundness v h_axioms dt_arg h_s2
      exact ev_imp ev_arg
  | _, _, conjIntroStep dt1 dt2, h_supp => by
      have h_s1 : ∀ h ∈ _, evalFormula v (hypFormula h) := fun h hh =>
        h_supp h (List.mem_append_left _ hh)
      have h_s2 : ∀ h ∈ _, evalFormula v (hypFormula h) := fun h hh =>
        h_supp h (List.mem_append_right _ hh)
      have ev1 := derivation_soundness v h_axioms dt1 h_s1
      have ev2 := derivation_soundness v h_axioms dt2 h_s2
      exact ⟨ev1, ev2⟩
  | _, _, conjElimLeftStep dt, h_supp => by
      have ev := derivation_soundness v h_axioms dt h_supp
      exact ev.left
  | _, _, conjElimRightStep dt, h_supp => by
      have ev := derivation_soundness v h_axioms dt h_supp
      exact ev.right
  | _, _, disjIntroLeftStep dt, h_supp => by
      have ev := derivation_soundness v h_axioms dt h_supp
      exact Or.inl ev
  | _, _, disjIntroRightStep dt, h_supp => by
      have ev := derivation_soundness v h_axioms dt h_supp
      exact Or.inr ev
  | _, _, directContraStep dt_pos dt_neg, h_supp => by
      have h_s1 : ∀ h ∈ _, evalFormula v (hypFormula h) := fun h hh =>
        h_supp h (List.mem_append_left _ hh)
      have h_s2 : ∀ h ∈ _, evalFormula v (hypFormula h) := fun h hh =>
        h_supp h (List.mem_append_right _ hh)
      have ev_pos := derivation_soundness v h_axioms dt_pos h_s1
      have ev_neg := derivation_soundness v h_axioms dt_neg h_s2
      exact False.elim (ev_neg ev_pos)
  | _, _, valContraStep dt1 dt2 h_ne, h_supp => by
      have h_s1 : ∀ h ∈ _, evalFormula v (hypFormula h) := fun h hh =>
        h_supp h (List.mem_append_left _ hh)
      have h_s2 : ∀ h ∈ _, evalFormula v (hypFormula h) := fun h hh =>
        h_supp h (List.mem_append_right _ hh)
      have ev1 : v.carrierVal _ = _ := derivation_soundness v h_axioms dt1 h_s1
      have ev2 : v.carrierVal _ = _ := derivation_soundness v h_axioms dt2 h_s2
      have eq_vals : _ = _ := Eq.trans (Eq.symm ev1) ev2
      exact False.elim (h_ne eq_vals)

theorem retraction_restores_consistency {conflicts : List (List Nat)}
    {R : List Nat} (h_hit : IsHittingSet R conflicts)
    (h_all_conflicts : ∀ {s : List Nat}, DerivTree Axioms hypFormula .bot s → s ∈ conflicts) :
    ∀ {s : List Nat}, DerivTree Axioms hypFormula .bot s → ¬ (DisjointFrom s R) := by
  intro s dt_bot
  have h_in := h_all_conflicts dt_bot
  exact hitting_set_invalidates_conflict h_hit h_in

theorem no_satisfied_contradiction (v : Valuation)
    (axiomsHold : ∀ f, Axioms f → evalFormula v f) {s : List Nat}
    (derivation : DerivTree Axioms hypFormula .bot s) :
    ¬ (∀ h ∈ s, evalFormula v (hypFormula h)) :=
  fun hs => derivation_soundness Axioms hypFormula v axiomsHold derivation hs

end Reasoning.SupportedDerivations
