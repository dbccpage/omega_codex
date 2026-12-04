/-! Three-valued satisfaction, transport and intervention witnesses.

Adapted from dbccpage/19L57G1 at 217130a61a1c591d42f746f7508ffa27b6f7b03b,
research/x301_formal_semantics/lean/FormalSemantics.lean. -/

namespace Reasoning.ThreeValuedSemantics

set_option linter.unusedVariables false

inductive TruthVal where
  | zero : TruthVal
  | half : TruthVal
  | one : TruthVal
  deriving DecidableEq, Repr

namespace TruthVal

def le : TruthVal → TruthVal → Prop
  | zero, _ => True
  | half, zero => False
  | half, half => True
  | half, one => True
  | one, one => True
  | one, _ => False

instance : LE TruthVal where
  le := TruthVal.le

def leBool : TruthVal → TruthVal → Bool
  | zero, _ => true
  | half, zero => false
  | half, half => true
  | half, one => true
  | one, one => true
  | one, _ => false

instance (a b : TruthVal) : Decidable (a ≤ b) :=
  match a, b with
  | zero, zero => isTrue True.intro
  | zero, half => isTrue True.intro
  | zero, one => isTrue True.intro
  | half, zero => isFalse (by intro h; cases h)
  | half, half => isTrue True.intro
  | half, one => isTrue True.intro
  | one, zero => isFalse (by intro h; cases h)
  | one, half => isFalse (by intro h; cases h)
  | one, one => isTrue True.intro

def meet : TruthVal → TruthVal → TruthVal
  | zero, _ => zero
  | _, zero => zero
  | half, half => half
  | half, one => half
  | one, half => half
  | one, one => one

def join : TruthVal → TruthVal → TruthVal
  | one, _ => one
  | _, one => one
  | half, half => half
  | half, zero => half
  | zero, half => half
  | zero, zero => zero

def imp : TruthVal → TruthVal → TruthVal
  | zero, _ => one
  | half, zero => zero
  | half, half => one
  | half, one => one
  | one, b => b

def neg (a : TruthVal) : TruthVal :=
  imp a zero

end TruthVal

theorem truth_val_le_refl (a : TruthVal) : a ≤ a := by
  cases a <;> decide

theorem truth_val_le_trans {a b c : TruthVal} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> first | contradiction | decide

theorem truth_val_le_antisymm {a b : TruthVal} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem truth_val_meet_comm (a b : TruthVal) : TruthVal.meet a b = TruthVal.meet b a := by
  cases a <;> cases b <;> rfl

theorem truth_val_meet_assoc (a b c : TruthVal) :
    TruthVal.meet (TruthVal.meet a b) c = TruthVal.meet a (TruthVal.meet b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem truth_val_join_comm (a b : TruthVal) : TruthVal.join a b = TruthVal.join b a := by
  cases a <;> cases b <;> rfl

theorem truth_val_join_assoc (a b c : TruthVal) :
    TruthVal.join (TruthVal.join a b) c = TruthVal.join a (TruthVal.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem heyting_imp_self (a : TruthVal) : TruthVal.imp a a = TruthVal.one := by
  cases a <;> rfl

theorem heyting_modus_ponens (a b : TruthVal) : TruthVal.meet a (TruthVal.imp a b) ≤ b := by
  cases a <;> cases b <;> decide

theorem heyting_neg_refusal :
    TruthVal.neg TruthVal.one = TruthVal.zero ∧ TruthVal.neg TruthVal.zero = TruthVal.one := by
  decide

theorem constructive_non_contradiction (a : TruthVal) :
    TruthVal.meet a (TruthVal.neg a) = TruthVal.zero := by
  cases a <;> rfl

theorem constructive_lem_fails :
    ∃ a : TruthVal, TruthVal.join a (TruthVal.neg a) ≠ TruthVal.one :=
  ⟨TruthVal.half, by decide⟩

inductive Term where
  | var : Nat → Term
  | const : Nat → Term
  deriving DecidableEq, Repr

def evalTerm (σ : Nat → Nat) : Term → Nat
  | .var v => σ v
  | .const c => c

inductive Formula where
  | atom : Nat → List Term → Formula
  | ident : Term → Term → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | neg : Formula → Formula
  | bforall : Nat → List Nat → Formula → Formula
  | bexists : Nat → List Nat → Formula → Formula
  deriving DecidableEq, Repr

def formulaSize : Formula → Nat
  | .atom _ _ => 1
  | .ident _ _ => 1
  | .conj f1 f2 => 1 + formulaSize f1 + formulaSize f2
  | .disj f1 f2 => 1 + formulaSize f1 + formulaSize f2
  | .imp f1 f2 => 1 + formulaSize f1 + formulaSize f2
  | .neg f => 1 + formulaSize f
  | .bforall _ _ body => 1 + formulaSize body
  | .bexists _ _ body => 1 + formulaSize body

structure RelModel where
  dataCount : Nat
  relVal : Nat → List Nat → TruthVal

def extendAssign (σ : Nat → Nat) (var : Nat) (val : Nat) : Nat → Nat :=
  fun x => if x = var then val else σ x

def foldMeetDom (f : Nat → TruthVal) : List Nat → TruthVal
  | [] => TruthVal.one
  | d :: ds => TruthVal.meet (f d) (foldMeetDom f ds)

def foldJoinDom (f : Nat → TruthVal) : List Nat → TruthVal
  | [] => TruthVal.zero
  | d :: ds => TruthVal.join (f d) (foldJoinDom f ds)

def evalFormula (M : RelModel) (σ : Nat → Nat) : Formula → TruthVal
  | .atom r args =>
      M.relVal r (args.map (evalTerm σ))
  | .ident t1 t2 =>
      if evalTerm σ t1 = evalTerm σ t2 then TruthVal.one else TruthVal.zero
  | .conj f1 f2 =>
      TruthVal.meet (evalFormula M σ f1) (evalFormula M σ f2)
  | .disj f1 f2 =>
      TruthVal.join (evalFormula M σ f1) (evalFormula M σ f2)
  | .imp f1 f2 =>
      TruthVal.imp (evalFormula M σ f1) (evalFormula M σ f2)
  | .neg f =>
      TruthVal.neg (evalFormula M σ f)
  | .bforall var dom body =>
      foldMeetDom (fun d => evalFormula M (extendAssign σ var d) body) dom
  | .bexists var dom body =>
      foldJoinDom (fun d => evalFormula M (extendAssign σ var d) body) dom

def Satisfies (M : RelModel) (σ : Nat → Nat) (φ : Formula) : Prop :=
  evalFormula M σ φ = TruthVal.one

theorem meet_eq_one_iff (a b : TruthVal) :
    TruthVal.meet a b = TruthVal.one ↔ a = TruthVal.one ∧ b = TruthVal.one := by
  cases a <;> cases b <;> decide

theorem join_eq_one_of_left (a b : TruthVal) (h : a = TruthVal.one) :
    TruthVal.join a b = TruthVal.one := by
  subst h
  cases b <;> rfl

theorem join_eq_one_of_right (a b : TruthVal) (h : b = TruthVal.one) :
    TruthVal.join a b = TruthVal.one := by
  subst h
  cases a <;> rfl

theorem neg_eq_one_iff (a : TruthVal) :
    TruthVal.neg a = TruthVal.one ↔ a = TruthVal.zero := by
  cases a <;> decide

theorem satisfaction_compositional_conj (M : RelModel) (σ : Nat → Nat) (f1 f2 : Formula) :
    Satisfies M σ (.conj f1 f2) ↔ Satisfies M σ f1 ∧ Satisfies M σ f2 := by
  dsimp [Satisfies, evalFormula]
  exact meet_eq_one_iff (evalFormula M σ f1) (evalFormula M σ f2)

theorem satisfaction_compositional_disj (M : RelModel) (σ : Nat → Nat) (f1 f2 : Formula) :
    Satisfies M σ f1 ∨ Satisfies M σ f2 → Satisfies M σ (.disj f1 f2) := by
  intro h
  dsimp [Satisfies, evalFormula]
  cases h with
  | inl h1 => exact join_eq_one_of_left _ _ h1
  | inr h2 => exact join_eq_one_of_right _ _ h2

theorem satisfaction_compositional_neg (M : RelModel) (σ : Nat → Nat) (f : Formula) :
    Satisfies M σ (.neg f) ↔ evalFormula M σ f = TruthVal.zero := by
  dsimp [Satisfies, evalFormula]
  exact neg_eq_one_iff (evalFormula M σ f)

theorem satisfaction_modus_ponens (M : RelModel) (σ : Nat → Nat) (f1 f2 : Formula) :
    Satisfies M σ (.imp f1 f2) → Satisfies M σ f1 → Satisfies M σ f2 := by
  intro h_imp h_prem
  dsimp [Satisfies, evalFormula] at *
  rw [h_prem] at h_imp
  dsimp [TruthVal.imp] at h_imp
  exact h_imp

theorem satisfaction_refuses_contradiction (M : RelModel) (σ : Nat → Nat) (f : Formula) :
    ¬ Satisfies M σ (.conj f (.neg f)) := by
  intro h
  rw [satisfaction_compositional_conj] at h
  have h_val := h.1
  have h_neg := h.2
  rw [satisfaction_compositional_neg] at h_neg
  dsimp [Satisfies] at h_val
  rw [h_neg] at h_val
  contradiction

structure Iso (M N : RelModel) where
  f_data : Nat → Nat
  g_data : Nat → Nat
  f_rel : Nat → Nat
  g_rel : Nat → Nat
  h_data_left : ∀ x, g_data (f_data x) = x
  h_data_right : ∀ y, f_data (g_data y) = y
  h_rel_left : ∀ r, g_rel (f_rel r) = r
  h_rel_right : ∀ r, f_rel (g_rel r) = r
  rel_compat : ∀ r args, N.relVal (f_rel r) (args.map f_data) = M.relVal r args

theorem iso_data_inj (τ : Iso M N) {x y : Nat} (h : τ.f_data x = τ.f_data y) : x = y := by
  have h_left := congrArg τ.g_data h
  rw [τ.h_data_left, τ.h_data_left] at h_left
  exact h_left

def renameTerm (f_data : Nat → Nat) : Term → Term
  | .var v => .var v
  | .const c => .const (f_data c)

def transportAssign (τ : Iso M N) (σ : Nat → Nat) : Nat → Nat :=
  fun v => τ.f_data (σ v)

theorem translation_commutes_term (τ : Iso M N) (σ : Nat → Nat) (t : Term) :
    evalTerm (transportAssign τ σ) (renameTerm τ.f_data t) = τ.f_data (evalTerm σ t) := by
  cases t with
  | var v => rfl
  | const c => rfl

def renameFormula (τ : Iso M N) : Formula → Formula
  | .atom r args =>
      .atom (τ.f_rel r) (args.map (renameTerm τ.f_data))
  | .ident t1 t2 =>
      .ident (renameTerm τ.f_data t1) (renameTerm τ.f_data t2)
  | .conj f1 f2 =>
      .conj (renameFormula τ f1) (renameFormula τ f2)
  | .disj f1 f2 =>
      .disj (renameFormula τ f1) (renameFormula τ f2)
  | .imp f1 f2 =>
      .imp (renameFormula τ f1) (renameFormula τ f2)
  | .neg f =>
      .neg (renameFormula τ f)
  | .bforall var dom body =>
      .bforall var (dom.map τ.f_data) (renameFormula τ body)
  | .bexists var dom body =>
      .bexists var (dom.map τ.f_data) (renameFormula τ body)

theorem extendAssign_comm_transport (τ : Iso M N) (σ : Nat → Nat) (var val : Nat) :
    extendAssign (transportAssign τ σ) var (τ.f_data val) =
    transportAssign τ (extendAssign σ var val) := by
  funext x
  dsimp [extendAssign, transportAssign]
  by_cases h : x = var
  · subst h
    simp
  · simp [h]

theorem foldMeetDom_comm_transport (τ : Iso M N) (σ : Nat → Nat) (var : Nat) (body : Formula)
    (ih : ∀ σ', evalFormula N (transportAssign τ σ') (renameFormula τ body) = evalFormula M σ' body) :
    ∀ dom, foldMeetDom (fun d' => evalFormula N (extendAssign (transportAssign τ σ) var d') (renameFormula τ body)) (dom.map τ.f_data) =
           foldMeetDom (fun d => evalFormula M (extendAssign σ var d) body) dom
  | [] => rfl
  | d :: ds => by
      dsimp [foldMeetDom, List.map]
      rw [extendAssign_comm_transport]
      rw [ih (extendAssign σ var d)]
      have ih_ds := foldMeetDom_comm_transport τ σ var body ih ds
      rw [ih_ds]

theorem foldJoinDom_comm_transport (τ : Iso M N) (σ : Nat → Nat) (var : Nat) (body : Formula)
    (ih : ∀ σ', evalFormula N (transportAssign τ σ') (renameFormula τ body) = evalFormula M σ' body) :
    ∀ dom, foldJoinDom (fun d' => evalFormula N (extendAssign (transportAssign τ σ) var d') (renameFormula τ body)) (dom.map τ.f_data) =
           foldJoinDom (fun d => evalFormula M (extendAssign σ var d) body) dom
  | [] => rfl
  | d :: ds => by
      dsimp [foldJoinDom, List.map]
      rw [extendAssign_comm_transport]
      rw [ih (extendAssign σ var d)]
      have ih_ds := foldJoinDom_comm_transport τ σ var body ih ds
      rw [ih_ds]

theorem translation_commutes_formula (τ : Iso M N) (σ : Nat → Nat) (φ : Formula) :
    evalFormula N (transportAssign τ σ) (renameFormula τ φ) = evalFormula M σ φ := by
  induction φ generalizing σ with
  | atom r args =>
      dsimp [evalFormula, renameFormula]
      have h_comp : (evalTerm (transportAssign τ σ) ∘ renameTerm τ.f_data) = (τ.f_data ∘ evalTerm σ) := by
        funext t
        exact translation_commutes_term τ σ t
      have h_map : (args.map (renameTerm τ.f_data)).map (evalTerm (transportAssign τ σ)) =
                   (args.map (evalTerm σ)).map τ.f_data := by
        simp only [List.map_map, h_comp]
      rw [h_map]
      exact τ.rel_compat r (args.map (evalTerm σ))
  | ident t1 t2 =>
      dsimp [evalFormula, renameFormula]
      rw [translation_commutes_term τ σ t1, translation_commutes_term τ σ t2]
      by_cases h : evalTerm σ t1 = evalTerm σ t2
      · rw [if_pos h]
        have h_f : τ.f_data (evalTerm σ t1) = τ.f_data (evalTerm σ t2) := by rw [h]
        rw [if_pos h_f]
      · rw [if_neg h]
        have h_neq : τ.f_data (evalTerm σ t1) ≠ τ.f_data (evalTerm σ t2) := by
          intro h_eq
          exact h (iso_data_inj τ h_eq)
        rw [if_neg h_neq]
  | conj f1 f2 ih1 ih2 =>
      dsimp [evalFormula, renameFormula]
      rw [ih1, ih2]
  | disj f1 f2 ih1 ih2 =>
      dsimp [evalFormula, renameFormula]
      rw [ih1, ih2]
  | imp f1 f2 ih1 ih2 =>
      dsimp [evalFormula, renameFormula]
      rw [ih1, ih2]
  | neg f ih =>
      dsimp [evalFormula, renameFormula]
      rw [ih]
  | bforall var dom body ih =>
      dsimp [evalFormula, renameFormula]
      exact foldMeetDom_comm_transport τ σ var body ih dom
  | bexists var dom body ih =>
      dsimp [evalFormula, renameFormula]
      exact foldJoinDom_comm_transport τ σ var body ih dom

theorem translation_commutes_satisfaction (τ : Iso M N) (σ : Nat → Nat) (φ : Formula) :
    Satisfies M σ φ ↔ Satisfies N (transportAssign τ σ) (renameFormula τ φ) := by
  dsimp [Satisfies]
  rw [translation_commutes_formula]

inductive AtomicIntervention where
  | setRel (r : Nat) (args : List Nat) (v : TruthVal)
  | addData (count : Nat)
  deriving DecidableEq, Repr

def applyAtomic (op : AtomicIntervention) (M : RelModel) : RelModel :=
  match op with
  | .setRel r args v =>
      { M with
        relVal := fun r' args' =>
          if r' = r ∧ args' = args then v else M.relVal r' args' }
  | .addData c =>
      { M with dataCount := M.dataCount + c }

def InterventionSeq := List AtomicIntervention

def applySeq (ops : InterventionSeq) (M : RelModel) : RelModel :=
  ops.foldl (fun m op => applyAtomic op m) M

theorem intervention_apply_empty (M : RelModel) : applySeq [] M = M := rfl

def Discriminates (I : InterventionSeq) (M : RelModel) (σ : Nat → Nat) (φ : Formula) : Prop :=
  evalFormula (applySeq I M) σ φ ≠ evalFormula M σ φ

def HasEmpiricalReferenceAt (admissible : List InterventionSeq) (M : RelModel)
    (σ : Nat → Nat) (φ : Formula) : Prop :=
  ∃ I ∈ admissible, Discriminates I M σ φ

theorem intervention_discriminates_reference (admissible : List InterventionSeq)
    (M : RelModel) (σ : Nat → Nat) (φ : Formula) (I : InterventionSeq)
    (h_mem : I ∈ admissible) (h_disc : Discriminates I M σ φ) :
    HasEmpiricalReferenceAt admissible M σ φ :=
  ⟨I, h_mem, h_disc⟩

theorem empty_intervention_cannot_discriminate (M : RelModel) (σ : Nat → Nat) (φ : Formula) :
    ¬ Discriminates [] M σ φ := by
  intro h
  dsimp [Discriminates, applySeq] at h
  contradiction

end Reasoning.ThreeValuedSemantics
