import ForkEliminators
import ForkVerdicts

namespace Owe200.ForkSets.Logic

open Lean Lean4Lean ConLeche Owe200.CoreModel Owe200.DeclarationBridge

section
variable (p q : Prop) (m : p ∨ q → Prop)

theorem onLeft (f : ∀ h : p, m (Or.inl h)) (g : ∀ h : q, m (Or.inr h)) (h : p) : m (Or.inl h) :=
  @Or.rec p q m f g (Or.inl h)
theorem onRight (f : ∀ h : p, m (Or.inl h)) (g : ∀ h : q, m (Or.inr h)) (h : q) : m (Or.inr h) :=
  @Or.rec p q m f g (Or.inr h)
theorem leftBranch (f : ∀ h : p, m (Or.inl h)) (_g : ∀ h : q, m (Or.inr h)) (h : p) : m (Or.inl h) := f h
theorem rightBranch (_f : ∀ h : p, m (Or.inl h)) (g : ∀ h : q, m (Or.inr h)) (h : q) : m (Or.inr h) := g h
end

elab "forkIota%" l:ident r:ident : term => do
  let .thmInfo left ← getConstInfo (← Elab.realizeGlobalConstNoOverloadWithInfo l) | throwError "Expected a theorem endpoint"
  let .thmInfo right ← getConstInfo (← Elab.realizeGlobalConstNoOverloadWithInfo r) | throwError "Expected a theorem endpoint"
  unless left.levelParams.isEmpty && right.levelParams.isEmpty && left.type == right.type do
    throwError "The two endpoints must have the same closed type"
  let some lhs := lower [] left.value | throwError "Cannot translate the constructor redex"
  let some rhs := lower [] right.value | throwError "Cannot translate the branch"
  let some type := lower [] left.type | throwError "Cannot translate the result type"
  return toExpr (⟨0, lhs, rhs, type⟩ : VDefEq)

def computation : Bool → VDefEq
  | false => forkIota% onLeft leftBranch
  | true => forkIota% onRight rightBranch

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def recBasis := (withOr.addDefEq (computation false)).addDefEq (computation true)

theorem computation_typed (b : Bool) : (computation b).WF withOr ∧
    withOr.HasType (computation b).uvars [] (computation b).type (.sort .zero) := by
  cases b <;> exact ⟨⟨inferred_hasType rfl, inferred_hasType rfl⟩, inferred_hasType rfl⟩

/-- Open the common telescope in the reified native rule. Each de Bruijn
    domain is stored over the older entries, in reference context order. -/
private def openRule (ctx : List VExpr) : VExpr → VExpr → VExpr → List VExpr × VDefEq
  | .lam A l, .lam _ r, .forallE _ T => openRule (A :: ctx) l r T
  | l, r, T => (ctx, ⟨0, l, r, T⟩)

def openIota (b : Bool) : List VExpr × VDefEq :=
  let d := computation b
  openRule [] d.lhs d.rhs d.type

theorem open_iota (b : Bool) : let (Δ, d) := openIota b
    Δ.length = 6 ∧ withOr.IsDefEq 0 Δ d.lhs d.rhs d.type := by
  cases b <;> exact ⟨rfl, .proofIrrel (inferred_hasType rfl) (inferred_hasType rfl) (inferred_hasType rfl)⟩

/-- At the translated rule, the two endpoints remain equal for every
    pair of definitionally equal argument spines in any ordered extension. -/
theorem substituted_iota (b : Bool) {F : VEnv} (ord : F.Ordered) (included : withOr ≤ F)
    {U Γ σ τ} (wf : OnCtx Γ (F.IsType U))
    (args : VEnv.Ctx.SubstEq F U Γ σ τ ((openIota b).1.map (VExpr.instL []))) :
    let d := (openIota b).2
    F.IsDefEq U Γ ((d.lhs.instL []).subst σ) ((d.rhs.instL []).subst τ) ((d.type.instL []).subst σ) := by
  have h := (open_iota b).2
  exact ((h.instL (ls := []) (by simp)).mono included).substDF ord args.wf wf args

theorem recBasis_ordered : recBasis.Ordered := by
  have second := (computation_typed true).1
  exact .defeq (.defeq or_ordered (computation_typed false).1)
    ⟨second.1.mono VEnv.addDefEq_le, second.2.mono VEnv.addDefEq_le⟩

universe u
variable {V : Type u} [SetTheory V]

/-- A typed equation between proofs of the same closed proposition is
    realized at every universe assignment by fork proof irrelevance. -/
private theorem proof_equation {E : VEnv} {C : Symbols (Value V)} {d : VDefEq}
    (ord : E.Ordered) (model : Satisfies operations C E) (typed : d.WF E)
    (prop : E.HasType d.uvars [] d.type (.sort .zero)) (vs : List Nat) :
    eval operations C vs (fun _ => sort 0) d.lhs = eval operations C vs (fun _ => sort 0) d.rhs :=
  irrelevant (ForkSets.typing_sound (Γ := []) ord model trivial prop vs trivial)
    (ForkSets.typing_sound (Γ := []) ord model trivial typed.1 vs trivial)
    (ForkSets.typing_sound (Γ := []) ord model trivial typed.2 vs trivial)

theorem recBasis_meaning (V : Type u) [SetTheory V] : Satisfies operations (symbols V) recBasis := by
  have model := or_meaning V
  refine ⟨model.header, ?_⟩
  intro d included vs size
  rcases included with rfl | rfl | prev
  · exact proof_equation or_ordered model (computation_typed true).1 (computation_typed true).2 vs
  · exact proof_equation or_ordered model (computation_typed false).1 (computation_typed false).2 vs
  · exact model.equation prev vs size

def replayed := (build recBasis definitions).getD .empty
theorem replayed_definitions : build recBasis definitions = some replayed := rfl
theorem replayed_ordered : replayed.Ordered := (certified_stream replayed_definitions).ordered recBasis_ordered

theorem replayed_meaning (V : Type u) [SetTheory V] {F ds} (s : Stream replayed ds F) :
    ∃ C : Symbols (Value V), Satisfies operations C F ∧ C ``False [] = bottom ∧ C ``Or [] = disjunction := by
  have built := certified_stream replayed_definitions
  obtain ⟨C, baseModel, old⟩ := ForkSets.stream_meaning recBasis_ordered (recBasis_meaning V) built
  obtain ⟨C', finalModel, keep⟩ := ForkSets.stream_meaning replayed_ordered baseModel s
  have conserved (n : Name) (hn : recBasis.contains n) : C' n [] = symbols V n [] := by
    obtain ⟨ci, found⟩ := hn
    exact (keep n ⟨ci, built.extends.constants found⟩ []).trans (old n ⟨ci,found⟩ [])
  exact ⟨C', finalModel, conserved ``False ⟨_, rfl⟩, conserved ``Or ⟨_, rfl⟩⟩

theorem replayed_not : replayed.defeqs (equation ``Not vexpr(fun p : Prop => p → False) vexpr(Prop → Prop)) :=
  Or.inr (Or.inr (Or.inl rfl))

theorem replayed_formula (weak : Bool) :
    replayed.defeqs (equation (name weak) (.forallE (.sort .zero) (instanceBody weak)) (.sort .zero)) := by
  cases weak
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

/-- The explicit stream has both generated recursors, both constructor
    equations and the three source definitions. Every safe ordinary
    extension retains the two separating verdicts. -/
theorem no_proof_with_recursors (V : Type u) [SetTheory V] {F ds}
    (s : Stream replayed ds F) (weak : Bool) (U : Nat) :
    ¬ ∃ t, F.HasType U [] t (.const (name weak) []) := by
  obtain ⟨C, model, bot, disj⟩ := replayed_meaning V s
  exact no_proof_of_equations (s.ordered replayed_ordered) model bot disj weak U
    (s.extends.defeqs replayed_not) (s.extends.defeqs (replayed_formula weak))

#print axioms computation_typed
#print axioms open_iota
#print axioms substituted_iota
#print axioms recBasis_ordered
#print axioms recBasis_meaning
#print axioms replayed_definitions
#print axioms no_proof_with_recursors

end Owe200.ForkSets.Logic
