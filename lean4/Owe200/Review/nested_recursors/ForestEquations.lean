import DefinedForest

namespace Owe200.NestedRules.DefinedForest
open Lean4Lean Owe200.ConstructorRules Owe200.ConstructorRules.Examples Owe200.DeclarationBridge
open Owe200.ForkSets Owe200.ForkSets.Primitives Owe200.CoreModel

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Each step carries its reference proof. An unsuccessful comparison of
    endpoints or assigned types yields no certificate. -/
private structure Step (Γ : List VExpr) where
  left : VExpr
  right : VExpr
  type : VExpr
  proof : defined.IsDefEq 2 Γ left right type

private def self (Γ : List VExpr) (x : VExpr) : Option (Step Γ) := do
  let ⟨A,h⟩ ← infer defined 2 Γ x
  return ⟨x,x,A,h⟩

private def Step.reverse {Γ} (s : Step Γ) : Step Γ := ⟨s.right,s.left,s.type,s.proof.symm⟩

private def Step.thenStep {Γ} (a b : Step Γ) : Option (Step Γ) :=
  if same : b.left = a.right ∧ b.type = a.type then
    some ⟨a.left,b.right,a.type,a.proof.trans (same.1 ▸ same.2 ▸ b.proof)⟩
  else none

private def Step.ap {Γ} (f x : Step Γ) : Option (Step Γ) := do
  match form : f.type with
  | .forallE A B =>
    if arg : x.type = A then
      let hf : defined.IsDefEq 2 Γ f.left f.right (.forallE A B) := form ▸ f.proof
      return ⟨.app f.left x.left,.app f.right x.right,B.inst x.left,hf.appDF (arg ▸ x.proof)⟩
    else none
  | _ => none

/-- Reduce one head beta redex or unfold the one defined auxiliary. -/
private def head (Γ : List VExpr) : VExpr → Option (Step Γ)
  | .const n ls => do
    if h : n = auxiliary.val.name ∧ (∀ l ∈ ls, l.WF 2) ∧ ls.length = auxiliary.val.uvars then
      let delta := definition_delta (e := auxiliary) rfl added 2 Γ ls h.2.1 h.2.2
      return ⟨.const n ls,auxiliary.val.value.instL ls,auxiliary.val.type.instL ls,h.1.symm ▸ delta⟩
    else none
  | .app f x => do
    match f with
    | .lam A b =>
      let ⟨B,hb⟩ ← infer defined 2 (A::Γ) b
      let ⟨T,hx⟩ ← infer defined 2 Γ x
      if ht : T = A then
        return ⟨.app (.lam A b) x,b.inst x,B.inst x,.beta hb (ht ▸ hx)⟩
      else none
    | _ => (← head Γ f).ap (← self Γ x)
  | _ => none

private def reduce (Γ : List VExpr) (t : VExpr) (fuel : Nat) : Option (Step Γ) := do
  advance fuel (← self Γ t)
where
  advance : Nat → Step Γ → Option (Step Γ)
    | 0, current => some current
    | n+1, current => do
      let some next := head Γ current.right | return current
      advance n (← current.thenStep next)

private def listStep {Γ} (k : Lists.Computation) (args : List VExpr) : Option (Step Γ) := do
  have found : Lists.library.defeqs k.rule := by
    cases k with
    | nil => exact Or.inr (Or.inl rfl)
    | cons => exact Or.inl rfl
  let d := k.rule
  let vs := [VLevel.param 0,.param 1]
  have arity : vs.length = d.uvars := by cases k <;> rfl
  have raw := VEnv.IsDefEq.extra (env := defined) (uvars := 2) (Γ := Γ) (ls := vs)
    (lists_included.defeqs found) (by decide) arity
  let start : Step Γ := ⟨d.lhs.instL vs,d.rhs.instL vs,d.type.instL vs,raw⟩
  args.foldlM (fun fn x => do fn.ap (← self Γ x)) start

def forestRow : Lists.Computation → Row | .nil => .nil | .cons => .cons

/-- Unfold the native-shaped redex. Apply the existing closed list equation
    to its actual parameters and fields. Normalize its two sides by typed
    beta, and unfold the recursive auxiliary call in the cons branch. -/
private def certify (k : Lists.Computation) :
    Option (PLift (let s := schema (forestRow k)
      defined.IsDefEq 2 s.context s.redex (unlam s.context.length s.branch) s.result)) := do
  let s := schema (forestRow k)
  let Γ := s.context
  let rhs := unlam Γ.length s.branch
  let fuel := Γ.length + 3
  let unfolded ← reduce Γ s.redex fuel
  let .app (.app (.app (.app (.app (.const ``List.rec _) A) m) z) minor) major := unfolded.right | none
  let fields ← match k, major with
    | .nil, .app (.const ``List.nil _) _ => some []
    | .cons, .app (.app (.app (.const ``List.cons _) _) h) t => some [h,t]
    | _, _ => none
  let listEq ← listStep (Γ := Γ) k ([A,m,z,minor] ++ fields)
  let left ← reduce Γ listEq.left fuel
  let right ← reduce Γ listEq.right fuel
  let fromBranch ← match k, rhs with
    | .nil, _ => self Γ rhs
    | .cons, .app f tail => do (← self Γ f).ap (← reduce Γ tail fuel)
    | _, _ => none
  let path ← unfolded.thenStep left.reverse
  let path ← path.thenStep listEq
  let path ← path.thenStep right
  let path ← path.thenStep fromBranch.reverse
  if eq : path.left = s.redex ∧ path.right = rhs ∧ path.type = s.result then
    return ⟨by
      have done := path.proof
      rw [eq.1,eq.2.1,eq.2.2] at done
      exact done⟩
  else none

theorem open_aux (k : Lists.Computation) : let s := schema (forestRow k)
    defined.IsDefEq 2 s.context s.redex (unlam s.context.length s.branch) s.result := by
  have ok : (certify k).isSome := by cases k <;> rfl
  exact ((certify k).get ok).down

private theorem closeEq {E : VEnv} {U} (Γ : List VExpr) {x y T : VExpr}
    (wf : OnCtx Γ (E.IsType U)) (h : E.IsDefEq U Γ x y T) :
    E.IsDefEq U [] (Γ.foldl (fun b A => .lam A b) x) (Γ.foldl (fun b A => .lam A b) y)
      (Γ.foldl (fun b A => .forallE A b) T) := by
  induction Γ generalizing x y T with
  | nil => exact h
  | cons A Γ ih =>
    obtain ⟨_,hA⟩ := wf.2
    exact ih wf.1 (.lamDF hA h)

theorem closed_aux (k : Lists.Computation) : let d := (schema (forestRow k)).equation
    defined.IsDefEq d.uvars [] d.lhs d.rhs d.type := by
  let s := schema (forestRow k)
  have formed : defined.HasType 2 [] s.equation.lhs s.equation.type := by cases k <;> exact inferred_hasType rfl
  have tel := (telescope_formed ordered (Γ := []) trivial (formed.isType ordered trivial) s.context.length).1
  have wf : OnCtx s.context (defined.IsType 2) := by cases k <;> exact tel
  have h := closeEq s.context wf (open_aux k)
  cases k <;> exact h

/-- In every realization of the four prior headers, the very two closed
    equations read from the native rule table have equal, well-typed values. -/
theorem valid_aux {V : Type u} [ConLeche.SetTheory V] {C : Symbols (Value V)}
    (model : Satisfies operations C prior) (k : Lists.Computation) (vs : List Nat) :
    let d := (schema (forestRow k)).equation
    Valid operations (addSymbol operations C auxiliary) vs (fun _ => operations.sort 0) d.lhs d.rhs d.type :=
  ForkSets.typed_equality_sound ordered (realization model).1 (Γ := []) trivial (closed_aux k) vs trivial

/-- Semantic equality for one closed row at all its universe assignments. -/
def Holds {V : Type u} [ConLeche.SetTheory V] (C : Symbols (Value V)) (r : Row) : Prop :=
  let d := (schema r).equation
  ∀ vs : List Nat, vs.length = d.uvars →
    eval operations C vs (fun _ => operations.sort 0) d.lhs =
    eval operations C vs (fun _ => operations.sort 0) d.rhs

/-- For the defined auxiliary, exactly two equations remain to realize once
    the four preceding headers have meanings. Both list rows follow. -/
theorem remaining {V : Type u} [ConLeche.SetTheory V] {C : Symbols (Value V)}
    (model : Satisfies operations C prior) :
    let D := addSymbol operations C auxiliary
    Satisfies operations D library ↔ Holds D .leaf ∧ Holds D .grove := by
  let D := addSymbol operations C auxiliary
  change Satisfies operations D library ↔ _
  constructor
  · intro all
    exact ⟨all.equation (license .leaf).entry,all.equation (license .grove).entry⟩
  · rintro ⟨leaf,grove⟩
    have base := (realization model).1
    refine ⟨fun found vs size => base.header found vs size,?_⟩
    intro d found vs size
    change _ ∨ _ ∨ _ ∨ _ ∨ signature.defeqs d at found
    rcases found with rfl | rfl | rfl | rfl | old
    · exact (valid_aux model .cons vs).1
    · exact (valid_aux model .nil vs).1
    · exact grove vs size
    · exact leaf vs size
    · exact base.equation (Or.inr old) vs size

#print axioms remaining

#print axioms open_aux
#print axioms closed_aux
#print axioms valid_aux

end Owe200.NestedRules.DefinedForest
