import EnvironmentSemantics
import TargetEnvironment

namespace Owe200.CoreModel.Source

open Lean Lean4Lean Owe200.CorrectedHost Owe200.DeclarationBridge

abbrev Locals := List (FVarId × VExpr)

/-- Bound indices address the syntax binders. Free variables address the
    checked telescope, which can also contain local definitions. -/
def lowerIn (ps : List Name) (locals : Locals) (depth : Nat) : Expr → Option VExpr
  | .bvar i => if i < depth then some (.bvar i) else none
  | .fvar id => return (← locals.lookup id).liftN depth
  | .sort l => return .sort (← VLevel.ofLevel ps l)
  | .const c ls => return .const c (← ls.mapM (VLevel.ofLevel ps))
  | .app f a => return .app (← lowerIn ps locals depth f) (← lowerIn ps locals depth a)
  | .lam _ A b _ => return .lam (← lowerIn ps locals depth A) (← lowerIn ps locals (depth+1) b)
  | .forallE _ A B _ => return .forallE (← lowerIn ps locals depth A) (← lowerIn ps locals (depth+1) B)
  | .letE _ A v b _ => return .app (.lam (← lowerIn ps locals depth A)
      (← lowerIn ps locals (depth+1) b)) (← lowerIn ps locals depth v)
  | .mdata _ t => lowerIn ps locals depth t
  | _ => none

private def betaType (E : VEnv) (U : Nat) (Γ : List VExpr) (t s : VExpr) :
    Option {l : VLevel // E.IsDefEq U Γ t s (.sort l)} := do
  match redex : t with
  | .app (.lam dom body) arg =>
    let ⟨.sort l, hb⟩ ← infer E U (dom :: Γ) body | none
    let ⟨found, ha⟩ ← infer E U Γ arg
    if eq : found = dom ∧ body.inst arg = s then
      return ⟨l, redex.symm ▸ eq.2 ▸ VEnv.IsDefEq.beta hb (eq.1 ▸ ha)⟩
    else none
  | _ => none

private def checkAt (E : VEnv) (U : Nat) (Γ : List VExpr) (t A : VExpr) :
    Option (PLift (E.HasType U Γ t A)) := do
  let ⟨found, proof⟩ ← infer E U Γ t
  if eq : found = A then return ⟨eq ▸ proof⟩
  if let some cv := betaType E U Γ found A then return ⟨.defeqDF cv.property proof⟩
  let cv ← betaType E U Γ A found
  return ⟨.defeqDF cv.property.symm proof⟩

structure Scope (E : VEnv) (U : Nat) where
  locals : Locals
  types : List VExpr
  checked : OnCtx types (E.IsType U)

private def addBinding (E : VEnv) (ps : List Name) (sc : Scope E ps.length) (b : Binding) :
    Option (Scope E ps.length) := do
  guard ((sc.locals.lookup b.id).isNone)
  let A ← lowerIn ps sc.locals 0 b.type
  let ⟨.sort l, typed⟩ ← infer E ps.length sc.types A | none
  match b.value with
  | some v =>
    let val ← lowerIn ps sc.locals 0 v
    let _ ← checkAt E ps.length sc.types val A
    return ⟨(b.id, val) :: sc.locals, sc.types, sc.checked⟩
  | none =>
    let older := sc.locals.map fun (id, t) => (id, t.lift)
    return ⟨(b.id, .bvar 0) :: older, A :: sc.types, ⟨sc.checked, l, typed⟩⟩

structure Definitions (E : VEnv) where
  base : VEnv
  source : List Declaration
  checked : Stream base source E

def Definitions.ofBuild {E F ds} (built : build E ds = some F) : Definitions F :=
  ⟨E, ds, certified_stream built⟩

inductive Rule where
  | refl | beta | eta | proofIrrel
  | delta (index : Nat)
  | app (fn arg : Rule)

private def one {E : VEnv} (defs : Definitions E) (U : Nat) (Γ : List VExpr) :
    Rule → (t s A : VExpr) → Option (PLift (E.IsDefEq U Γ t s A))
  | .refl, t, s, A => do
    if eq : t = s then
      let ht ← checkAt E U Γ t A
      return ⟨eq ▸ ht.down⟩
    else none
  | .beta, .app (.lam dom b) a, s, A => do
    let ⟨B, hb⟩ ← infer E U (dom :: Γ) b
    let ha ← checkAt E U Γ a dom
    if eq : b.inst a = s ∧ B.inst a = A then
      return ⟨eq.2 ▸ eq.1 ▸ VEnv.IsDefEq.beta hb ha.down⟩
    else none
  | .eta, t, s, A => do
    let ⟨.forallE dom B, hs⟩ ← infer E U Γ s | none
    if eq : VExpr.lam dom (.app s.lift (.bvar 0)) = t ∧ VExpr.forallE dom B = A then
      return ⟨eq.2 ▸ eq.1 ▸ VEnv.IsDefEq.eta hs⟩
    else none
  | .proofIrrel, t, s, A => do
    let prop ← checkAt E U Γ A (.sort .zero)
    let ht ← checkAt E U Γ t A
    let hs ← checkAt E U Γ s A
    return ⟨.proofIrrel prop.down ht.down hs.down⟩
  | .delta i, .const n ls, s, A => do
    if pos : i < defs.source.length then
      let d := defs.source[i]
      match parsed : read d with
      | none => none
      | some e =>
        if ok : e.mode = .definition ∧ e.val.name = n ∧ (∀ l ∈ ls, l.WF U) ∧
            ls.length = e.val.uvars ∧ e.val.value.instL ls = s ∧ e.val.type.instL ls = A then
          let ⟨mode, name, scope, arity, value, type⟩ := ok
          let eq := defs.checked.unfolds (List.getElem_mem pos) parsed mode U Γ ls scope arity
          return ⟨type ▸ value ▸ name ▸ eq⟩
        else none
    else none
  | .app fn arg, .app f a, .app g b, A => do
    let ⟨.forallE dom cod, _⟩ ← infer E U Γ f | none
    let hf ← one defs U Γ fn f g (.forallE dom cod)
    let ha ← one defs U Γ arg a b dom
    if eq : cod.inst a = A then return ⟨eq ▸ VEnv.IsDefEq.appDF hf.down ha.down⟩ else none
  | _, _, _, _ => none

inductive Direction where | forward | backward

structure Step (T : Type) where
  rule : Rule
  direction : Direction
  next : T

private def chain {E : VEnv} (defs : Definitions E) (U : Nat) (Γ : List VExpr) (t s A : VExpr) :
    List (Step VExpr) → Option (PLift (E.IsDefEq U Γ t s A))
  | [] => one defs U Γ .refl t s A
  | step :: rest => do
    let first : PLift (E.IsDefEq U Γ t step.next A) ← match step.direction with
      | .forward => one defs U Γ step.rule t step.next A
      | .backward => do
        let rev ← one defs U Γ step.rule step.next t A
        pure ⟨rev.down.symm⟩
    let tail ← chain defs U Γ step.next s A rest
    return ⟨.trans first.down tail.down⟩

structure Reading where
  context : List VExpr
  lhs : VExpr
  rhs : VExpr
  type : VExpr

private structure Evidence (E : VEnv) (U : Nat) extends Reading where
  wf : OnCtx context (E.IsType U)
  equality : E.IsDefEq U context lhs rhs type

private def derive {E : VEnv} (defs : Definitions E) (ps : List Name) (bs : List Binding) (t s A : Expr)
    (steps : List (Step Expr)) : Option (Evidence E ps.length) := do
  guard ps.Nodup
  let sc ← bs.foldlM (addBinding E ps) ⟨[], [], trivial⟩
  let lower := lowerIn ps sc.locals 0
  let lhs ← lower t
  let rhs ← lower s
  let type ← lower A
  let path ← steps.mapM fun x => do return (⟨x.rule, x.direction, ← lower x.next⟩ : Step VExpr)
  let proof ← chain defs ps.length sc.types lhs rhs type path
  return ⟨⟨sc.types, lhs, rhs, type⟩, sc.checked, proof.down⟩

def certificate {E : VEnv} (defs : Definitions E) (ps : List Name) (bs : List Binding) (t s A : Expr)
    (steps : List (Step Expr)) : Option Reading :=
  (derive defs ps bs t s A steps).map Evidence.toReading

theorem certificate_judgment {E ps bs t s A steps q} {defs : Definitions E} (ok : certificate defs ps bs t s A steps = some q) :
    OnCtx q.context (E.IsType ps.length) ∧ E.IsDefEq ps.length q.context q.lhs q.rhs q.type := by
  obtain ⟨ev, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨ev.wf, ev.equality⟩

/-- The same valuation extends across the declarations for every subsequently
    certified source conversion, every level assignment and every valuation. -/
theorem source_sound {D : Type u} {M : Operations D} {C : Symbols D} {E F ds}
    (laws : Laws M) (ord : VEnv.Ordered E) (ok : Satisfies M C E) (built : build E ds = some F) :
    ∃ C', Agrees E C C' ∧ ∀ {ps bs t s A steps q}, certificate (Definitions.ofBuild built) ps bs t s A steps = some q →
      ∀ (vs : List Nat) (ρ : Values D), Fits M C' vs q.context ρ → Valid M C' vs ρ q.lhs q.rhs q.type := by
  obtain ⟨C', agree, allEq⟩ := certified_stream_sound laws ord ok built
  refine ⟨C', agree, fun cert => ?_⟩
  have ⟨wf, judgment⟩ := certificate_judgment cert
  exact allEq wf judgment

#print axioms certificate_judgment
#print axioms source_sound

end Owe200.CoreModel.Source
