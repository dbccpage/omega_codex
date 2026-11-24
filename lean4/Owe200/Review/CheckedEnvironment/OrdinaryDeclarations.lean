import Lean4Lean.Theory.VDecl
import Lean4Lean.Theory.Typing.Lemmas

namespace Owe200.DeclarationBridge

open Lean Lean4Lean

/-- Binder names and display modes do not occur in the target calculus. -/
def lower (params : List Name) : Expr → Option VExpr
  | .bvar i => some (.bvar i)
  | .sort l => return .sort (← VLevel.ofLevel params l)
  | .const n ls => return .const n (← ls.mapM (VLevel.ofLevel params))
  | .app f a => return .app (← lower params f) (← lower params a)
  | .lam _ A t _ => return .lam (← lower params A) (← lower params t)
  | .forallE _ A B _ => return .forallE (← lower params A) (← lower params B)
  | .mdata _ t => lower params t
  | _ => none

inductive Mode where | definition | theoremBody | opaqueBody
  deriving DecidableEq, Repr

structure Entry where
  mode : Mode
  val : VDefVal

def entry (mode : Mode) (v : ConstantVal) (body : Expr) : Option Entry := do
  return ⟨mode, ⟨⟨⟨v.levelParams.length, ← lower v.levelParams v.type⟩, v.name⟩,
    ← lower v.levelParams body⟩⟩

def read : Declaration → Option Entry
  | .defnDecl d => if d.safety == .safe then entry .definition d.toConstantVal d.value else none
  | .thmDecl d => entry .theoremBody d.toConstantVal d.value
  | .opaqueDecl d => if d.isUnsafe then none else entry .opaqueBody d.toConstantVal d.value
  | _ => none

def finish (E : VEnv) (e : Entry) : VEnv :=
  match e.mode with
  | .definition => E.addDefEq e.val.toDefEq
  | .theoremBody | .opaqueBody => E

def install (E : VEnv) (e : Entry) : Option VEnv :=
  (E.addConst e.val.name e.val.toVConstant).map (finish · e)

/-- The body is typed before installation. A theorem also has a
    proposition as its declared type. -/
structure Checked (E : VEnv) (e : Entry) : Prop where
  body : E.HasType e.val.uvars [] e.val.value e.val.type
  theoremType : e.mode = .theoremBody → E.HasType e.val.uvars [] e.val.type (.sort .zero)

theorem install_extends {E F : VEnv} {e : Entry} (h : install E e = some F) : E ≤ F := by
  obtain ⟨base, inserted, rfl⟩ := Option.map_eq_some_iff.mp h
  have le := VEnv.addConst_le inserted
  cases hm : e.mode <;> simp only [finish, hm]
  · exact le.trans VEnv.addDefEq_le
  · exact le
  · exact le

private theorem typedEquation {E base : VEnv} {e : Entry} (ord : E.Ordered)
    (checked : Checked E e) (inserted : E.addConst e.val.name e.val.toVConstant = some base) :
    e.val.toDefEq.WF base := by
  have le := VEnv.addConst_le inserted
  have typed : e.val.toVConstant.WF E := checked.body.isType ord (Γ := []) trivial
  exact ⟨VEnv.HasType.const0 (VEnv.addConst_self inserted) (typed.mono le), checked.body.mono le⟩

theorem install_ordered {E F : VEnv} {e : Entry} (ord : E.Ordered)
    (checked : Checked E e) (h : install E e = some F) : F.Ordered := by
  obtain ⟨base, inserted, rfl⟩ := Option.map_eq_some_iff.mp h
  have baseOrd := VEnv.Ordered.const ord (checked.body.isType ord trivial) inserted
  cases hm : e.mode <;> simp only [finish, hm]
  · exact .defeq baseOrd (typedEquation ord checked inserted)
  · exact baseOrd
  · exact baseOrd

theorem definition_delta {E F : VEnv} {e : Entry} (mode : e.mode = .definition)
    (h : install E e = some F) (U : Nat) (Γ : List VExpr) (ls : List VLevel)
    (scope : ∀ l ∈ ls, l.WF U) (arity : ls.length = e.val.uvars) :
    F.IsDefEq U Γ (.const e.val.name ls) (e.val.value.instL ls) (e.val.type.instL ls) := by
  obtain ⟨base, _, rfl⟩ := Option.map_eq_some_iff.mp h
  have eq : (base.addDefEq e.val.toDefEq).IsDefEq U Γ (e.val.toDefEq.lhs.instL ls)
      (e.val.toDefEq.rhs.instL ls) (e.val.toDefEq.type.instL ls) :=
    .extra (Or.inl rfl) scope arity
  simpa [finish, mode, VDefVal.toDefEq, VExpr.instL, VLevel.inst_map_id arity] using eq

theorem sealed_equations {E F : VEnv} {e : Entry} (mode : e.mode ≠ .definition)
    (h : install E e = some F) : F.defeqs = E.defeqs := by
  obtain ⟨base, inserted, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold VEnv.addConst at inserted
  split at inserted <;> cases inserted
  cases hm : e.mode <;> simp_all [finish]

/-- Every source entry in the stream is read from its actual signature and
    body. The target typing premise lives in the preceding virtual environment. -/
inductive Stream : VEnv → List Declaration → VEnv → Prop where
  | nil : Stream E [] E
  | cons : read d = some e → Checked E e → install E e = some F →
      Stream F ds G → Stream E (d :: ds) G

theorem Stream.extends {E F ds} (h : Stream E ds F) : E ≤ F := by
  induction h with
  | nil => exact .rfl
  | cons _ _ add _ ih => exact (install_extends add).trans ih

theorem Stream.ordered {E F ds} (h : Stream E ds F) (ord : E.Ordered) : F.Ordered := by
  induction h with
  | nil => exact ord
  | cons _ checked add _ ih => exact ih (install_ordered ord checked add)

theorem Stream.preserves {E F ds} (h : Stream E ds F) {U Γ t u A}
    (eq : E.IsDefEq U Γ t u A) : F.IsDefEq U Γ t u A := eq.mono h.extends

theorem Stream.body_typed {E F ds} (h : Stream E ds F) {d e}
    (mem : d ∈ ds) (r : read d = some e) : F.HasType e.val.uvars [] e.val.value e.val.type := by
  induction h with
  | nil => cases mem
  | cons parsed ok added rest ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · cases Option.some.inj (parsed.symm.trans r)
      exact ok.body.mono ((install_extends added).trans rest.extends)
    · exact ih tail

theorem Stream.unfolds {E F ds} (h : Stream E ds F) {d e}
    (mem : d ∈ ds) (r : read d = some e) (mode : e.mode = .definition)
    (U : Nat) (Γ : List VExpr) (ls : List VLevel) (scope : ∀ l ∈ ls, l.WF U)
    (arity : ls.length = e.val.uvars) :
    F.IsDefEq U Γ (.const e.val.name ls) (e.val.value.instL ls) (e.val.type.instL ls) := by
  induction h with
  | nil => cases mem
  | cons parsed _ added rest ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · cases Option.some.inj (parsed.symm.trans r)
      exact (definition_delta mode added U Γ ls scope arity).mono rest.extends
    · exact ih tail

#print axioms Stream.body_typed
#print axioms Stream.unfolds
#print axioms install_extends
#print axioms install_ordered
#print axioms definition_delta
#print axioms sealed_equations
#print axioms Stream.extends
#print axioms Stream.ordered
#print axioms Stream.preserves

end Owe200.DeclarationBridge
