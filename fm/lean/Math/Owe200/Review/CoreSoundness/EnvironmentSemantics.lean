import CoreSoundness
import CertifiedStream

namespace Owe200.CoreModel

open Lean4Lean Owe200.DeclarationBridge
universe u
variable {D : Type u} {M : Operations D} {E : VEnv} {C C' : Symbols D}

def Supported (E : VEnv) : VExpr → Prop
  | .bvar _ | .sort _ => True
  | .const n _ => E.contains n
  | .app f a => Supported E f ∧ Supported E a
  | .lam A b | .forallE A b => Supported E A ∧ Supported E b

private theorem supported_strong {U Γ t s A} (h : E.IsDefEqStrong U Γ t s A) :
    Supported E t ∧ Supported E s := by
  induction h with
  | bvar | sortDF => exact ⟨trivial, trivial⟩
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact ⟨l.1, r.2⟩
  | constDF c _ _ _ _ _ _ _ _ _ => exact ⟨⟨_, c⟩, ⟨_, c⟩⟩
  | appDF _ _ _ _ _ _ _ _ _ f a _ | forallEDF _ _ _ _ _ f a _
    | lamDF _ _ _ _ _ _ _ f _ _ a _ => exact ⟨⟨f.1, a.1⟩, f.2, a.2⟩
  | defeqDF _ _ _ _ ih => exact ih
  | beta _ _ _ _ _ _ _ _ dom _ body arg _ rhs => exact ⟨⟨⟨dom.1, body.1⟩, arg.1⟩, rhs.2⟩
  | eta _ _ _ _ _ _ _ _ dom _ _ fn lifted _ => exact ⟨⟨dom.1, lifted.1, trivial⟩, fn.2⟩
  | proofIrrel _ _ _ _ l r => exact ⟨l.1, r.2⟩
  | extra _ _ _ _ _ _ _ _ _ _ _ _ l r => exact ⟨l.1, r.2⟩

theorem supported_typed {U Γ t A} (ord : E.Ordered) (wf : OnCtx Γ (E.IsType U))
    (h : E.HasType U Γ t A) : Supported E t := (supported_strong (h.strong ord wf)).1

def Agrees (E : VEnv) (C C' : Symbols D) := ∀ n, E.contains n → ∀ vs, C' n vs = C n vs

theorem eval_symbols (agrees : Agrees E C C') (vs : List Nat) (ρ : Values D) {t : VExpr}
    (h : Supported E t) : eval M C' vs ρ t = eval M C vs ρ t := by
  induction t generalizing ρ with
  | bvar | sort => rfl
  | const n ls => exact agrees n h _
  | app _ _ ih jh => simp only [eval, ih _ h.1, jh _ h.2]
  | lam _ _ ih jh | forallE _ _ ih jh =>
    simp only [eval, ih _ h.1]; congr 1; funext x; exact jh _ h.2

theorem Satisfies.change (ord : E.Ordered) (ok : Satisfies M C E) (same : Agrees E C C') :
    Satisfies M C' E where
  header entry vs size := by
    obtain ⟨_, ht⟩ := ord.constWF entry
    rw [same _ ⟨_, entry⟩, eval_symbols same vs _ (supported_typed (Γ := []) ord trivial ht)]
    exact ok.header entry vs size
  equation hd vs size := by
    obtain ⟨hl, hr⟩ := ord.defEqWF hd
    rw [eval_symbols same vs _ (supported_typed (Γ := []) ord trivial hl),
      eval_symbols same vs _ (supported_typed (Γ := []) ord trivial hr)]
    exact ok.equation hd vs size

private theorem eval_params (vs : List Nat) :
    (VLevel.params vs.length).map (fun l => l.eval vs) = vs := by
  apply List.ext_getElem
  · simp [VLevel.params]
  · intro i h₁ h₂
    simp [VLevel.params, VLevel.eval, List.getD_eq_getElem?_getD, h₂]

/-- Interpret a fresh name by its already typed closed body. Theorems and
    opaque declarations may receive this value without adding a delta rule. -/
def addSymbol (M : Operations D) (C : Symbols D) (e : Entry) : Symbols D :=
  fun n vs => if n = e.val.name then eval M C vs (fun _ => M.sort 0) e.val.value else C n vs

private theorem old_symbols {F : VEnv} {e : Entry} (h : E.addConst e.val.name e.val.toVConstant = some F) :
    Agrees E C (addSymbol M C e) := by
  intro n present vs
  obtain ⟨_, found⟩ := present
  have fresh : E.constants e.val.name = none := by
    cases eName : E.constants e.val.name with
    | none => rfl
    | some ci => simp [VEnv.addConst, eName] at h
  have ne : n ≠ e.val.name := by rintro rfl; rw [fresh] at found; cases found
  simp [addSymbol, ne]

private theorem inserted_constant {F : VEnv} {name : Lean.Name} {ci vi : VConstant}
    (h : E.addConst name ci = some F) {n : Lean.Name} (found : F.constants n = some vi) :
    (n = name ∧ vi = ci) ∨ E.constants n = some vi := by
  unfold VEnv.addConst at h; split at h <;> cases h
  simp at found; split at found
  · exact .inl ⟨(by assumption : name = n).symm, Option.some.inj found.symm⟩
  · exact .inr found

private theorem same_equations {F : VEnv} {name : Lean.Name} {ci : VConstant}
    (h : E.addConst name ci = some F) : F.defeqs = E.defeqs := by
  unfold VEnv.addConst at h; split at h <;> cases h; rfl

theorem Satisfies.add_header {F : VEnv} {name : Lean.Name} {ci : VConstant}
    (ok : Satisfies M C E) (added : E.addConst name ci = some F)
    (realized : ∀ vs : List Nat, vs.length = ci.uvars →
      M.mem (C name vs) (eval M C vs (fun _ => M.sort 0) ci.type)) : Satisfies M C F where
  header found vs size := by
    rcases inserted_constant added found with ⟨rfl, rfl⟩ | prior
    · exact realized vs size
    · exact ok.header prior vs size
  equation hd vs size := ok.equation (same_equations added ▸ hd) vs size

theorem installed_meaning {F : VEnv} {e : Entry} (laws : Laws M) (ord : E.Ordered)
    (ok : Satisfies M C E) (typed : Checked E e) (installed : install E e = some F) :
    Satisfies M (addSymbol M C e) F ∧ Agrees E C (addSymbol M C e) := by
  obtain ⟨base, inserted, rfl⟩ := Option.map_eq_some_iff.mp installed
  have agree : Agrees E C (addSymbol M C e) := old_symbols inserted
  have old := ok.change ord agree
  have ⟨_, typehood⟩ := typed.body.isType ord (Γ := []) trivial
  have supTy := supported_typed (Γ := []) ord trivial typehood
  have supBody := supported_typed (Γ := []) ord trivial typed.body
  have inBase := old.add_header inserted (fun vs _ => by
    rw [eval_symbols agree vs _ supTy]
    simpa [addSymbol] using
      typing_sound (Γ := []) laws ord ok trivial typed.body vs (ρ := fun _ => M.sort 0) trivial)
  refine ⟨?_, agree⟩
  cases mode : e.mode with
  | theoremBody | opaqueBody => simpa [finish, mode] using inBase
  | definition =>
    change Satisfies M (addSymbol M C e) (finish base e)
    rw [finish, mode]
    refine ⟨inBase.header, ?_⟩
    intro df hd vs size
    rcases hd with rfl | prior
    · change addSymbol M C e e.val.name ((VLevel.params e.val.uvars).map (fun l => l.eval vs)) =
        eval M (addSymbol M C e) vs _ e.val.value
      change vs.length = e.val.uvars at size
      rw [← size, eval_params, eval_symbols agree vs _ supBody]
      simp [addSymbol]
    · exact inBase.equation prior vs size

theorem stream_meaning {F : VEnv} {ds : List Lean.Declaration} (laws : Laws M) (ord : E.Ordered)
    (ok : Satisfies M C E) (stream : Stream E ds F) :
    ∃ C', Satisfies M C' F ∧ Agrees E C C' := by
  induction stream generalizing C with
  | nil => exact ⟨C, ok, fun _ _ _ => rfl⟩
  | cons _ typed installed _ ih =>
    obtain ⟨next, agrees⟩ := installed_meaning laws ord ok typed installed
    obtain ⟨C', done, after⟩ := ih (install_ordered ord typed installed) next
    refine ⟨C', done, fun n ⟨ci, found⟩ vs => ?_⟩
    exact (after n ⟨ci, (install_extends installed).constants found⟩ vs).trans (agrees n ⟨ci, found⟩ vs)

/-- A successfully certified declaration stream supplies one extension of
    the old valuation that works for every equality in the new environment. -/
theorem certified_stream_sound {F ds} (laws : Laws M) (ord : E.Ordered)
    (ok : Satisfies M C E) (h : build E ds = some F) :
    ∃ C', Agrees E C C' ∧ ∀ {U Γ t s A}, OnCtx Γ (F.IsType U) → F.IsDefEq U Γ t s A →
      ∀ (vs : List Nat) (ρ : Values D), Fits M C' vs Γ ρ → Valid M C' vs ρ t s A := by
  have stream := certified_stream h
  obtain ⟨C', model, agree⟩ := stream_meaning laws ord ok stream
  exact ⟨C', agree, fun wf eq vs _ fits =>
    typed_equality_sound laws (stream.ordered ord) model wf eq vs fits⟩

#print axioms supported_typed
#print axioms Satisfies.change
#print axioms Satisfies.add_header
#print axioms installed_meaning
#print axioms stream_meaning
#print axioms certified_stream_sound

end Owe200.CoreModel
