import Lean4Lean.Theory.Typing.Lemmas
import PackedRecord

namespace Owe200.PackedTranslation

open Lean4Lean

abbrev one : VLevel := .succ .zero
abbrev two : VLevel := .succ one
abbrev small : VExpr := .sort one
abbrev box : VExpr := .const ``Owe200.Packed []
abbrev ctor : VExpr := .const ``Owe200.Packed.mk []
abbrev pack (a x : VExpr) : VExpr := .app (.app ctor a) x
abbrev ctorType : VExpr := .forallE small (.forallE (.bvar 0) box)
abbrev motiveType (v : VLevel) : VExpr := .forallE box (.sort v)

/-- The de Bruijn indices under the two constructor fields are x=0 and A=1. -/
def branchType (m : VExpr) : VExpr :=
  .forallE small (.forallE (.bvar 0) (.app (m.liftN 2) (pack (.bvar 1) (.bvar 0))))

def recType (v : VLevel) : VExpr :=
  .forallE (motiveType v) (.forallE (branchType (.bvar 0))
    (.forallE box (.app (.bvar 2) (.bvar 0))))

abbrev elim (v : VLevel) (m b p : VExpr) : VExpr :=
  .app (.app (.app (.const ``Owe200.Packed.rec [v]) m) b) p

abbrev carrierMotive : VExpr := .lam box small
abbrev carrierBranch : VExpr := .lam small (.lam (.bvar 0) (.bvar 1))
def carrier (p : VExpr) : VExpr := elim two carrierMotive carrierBranch p
abbrev elementMotive : VExpr := .lam box (carrier (.bvar 0))
abbrev elementBranch : VExpr := .lam small (.lam (.bvar 0) (.bvar 0))
def element (p : VExpr) : VExpr := elim one elementMotive elementBranch p

structure Constructors (E : VEnv) : Prop where
  typeEntry : E.constants ``Owe200.Packed = some ⟨0, .sort two⟩
  ctorEntry : E.constants ``Owe200.Packed.mk = some ⟨0, ctorType⟩

/-- Exact constant lookups for the structure, constructor and polymorphic recursor. -/
structure Signature (E : VEnv) : Prop extends Constructors E where
  recEntry : E.constants ``Owe200.Packed.rec = some ⟨1, recType (.param 0)⟩

variable {E : VEnv} {U : Nat} {Γ : List VExpr}

theorem box_type (s : Constructors E) : E.HasType U Γ box (.sort two) :=
  .constDF s.typeEntry (ls := []) (by simp) (by simp) rfl .nil

theorem small_type : E.HasType U Γ small (.sort two) :=
  .sortDF trivial trivial rfl

private theorem ctor_type (s : Constructors E) : E.HasType U Γ ctor ctorType :=
  .constDF s.ctorEntry (ls := []) (by simp) (by simp) rfl .nil

theorem pack_congr (s : Constructors E) {a a' x x' : VExpr}
    (ha : E.IsDefEq U Γ a a' small) (hx : E.IsDefEq U Γ x x' a) :
    E.IsDefEq U Γ (pack a x) (pack a' x') box := by
  have step : E.IsDefEq U Γ (.app ctor a) (.app ctor a') (.forallE a box) := by
    simpa [VEnv.HasType, VExpr.inst, box] using (VEnv.IsDefEq.appDF (ctor_type s) ha)
  exact .appDF step hx

theorem pack_type (s : Constructors E) {a x : VExpr}
    (ha : E.HasType U Γ a small) (hx : E.HasType U Γ x a) :
    E.HasType U Γ (pack a x) box := pack_congr s ha hx

private theorem rec_type (s : Signature E) {v : VLevel} (hv : v.WF U) :
    E.HasType U Γ (.const ``Owe200.Packed.rec [v]) (recType v) := by
  have levels : ∀ l ∈ [v], l.WF U := by simpa using hv
  exact .constDF s.recEntry levels levels rfl (.cons rfl .nil)

/-- Congruence in the major premise at the designated dependent result type. -/
theorem elim_congr (s : Signature E) {v : VLevel} (hv : v.WF U) {m b p q : VExpr}
    (hm : E.HasType U Γ m (motiveType v)) (hb : E.HasType U Γ b (branchType m))
    (hp : E.IsDefEq U Γ p q box) :
    E.IsDefEq U Γ (elim v m b p) (elim v m b q) (.app m p) := by
  have h₁ := VEnv.IsDefEq.appDF (rec_type s hv) hm
  have h₂ := VEnv.IsDefEq.appDF (B := .forallE box (.app (m.liftN 2) (.bvar 0)))
    (A := branchType m) (by
      simpa [recType, branchType, VExpr.inst, VExpr.instVar, VExpr.liftN, liftVar] using h₁) hb
  have step : E.HasType U Γ (.app (.app (.const ``Owe200.Packed.rec [v]) m) b)
      (.forallE box (.app m.lift (.bvar 0))) := by
    simpa [VEnv.HasType, VExpr.inst, VExpr.inst_liftN_lo, VExpr.inst_liftN_lo', VExpr.lift, box] using h₂
  simpa [VExpr.inst, VExpr.inst_lift] using VEnv.IsDefEq.appDF step hp

/-- The constructor computation for this recursor, with arbitrary motive and branch.
    The rule contains no projection symbols or projection equations. -/
def Iota (E : VEnv) : Prop :=
  ∀ {U : Nat} {Γ : List VExpr} {v : VLevel} {m b a x : VExpr}, v.WF U →
    OnCtx Γ (E.IsType U) → E.HasType U Γ m (motiveType v) → E.HasType U Γ b (branchType m) →
    E.HasType U Γ a small → E.HasType U Γ x a →
    E.IsDefEq U Γ (elim v m b (pack a x)) (.app (.app b a) x) (.app m (pack a x))

private abbrev fields (Γ : List VExpr) := VExpr.bvar 0 :: small :: Γ

private theorem fieldDomain : E.HasType U (small :: Γ) (.bvar 0) small := .bvar .zero
private theorem fieldA : E.HasType U (fields Γ) (.bvar 1) small := .bvar (.succ .zero)
private theorem fieldX : E.HasType U (fields Γ) (.bvar 0) (.bvar 1) := .bvar .zero

private theorem carrier_motive_type (s : Signature E) :
    E.HasType U Γ carrierMotive (motiveType two) := .lamDF (box_type s.toConstructors) small_type

private theorem carrier_motive_beta {p : VExpr} (hp : E.HasType U Γ p box) :
    E.IsDefEq U Γ (.app carrierMotive p) small (.sort two) :=
  .beta small_type hp

private theorem carrier_branch_type (s : Signature E) :
    E.HasType U Γ carrierBranch (branchType carrierMotive) :=
  .lamDF small_type (.lamDF fieldDomain
    (.defeqDF (carrier_motive_beta (pack_type s.toConstructors fieldA fieldX)).symm fieldA))

theorem carrier_congr (s : Signature E) {p q : VExpr}
    (hp : E.IsDefEq U Γ p q box) :
    E.IsDefEq U Γ (carrier p) (carrier q) small :=
  .defeqDF (carrier_motive_beta hp.hasType.1)
    (elim_congr s (v := two) trivial (carrier_motive_type s) (carrier_branch_type s) hp)

theorem carrier_iota (s : Signature E) (ord : E.Ordered) (iota : Iota E) (wf : OnCtx Γ (E.IsType U)) {a x : VExpr}
    (ha : E.HasType U Γ a small) (hx : E.HasType U Γ x a) :
    E.IsDefEq U Γ (carrier (pack a x)) a small := by
  have hi := iota (v := two) trivial wf (carrier_motive_type s) (carrier_branch_type s) ha hx
  have h₁ : E.IsDefEq U Γ (.app carrierBranch a) (.lam a a.lift) (.forallE a small) := by
    simpa [VExpr.inst, VExpr.instVar, VExpr.lift] using
      (VEnv.IsDefEq.beta (.lamDF fieldDomain fieldA) ha)
  have h₂ : E.IsDefEq U Γ (.app (.lam a a.lift) x) a small := by
    simpa [VExpr.inst_lift, VExpr.inst] using
      (VEnv.IsDefEq.beta (ha.weak (B := a) ord) hx)
  exact (VEnv.IsDefEq.defeqDF (carrier_motive_beta (pack_type s.toConstructors ha hx)) hi).trans
    ((VEnv.IsDefEq.appDF h₁ hx).trans h₂)

private theorem element_motive_type (s : Signature E) :
    E.HasType U Γ elementMotive (motiveType one) :=
  .lamDF (box_type s.toConstructors) (carrier_congr s (.bvar .zero))

private theorem element_motive_beta (s : Signature E) {p : VExpr} (hp : E.HasType U Γ p box) :
    E.IsDefEq U Γ (.app elementMotive p) (carrier p) small := by
  simpa [carrier, elim, elementMotive, carrierMotive, carrierBranch, small, box, VExpr.inst, VExpr.lift, VExpr.liftN, liftVar] using
    (VEnv.IsDefEq.beta (carrier_congr s (Γ := box :: Γ) (.bvar .zero)) hp)

private theorem element_branch_type (s : Signature E) (ord : E.Ordered) (iota : Iota E) (wf : OnCtx Γ (E.IsType U)) :
    E.HasType U Γ elementBranch (branchType elementMotive) := by
  have hm := element_motive_beta s (pack_type s.toConstructors (U := U) (Γ := fields Γ) fieldA fieldX)
  have wfFields : OnCtx (fields Γ) (E.IsType U) := ⟨⟨wf, _, small_type⟩, _, fieldDomain⟩
  have hc := carrier_iota s ord iota wfFields fieldA fieldX
  exact .lamDF small_type (.lamDF fieldDomain (.defeqDF (hm.trans hc).symm fieldX))

/-- Equality of records gives equality of second fields at the *left* projected type.
    Typing the right endpoint uses dependent conversion in the target judgment. -/
theorem element_congr (s : Signature E) (ord : E.Ordered) (iota : Iota E) (wf : OnCtx Γ (E.IsType U)) {p q : VExpr}
    (hp : E.IsDefEq U Γ p q box) :
    E.IsDefEq U Γ (element p) (element q) (carrier p) :=
  .defeqDF (element_motive_beta s hp.hasType.1)
    (elim_congr s (v := one) trivial (element_motive_type s) (element_branch_type s ord iota wf) hp)

theorem element_iota (s : Signature E) (ord : E.Ordered) (iota : Iota E) (wf : OnCtx Γ (E.IsType U)) {a x : VExpr}
    (ha : E.HasType U Γ a small) (hx : E.HasType U Γ x a) :
    E.IsDefEq U Γ (element (pack a x)) x a := by
  have hi := iota (v := one) trivial wf (element_motive_type s) (element_branch_type s ord iota wf) ha hx
  have hm := element_motive_beta s (pack_type s.toConstructors ha hx)
  have hc := carrier_iota s ord iota wf ha hx
  have h₁ : E.IsDefEq U Γ (.app elementBranch a) (.lam a (.bvar 0)) (.forallE a a.lift) := by
    simpa [VExpr.inst, VExpr.instVar, VExpr.lift] using
      (VEnv.IsDefEq.beta (.lamDF fieldDomain fieldX) ha)
  have h₂ : E.IsDefEq U Γ (.app (.lam a (.bvar 0)) x) x a := by
    simpa [VExpr.inst, VExpr.inst_lift] using
      (VEnv.IsDefEq.beta (VEnv.IsDefEq.bvar (uvars := U) (env := E) (Γ := a :: Γ) Lookup.zero) hx)
  have applied := VEnv.IsDefEq.appDF h₁ hx
  rw [VExpr.inst_lift] at applied
  exact (VEnv.IsDefEq.defeqDF (hm.trans hc) hi).trans (applied.trans h₂)

theorem carrier_substitution (p : VExpr) (σ : VExpr.Subst) :
    (carrier p).subst σ = carrier (p.subst σ) := rfl

theorem element_substitution (p : VExpr) (σ : VExpr.Subst) :
    (element p).subst σ = element (p.subst σ) := rfl

#print axioms carrier_congr
#print axioms element_congr
#print axioms carrier_iota
#print axioms element_iota
#print axioms carrier_substitution
#print axioms element_substitution

end Owe200.PackedTranslation
