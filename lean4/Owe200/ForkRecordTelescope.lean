import Owe200.ForkPiCodes

/- A finite telescope of small dependent data fields on the fork. Each new
   field is typed over the entire prefix, including the original parameters. -/
namespace Owe200.ForkRecordTelescope

open ForkPi ForkPi.Codes
universe u v w z

def extend {Γ : Ctx.{u}} (A : Ty.{u,v+1} Γ) : Ctx.{max u v} where
  root := (γ : Γ.root) × A.root γ
  leaf i := (e : Γ.leaf i) × A.leaf i e
  go i t := ⟨Γ.go i t.1, A.go i t.1 t.2⟩

variable {Γ : Ctx.{u}} {A : Ty.{u,v+1} Γ} {Δ : Ctx.{w}}

def initial (p : Sub Δ (extend A)) : Sub Δ Γ where
  root δ := (p.root δ).1
  leaf i e := (p.leaf i e).1
  comm i δ := congrArg Sigma.fst (p.comm i δ)

private theorem snd_path {X : Type u} {Y : X → Type v} {p q : Sigma Y} (h : p = q) :
    shift Y (congrArg Sigma.fst h) p.2 = q.2 := by cases h; rfl

def last (p : Sub Δ (extend A)) : Tm (A.reindex (initial p)) where
  root δ := (p.root δ).2
  leaf i e := (p.leaf i e).2
  comm i δ := snd_path (p.comm i δ)

private theorem paired_path {X : Type u} {Y : X → Type v} {a b : X} {x : Y a} {y : Y b}
    (h : a = b) (k : shift Y h x = y) : (⟨a, x⟩ : Sigma Y) = ⟨b, y⟩ := by
  cases h; cases k; rfl

def appendField (σ : Sub Δ Γ) (x : Tm (A.reindex σ)) : Sub Δ (extend A) where
  root δ := ⟨σ.root δ, x.root δ⟩
  leaf i e := ⟨σ.leaf i e, x.leaf i e⟩
  comm i δ := paired_path (σ.comm i δ) (x.comm i δ)

theorem last_beta (σ : Sub Δ Γ) (x : Tm (A.reindex σ)) : last (appendField σ x) = x := rfl
theorem prefix_beta (σ : Sub Δ Γ) (x : Tm (A.reindex σ)) : initial (appendField σ x) = σ := rfl
theorem extend_eta (p : Sub Δ (extend A)) : appendField (initial p) (last p) = p := rfl

def pull {Θ : Ctx.{z}} (τ : Sub Θ Δ) (σ : Sub Δ Γ) (x : Tm (A.reindex σ)) :
    Tm (A.reindex (comp τ σ)) := last (comp τ (appendField σ x))

theorem append_substitution {Θ : Ctx.{z}} (τ : Sub Θ Δ) (σ : Sub Δ Γ) (x : Tm (A.reindex σ)) :
    comp τ (appendField σ x) = appendField (comp τ σ) (pull τ σ x) := rfl

/-- A telescope within a fixed small universe. Its index Ξ is the actual
    extended context in which all fields are available. -/
inductive Telescope (Γ : Ctx.{u}) : Ctx.{u} → Type (u+1) where
  | empty : Telescope Γ Γ
  | snoc {Ξ} (t : Telescope Γ Ξ) (A : Ty.{u,u+1} Ξ) : Telescope Γ (extend A)

namespace Telescope

variable {G X : Ctx.{u}} {D : Ctx.{w}}

def length : {X : Ctx.{u}} → Telescope G X → Nat
  | _, .empty => 0
  | _, .snoc t _ => t.length + 1

/-- A field points to its own prefix context P and a family over P. -/
inductive Field : {X : Ctx.{u}} → Telescope G X → (P : Ctx.{u}) → Ty.{u,u+1} P → Type (u+1) where
  | here {Y : Ctx.{u}} {t : Telescope G Y} {A} : Field (.snoc t A) Y A
  | before {Y : Ctx.{u}} {t : Telescope G Y} {P A} (f : Field t P A) {B} : Field (.snoc t B) P A

def Field.index : ∀ {Y : Ctx.{u}} {t : Telescope G Y} {P A}, Field t P A → Nat
  | _, _, _, _, .here (t := prev) => prev.length
  | _, _, _, _, .before f => f.index

def fieldAt : {X : Ctx.{u}} → (t : Telescope G X) → Fin t.length → (P : Ctx.{u}) × (A : Ty.{u,u+1} P) × Field t P A
  | _, .empty, i => Fin.elim0 i
  | _, .snoc t A, i =>
    if h : i.val < t.length then
      let field := fieldAt t ⟨i.val, h⟩
      ⟨field.1, field.2.1, .before field.2.2⟩
    else ⟨_, A, .here⟩

theorem fieldAt_index (t : Telescope G X) (i : Fin t.length) : (t.fieldAt i).2.2.index = i.val := by
  induction t with
  | empty => exact Fin.elim0 i
  | snoc t A ih =>
    simp only [fieldAt]
    by_cases h : i.val < t.length
    · rw [dif_pos h]
      exact ih _
    · rw [dif_neg h]
      exact Nat.le_antisymm (Nat.le_of_not_gt h) (Nat.le_of_lt_succ i.isLt)

def Field.base : ∀ {Y : Ctx.{u}} {t : Telescope G Y} {P A}, Field t P A → Sub D Y → Sub D P
  | _, _, _, _, .here, p => initial p
  | _, _, _, _, .before (B := B) g, p => g.base (initial (A := B) p)

def Field.read : ∀ {Y : Ctx.{u}} {t : Telescope G Y} {P A} (f : Field t P A) (p : Sub D Y),
    Tm (A.reindex (f.base p))
  | _, _, _, _, .here, p => last p
  | _, _, _, _, .before (B := B) g, p => g.read (initial (A := B) p)

theorem field_here_beta {t : Telescope G X} {A : Ty.{u,u+1} X}
    (σ : Sub D X) (x : Tm (A.reindex σ)) :
    (Field.here (t := t)).read (appendField σ x) = x := rfl

theorem field_before_beta {t : Telescope G X} {P A} (f : Field t P A)
    {B : Ty.{u,u+1} X} (σ : Sub D X) (x : Tm (B.reindex σ)) :
    (Field.before f).read (appendField σ x) = f.read σ := rfl

/-- Keep the prefix substitution with the field, so this equality also
    checks the domain in which the value is typed. -/
def Field.reading {t : Telescope G X} {P A} (f : Field t P A) (p : Sub D X) :
    (σ : Sub D P) × Tm (A.reindex σ) := ⟨f.base p, f.read p⟩

theorem field_substitution {T : Ctx.{z}} (τ : Sub T D) {t : Telescope G X} {P A}
    (f : Field t P A) (p : Sub D X) :
    f.reading (comp τ p) = ⟨comp τ (f.base p), pull τ (f.base p) (f.read p)⟩ := by
  induction f with
  | here => rfl
  | before f ih => exact ih (initial p)

/-- A constructor tuple starts with its parameters and appends typed fields.
    The index records the substitution it constructs. -/
inductive Fields (D : Ctx.{w}) : {X : Ctx.{u}} → Telescope G X → Sub D X → Type (max (u+1) w) where
  | empty (σ : Sub D G) : Fields D .empty σ
  | snoc {Y : Ctx.{u}} {t : Telescope G Y} {A : Ty.{u,u+1} Y} {σ : Sub D Y}
      (xs : Fields D t σ) (x : Tm (A.reindex σ)) : Fields D (.snoc t A) (appendField σ x)

def unpack : {X : Ctx.{u}} → (t : Telescope G X) → (p : Sub D X) → Fields D t p
  | _, .empty, p => .empty p
  | _, .snoc t _, p => .snoc (unpack t (initial p)) (last p)

theorem unpack_constructor {t : Telescope G X} {p : Sub D X} (xs : Fields D t p) :
    unpack t p = xs := by
  induction xs with
  | empty => rfl
  | snoc xs x ih => exact congrArg (fun prev => Fields.snoc prev x) ih

def Fields.reindex {T : Ctx.{z}} (τ : Sub T D) : ∀ {X : Ctx.{u}} {t : Telescope G X} {p : Sub D X},
    Fields D t p → Fields T t (comp τ p)
  | _, _, _, .empty σ => .empty (comp τ σ)
  | _, _, _, .snoc (σ := σ) ys x => .snoc (ys.reindex τ) (pull τ σ x)

theorem unpack_substitution {T : Ctx.{z}} (τ : Sub T D) (t : Telescope G X) (p : Sub D X) :
    unpack t (comp τ p) = (unpack t p).reindex τ := unpack_constructor _

end Telescope

#print axioms extend_eta
#print axioms append_substitution
#print axioms Telescope.fieldAt_index
#print axioms Telescope.field_here_beta
#print axioms Telescope.field_before_beta
#print axioms Telescope.field_substitution
#print axioms Telescope.unpack
#print axioms Telescope.unpack_constructor
#print axioms Telescope.unpack_substitution

end Owe200.ForkRecordTelescope
