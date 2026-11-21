import Init

/- Split displayed sets over a root and two incomparable leaves.
   Bool indexes the two arrows, independently of the data families. -/
namespace Owe200.ForkPi
universe u v w s

structure Ctx where
  root : Type u
  leaf : Bool → Type u
  go : (i : Bool) → root → leaf i

structure Ty (Γ : Ctx.{u}) where
  root : Γ.root → Sort v
  leaf : (i : Bool) → Γ.leaf i → Sort v
  go : (i : Bool) → (γ : Γ.root) → root γ → leaf i (Γ.go i γ)

structure Fam {Γ : Ctx} (A : Ty Γ) where
  root : (γ : Γ.root) → A.root γ → Sort w
  leaf : (i : Bool) → (e : Γ.leaf i) → A.leaf i e → Sort w
  go : (i : Bool) → (γ : Γ.root) → (a : A.root γ) →
    root γ a → leaf i (Γ.go i γ) (A.go i γ a)

variable {Γ : Ctx.{u}} {A : Ty.{u,v+1} Γ} {B : Fam.{w+1,u,v+1} A}

structure RootFn (B : Fam.{w+1,u,v+1} A) (γ : Γ.root) where
  here : (a : A.root γ) → B.root γ a
  future : (i : Bool) → (a : A.leaf i (Γ.go i γ)) → B.leaf i (Γ.go i γ) a
  comm : ∀ i a, B.go i γ a (here a) = future i (A.go i γ a)

/-- Restriction of a product element projects its stored function at the target leaf. -/
def piTy (B : Fam.{w+1,u,v+1} A) : Ty Γ where
  root := RootFn B
  leaf i e := (a : A.leaf i e) → B.leaf i e a
  go i _ f := f.future i

structure Tm {Γ : Ctx} (A : Ty Γ) where
  root : (γ : Γ.root) → A.root γ
  leaf : (i : Bool) → (e : Γ.leaf i) → A.leaf i e
  comm : ∀ i γ, A.go i γ (root γ) = leaf i (Γ.go i γ)

structure Body {Γ : Ctx} {A : Ty Γ} (B : Fam A) where
  root : (γ : Γ.root) → (a : A.root γ) → B.root γ a
  leaf : (i : Bool) → (e : Γ.leaf i) → (a : A.leaf i e) → B.leaf i e a
  comm : ∀ i γ a, B.go i γ a (root γ a) = leaf i (Γ.go i γ) (A.go i γ a)

def lam (d : Body B) : Tm (piTy B) where
  root γ := ⟨d.root γ, fun i => d.leaf i (Γ.go i γ), fun i => d.comm i γ⟩
  leaf := d.leaf
  comm _ _ := rfl

/-- Application to the generic argument; ordinary application substitutes a section for it. -/
def app (f : Tm (piTy B)) : Body B where
  root γ := (f.root γ).here
  leaf := f.leaf
  comm i γ a := ((f.root γ).comm i a).trans (congrFun (f.comm i γ) (A.go i γ a))

theorem beta (d : Body B) : app (lam d) = d := rfl

theorem rootFn_ext {γ : Γ.root} (f g : RootFn B γ)
    (h : f.here = g.here) (l : f.future = g.future) : f = g := by
  cases f; cases g; cases h; cases l; rfl

theorem tm_ext {T : Ty Γ} (f g : Tm T)
    (h : f.root = g.root) (l : f.leaf = g.leaf) : f = g := by
  cases f; cases g; cases h; cases l; rfl

theorem eta (f : Tm (piTy B)) : lam (app f) = f := by
  apply tm_ext (lam (app f)) f _ rfl
  funext γ
  apply rootFn_ext ((lam (app f)).root γ) (f.root γ) rfl
  funext i
  exact (f.comm i γ).symm

/-- For a proposition-valued family, all future instances are required. The result
    remains in Prop at every size of the domain. -/
def All {Γ : Ctx} {A : Ty Γ} (P : Fam.{0,_,_} A) : Ty.{_,0} Γ where
  root γ := (∀ a, P.root γ a) ∧ (∀ i a, P.leaf i (Γ.go i γ) a)
  leaf i e := ∀ a, P.leaf i e a
  go i _ h := h.2 i

theorem allHere (P : Fam.{0,u,v+1} A) (γ : Γ.root) :
    (All P).root γ ↔ ((∀ a, P.root γ a) ∧ (∀ i a, P.leaf i (Γ.go i γ) a)) :=
  Iff.rfl

def allIntro (P : Fam.{0,u,v+1} A) (d : Body P) : Tm (All P) :=
  ⟨fun γ => ⟨d.root γ, fun i => d.leaf i (Γ.go i γ)⟩, d.leaf, fun _ _ => rfl⟩

def allElim (P : Fam.{0,u,v+1} A) (f : Tm (All P)) : Body P :=
  ⟨fun γ => (f.root γ).1, f.leaf, fun _ _ _ => rfl⟩

/-- A substitution is an arbitrary natural map of fork contexts. -/
structure Sub (Δ : Ctx.{s}) (Γ : Ctx.{u}) where
  root : Δ.root → Γ.root
  leaf : (i : Bool) → Δ.leaf i → Γ.leaf i
  comm : ∀ i δ, Γ.go i (root δ) = leaf i (Δ.go i δ)

def shift {E : Sort u} (X : E → Sort v) {e e' : E} (p : e = e') (x : X e) : X e' :=
  p ▸ x

def shift₂ {E : Sort u} {X : E → Sort v} (Y : (e : E) → X e → Sort w)
    {e e' : E} (p : e = e') {a : X e} (b : Y e a) : Y e' (shift X p a) := by
  cases p
  exact b

theorem shift_apply {E : Sort u} {X : E → Sort v} (Y : (e : E) → X e → Sort w)
    {e e' : E} (p : e = e') (k : (a : X e) → Y e a) (a : X e) :
    shift₂ Y p (k a) = (shift (fun j => (x : X j) → Y j x) p k) (shift X p a) := by
  cases p; rfl

theorem shift_section {E : Sort u} (X : E → Sort v) (k : (e : E) → X e)
    {e e' : E} (p : e = e') : shift X p (k e) = k e' := by cases p; rfl

variable {Δ : Ctx.{s}}

def Ty.reindex (σ : Sub Δ Γ) (T : Ty Γ) : Ty Δ where
  root δ := T.root (σ.root δ)
  leaf i e := T.leaf i (σ.leaf i e)
  go i δ a := shift (T.leaf i) (σ.comm i δ) (T.go i (σ.root δ) a)

def Fam.reindex {T : Ty Γ} (σ : Sub Δ Γ) (F : Fam T) : Fam (T.reindex σ) where
  root δ := F.root (σ.root δ)
  leaf i e := F.leaf i (σ.leaf i e)
  go i δ a b := shift₂ (F.leaf i) (σ.comm i δ) (F.go i (σ.root δ) a b)

def Tm.reindex {T : Ty Γ} (σ : Sub Δ Γ) (f : Tm T) : Tm (T.reindex σ) where
  root δ := f.root (σ.root δ)
  leaf i e := f.leaf i (σ.leaf i e)
  comm i δ := (congrArg (shift (T.leaf i) (σ.comm i δ)) (f.comm i (σ.root δ))).trans
    (shift_section (T.leaf i) (f.leaf i) (σ.comm i δ))

def Body.reindex {T : Ty Γ} {F : Fam T} (σ : Sub Δ Γ) (d : Body F) :
    Body (F.reindex σ) where
  root δ := d.root (σ.root δ)
  leaf i e := d.leaf i (σ.leaf i e)
  comm i δ a := by
    let p := σ.comm i δ
    calc
      _ = shift₂ (F.leaf i) p (d.leaf i (Γ.go i (σ.root δ)) (T.go i (σ.root δ) a)) :=
        congrArg (shift₂ (F.leaf i) p) (d.comm i (σ.root δ) a)
      _ = _ := (shift_apply (F.leaf i) p _ _).trans
        (congrFun (shift_section (fun e => (x : T.leaf i e) → F.leaf i e x) (d.leaf i) p) _)

/-- Reindex a compatible triple, transporting its leaf functions along the context squares. -/
def pullRoot (σ : Sub Δ Γ) (δ : Δ.root) (f : RootFn B (σ.root δ)) :
    RootFn (B.reindex σ) δ where
  here := f.here
  future i := shift (fun e => (a : A.leaf i e) → B.leaf i e a) (σ.comm i δ) (f.future i)
  comm i a := (congrArg (shift₂ (B.leaf i) (σ.comm i δ)) (f.comm i a)).trans
    (shift_apply (B.leaf i) (σ.comm i δ) (f.future i) (A.go i (σ.root δ) a))

def pullPi (σ : Sub Δ Γ) (f : Tm (piTy B)) : Tm (piTy (B.reindex σ)) where
  root δ := pullRoot σ δ (f.root (σ.root δ))
  leaf i e := f.leaf i (σ.leaf i e)
  comm i δ := (congrArg (shift (fun e => (a : A.leaf i e) → B.leaf i e a) (σ.comm i δ))
    (f.comm i (σ.root δ))).trans
    (shift_section (fun e => (a : A.leaf i e) → B.leaf i e a) (f.leaf i) (σ.comm i δ))

theorem app_substitution (σ : Sub Δ Γ) (f : Tm (piTy B)) :
    app (pullPi σ f) = (app f).reindex σ := rfl

theorem lam_substitution (σ : Sub Δ Γ) (d : Body B) :
    pullPi σ (lam d) = lam (d.reindex σ) := (eta _).symm

theorem all_substitution (σ : Sub Δ Γ) (P : Fam.{0,u,v+1} A) (δ : Δ.root) :
    (All P).root (σ.root δ) ↔ (All (P.reindex σ)).root δ := by
  constructor
  · intro h
    exact ⟨h.1, fun i => shift (fun e => ∀ x, P.leaf i e x) (σ.comm i δ) (h.2 i)⟩
  · intro h
    exact ⟨h.1, fun i => shift (fun e => ∀ x, P.leaf i e x) (σ.comm i δ).symm (h.2 i)⟩

theorem all_leaf_substitution (σ : Sub Δ Γ) (P : Fam.{0,u,v+1} A) (i : Bool) (e : Δ.leaf i) :
    (All P).leaf i (σ.leaf i e) ↔ (All (P.reindex σ)).leaf i e := Iff.rfl

private theorem undo_shift {E : Sort u} (X : E → Sort v) {e e' : E} (p : e = e')
    (x : X e) : shift X p.symm (shift X p x) = x := by cases p; rfl

private theorem unshift_square {E : Sort u} {X : E → Sort v} (Y : (e : E) → X e → Sort w)
    {e e' : E} (p : e = e') (a : X e) (b : Y e a) (k : (x : X e') → Y e' x)
    (h : shift₂ Y p b = k (shift X p a)) :
    b = shift (fun i => (x : X i) → Y i x) p.symm k a := by cases p; exact h

/-- Inverse comparison at the root; at each leaf the two product fibers coincide. -/
def unpullRoot (σ : Sub Δ Γ) (δ : Δ.root) (g : RootFn (B.reindex σ) δ) :
    RootFn B (σ.root δ) where
  here := g.here
  future i := shift (fun e => (a : A.leaf i e) → B.leaf i e a) (σ.comm i δ).symm (g.future i)
  comm i a := unshift_square (B.leaf i) (σ.comm i δ) _ _ (g.future i) (g.comm i a)

theorem unpull_pull (σ : Sub Δ Γ) (δ : Δ.root) (f : RootFn B (σ.root δ)) :
    unpullRoot σ δ (pullRoot σ δ f) = f := by
  apply rootFn_ext (unpullRoot σ δ (pullRoot σ δ f)) f rfl
  funext i
  exact undo_shift (fun e => (a : A.leaf i e) → B.leaf i e a) (σ.comm i δ) (f.future i)

theorem pull_unpull (σ : Sub Δ Γ) (δ : Δ.root) (g : RootFn (B.reindex σ) δ) :
    pullRoot σ δ (unpullRoot σ δ g) = g := by
  apply rootFn_ext (pullRoot σ δ (unpullRoot σ δ g)) g rfl
  funext i
  exact undo_shift (fun e => (a : A.leaf i e) → B.leaf i e a) (σ.comm i δ).symm (g.future i)

theorem all_beta (P : Fam.{0,u,v+1} A) (d : Body P) :
    allElim P (allIntro P d) = d := rfl

theorem all_eta (P : Fam.{0,u,v+1} A) (f : Tm (All P)) :
    allIntro P (allElim P f) = f := rfl

/-- A root with no local arguments can gain arguments at a leaf. -/
private def one : Ctx := ⟨Unit, fun _ => Unit, fun _ _ => ()⟩
private def newArguments : Ty one :=
  ⟨fun _ => Empty, fun _ _ => Unit, fun _ _ a => nomatch a⟩
private def never : Fam newArguments :=
  ⟨fun _ _ => False, fun _ _ _ => False, fun _ _ _ h => h⟩

theorem root_only_is_insufficient :
    (∀ a, never.root () a) ∧ ¬ (All never).root () :=
  ⟨(fun a => nomatch a), fun h => h.2 true ()⟩

#print axioms beta
#print axioms eta
#print axioms allHere
#print axioms allIntro
#print axioms allElim
#print axioms app_substitution
#print axioms lam_substitution
#print axioms all_substitution
#print axioms all_leaf_substitution
#print axioms unpull_pull
#print axioms pull_unpull
#print axioms all_beta
#print axioms all_eta
#print axioms root_only_is_insufficient

end Owe200.ForkPi
