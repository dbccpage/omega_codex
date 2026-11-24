import ForkDisjunction
import ForkTelescope

namespace Owe200.ForkSets

open Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel
universe u
variable {V : Type u} [SetTheory V]

/-- An open term acts at the root and each leaf, also on raw valuations.
    Restriction commutes with evaluation before any membership test. -/
structure OpenTerm (V : Type u) where
  root : Values (Value V) → Value V
  leaf : Bool → Values V → V
  restrict (i ρ) : (root ρ).leaf i = leaf i (leafValues i ρ)

namespace OpenTerm
noncomputable section

def var (n : Nat) : OpenTerm V := ⟨fun ρ => ρ n, fun _ τ => τ n, fun _ _ => rfl⟩
def fixed (v : Value V) : OpenTerm V := ⟨fun _ => v, fun i _ => v.leaf i, fun _ _ => rfl⟩
def ap (f a : OpenTerm V) : OpenTerm V where
  root ρ := applyFn (f.root ρ) (a.root ρ)
  leaf i τ := app (f.leaf i τ) (a.leaf i τ)
  restrict i ρ := by
    rw [← f.restrict i ρ, ← a.restrict i ρ]
    cases i <;> rfl

def ofExpr (C : Symbols (Value V)) (vs : List Nat) (t : VExpr) : OpenTerm V :=
  ⟨fun ρ => eval operations C vs ρ t, fun i τ => eval ClassicalSets.operations (leafSymbols i C) vs τ t,
   fun i ρ => eval_leaf i C vs ρ t⟩

omit [SetTheory V] in
theorem restrict_push (i : Bool) (x : Value V) (ρ : Values (Value V)) :
    leafValues i (push x ρ) = push (x.leaf i) (leafValues i ρ) := by funext n; cases n <;> rfl

def family (t : OpenTerm V) (ρ : Values (Value V)) : Family V :=
  ⟨fun x => t.leaf false (push x (leafValues false ρ)), fun x => t.leaf true (push x (leafValues true ρ)),
   fun x => (t.root (push x ρ)).witness⟩

omit [SetTheory V] in
theorem family_val (t : OpenTerm V) (ρ : Values (Value V)) (x : Value V) :
    (t.family ρ).val x = t.root (push x ρ) := by
  have atLeaf (i : Bool) := (t.restrict i (push x ρ)).symm
  simp only [restrict_push] at atLeaf
  exact Value.ext (atLeaf false) (atLeaf true) rfl

def abstract (A t : OpenTerm V) : OpenTerm V where
  root ρ := abstractFn (A.root ρ) (t.family ρ)
  leaf i τ := lamV (A.leaf i τ) (fun x => t.leaf i (push x τ))
  restrict i ρ := by rw [← A.restrict i ρ]; cases i <;> rfl

theorem abstract_beta (A t : OpenTerm V) {ρ x} (hx : Member x (A.root ρ)) :
    applyFn ((abstract A t).root ρ) x = t.root (push x ρ) :=
  (beta (t.family ρ) hx).trans (family_val t ρ x)

theorem abstract_leaf_beta (A t : OpenTerm V) {i τ x} (hx : x ∈ˢ A.leaf i τ) :
    app ((abstract A t).leaf i τ) x = t.leaf i (push x τ) := app_lamV hx

structure Typed (C : Symbols (Value V)) (vs : List Nat) (Γ : List VExpr) (t : OpenTerm V) (T : VExpr) : Prop where
  root : ∀ ρ, Fits operations C vs Γ ρ → Member (t.root ρ) (eval operations C vs ρ T)
  leaf : ∀ i τ, Fits ClassicalSets.operations (leafSymbols i C) vs Γ τ →
    t.leaf i τ ∈ˢ eval ClassicalSets.operations (leafSymbols i C) vs τ T

theorem abstract_typed {E : VEnv} {C : Symbols (Value V)} (ord : E.Ordered) (model : Satisfies operations C E)
    {U vs Γ A B} (wf : OnCtx (A::Γ) (E.IsType U)) (formed : E.IsType U (A::Γ) B) {t : OpenTerm V}
    (typed : Typed C vs (A::Γ) t B) :
    Typed C vs Γ (abstract (ofExpr C vs A) t) (.forallE A B) := by
  obtain ⟨l, small⟩ := formed
  constructor
  · intro ρ fits
    apply abstract_member _ (body_small ord model wf small fits)
    have leaf (i : Bool) (x : V) (hx : x ∈ˢ (eval operations C vs ρ A).leaf i) :
        (t.family ρ).leaf i x ∈ˢ (body C vs ρ B).leaf i x := by
      rw [eval_leaf] at hx
      rw [body_leaf]
      have h := typed.leaf i _ ((fits_leaf i fits).extend _ _ hx)
      cases i <;> exact h
    refine ⟨leaf false, leaf true, fun x hx => ?_⟩
    rw [family_val, body_value]
    exact typed.root _ (fits.extend _ _ hx)
  · intro i τ fits
    apply lamV_mem (fun x hx => typed.leaf i _ (fits.extend _ _ hx))
    intro x hx
    exact IsTy_of_mem_univ (CoreModel.typing_sound ClassicalSets.laws ord (satisfies_leaf i model)
      wf small vs (fits.extend _ _ hx))

/-- Read exactly the specified leading dependent products, newest binder first. -/
def telescope : Nat → List VExpr → VExpr → List VExpr × VExpr
  | n+1, Γ, .forallE A B => telescope n (A::Γ) B
  | _, Γ, T => (Γ, T)

def close (C : Symbols (Value V)) (vs : List Nat) (t : OpenTerm V) : Nat → VExpr → OpenTerm V
  | n+1, .forallE A B => abstract (ofExpr C vs A) (close C vs t n B)
  | _, _ => t

theorem close_typed {E : VEnv} {C : Symbols (Value V)} (ord : E.Ordered) (model : Satisfies operations C E)
    {U vs} (t : OpenTerm V) (n : Nat) {Γ T} (wf : OnCtx Γ (E.IsType U)) (formed : E.IsType U Γ T)
    (typed : Typed C vs (telescope n Γ T).1 t (telescope n Γ T).2) : Typed C vs Γ (close C vs t n T) T := by
  induction n generalizing Γ T with
  | zero => exact typed
  | succ n ih =>
    cases T with
    | forallE A B =>
      obtain ⟨dom, cod⟩ := formed.forallE_inv ord
      exact abstract_typed ord model ⟨wf, dom⟩ cod (ih ⟨wf, dom⟩ cod typed)
    | _ => exact typed

#print axioms abstract_beta
#print axioms abstract_typed
#print axioms close_typed

end
end OpenTerm
end Owe200.ForkSets
