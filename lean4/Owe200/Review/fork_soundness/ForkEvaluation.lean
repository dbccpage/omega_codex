import ForkFunctions

namespace Owe200.ForkSets

open Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel
universe u

def Value.leaf {V : Type u} (x : Value V) : Bool → V
  | false => x.left
  | true => x.right

def Family.leaf {V : Type u} (F : Family V) : Bool → V → V
  | false => F.left
  | true => F.right

def diagonal {V : Type u} (x : V) : Value V := ⟨x,x,x⟩
@[simp] theorem diagonal_leaf {V : Type u} (x : V) (i : Bool) : (diagonal x).leaf i = x := by cases i <;> rfl

/-- Leaf evaluation may use a raw extension over any new leaf argument.
    The restriction theorem below proves that its other coordinates do not
    affect the result. No membership proof for this raw extension is used. -/
def capture {V : Type u} (f : Value V → Value V) : Family V :=
  ⟨fun x => (f (diagonal x)).left, fun x => (f (diagonal x)).right, fun x => (f x).witness⟩

variable {V : Type u} [SetTheory V]
noncomputable section

def operations : Operations (Value V) :=
  ⟨Member, sort, applyFn, fun A f => abstractFn A (capture f), fun A f => product A (capture f)⟩

def leafSymbols (i : Bool) (C : Symbols (Value V)) : Symbols V := fun n ls => (C n ls).leaf i
def leafValues (i : Bool) (ρ : Values (Value V)) : Values V := fun n => (ρ n).leaf i

omit [SetTheory V] in
private theorem leaf_push (i : Bool) (x : Value V) (ρ : Values (Value V)) :
    leafValues i (push x ρ) = push (x.leaf i) (leafValues i ρ) := by funext n; cases n <;> rfl

private theorem leaf_sort (i : Bool) (n : Nat) : (sort (V := V) n).leaf i = univ n := by cases i <;> rfl
private theorem leaf_apply (i : Bool) (f x : Value V) : (applyFn f x).leaf i = app (f.leaf i) (x.leaf i) := by
  cases i <;> rfl
private theorem leaf_lambda (i : Bool) (A : Value V) (f : Value V → Value V) :
    (abstractFn A (capture f)).leaf i = lamV (A.leaf i) (fun x => (f (diagonal x)).leaf i) := by cases i <;> rfl
private theorem leaf_product (i : Bool) (A : Value V) (f : Value V → Value V) :
    (product A (capture f)).leaf i = piV (A.leaf i) (fun x => (f (diagonal x)).leaf i) := by cases i <;> rfl

/-- Naturality holds even for raw valuations. In particular changing the
    opposite leaf or the common witness cannot change this leaf's result. -/
theorem eval_leaf (i : Bool) (C : Symbols (Value V)) (vs : List Nat) (ρ : Values (Value V)) (t : VExpr) :
    (eval operations C vs ρ t).leaf i = eval ClassicalSets.operations (leafSymbols i C) vs (leafValues i ρ) t := by
  induction t generalizing ρ with
  | bvar | const => rfl
  | sort => exact leaf_sort i _
  | app f a ih jh =>
    apply (leaf_apply i _ _).trans
    rw [ih, jh]
    rfl
  | lam A b ih jh =>
    apply (leaf_lambda i _ _).trans
    change lamV _ _ = lamV _ _
    congr 1
    · exact ih ρ
    · funext x
      simpa only [leaf_push, diagonal_leaf] using jh (push (diagonal x) ρ)
  | forallE A b ih jh =>
    apply (leaf_product i _ _).trans
    change piV _ _ = piV _ _
    congr 1
    · exact ih ρ
    · funext x
      simpa only [leaf_push, diagonal_leaf] using jh (push (diagonal x) ρ)

def body (C : Symbols (Value V)) (vs : List Nat) (ρ : Values (Value V)) (b : VExpr) : Family V :=
  capture fun x => eval operations C vs (push x ρ) b

theorem body_leaf (i : Bool) (C : Symbols (Value V)) (vs : List Nat) (ρ : Values (Value V))
    (b : VExpr) (x : V) : (body C vs ρ b).leaf i x =
    eval ClassicalSets.operations (leafSymbols i C) vs (push x (leafValues i ρ)) b := by
  have h := eval_leaf i C vs (push (diagonal x) ρ) b
  rw [leaf_push, diagonal_leaf] at h
  cases i <;> exact h

theorem body_value (C : Symbols (Value V)) (vs : List Nat) (ρ : Values (Value V)) (b : VExpr) (x : Value V) :
    (body C vs ρ b).val x = eval operations C vs (push x ρ) b := by
  have atLeaf i : (body C vs ρ b).leaf i (x.leaf i) = (eval operations C vs (push x ρ) b).leaf i := by
    rw [eval_leaf, leaf_push, body_leaf]
  exact Value.ext (atLeaf false) (atLeaf true) rfl

theorem member_leaf {x A : Value V} (h : Member x A) (i : Bool) : x.leaf i ∈ˢ A.leaf i := by
  cases i <;> first | exact h.left | exact h.right

theorem fits_leaf (i : Bool) {C : Symbols (Value V)} {vs Γ ρ} (h : Fits operations C vs Γ ρ) :
    Fits ClassicalSets.operations (leafSymbols i C) vs Γ (leafValues i ρ) := by
  induction Γ generalizing ρ with
  | nil => trivial
  | cons A Γ ih =>
    refine ⟨ih h.1, ?_⟩
    have restricted := member_leaf h.2 i
    rw [eval_leaf] at restricted
    exact restricted

theorem satisfies_leaf (i : Bool) {C : Symbols (Value V)} {E : VEnv} (h : Satisfies operations C E) :
    Satisfies ClassicalSets.operations (leafSymbols i C) E where
  header entry vs arity := by
    have restricted := member_leaf (h.header entry vs arity) i
    rw [eval_leaf] at restricted
    cases i <;> exact restricted
  equation entry vs arity := by
    have restricted := congrArg (fun x : Value V => x.leaf i) (h.equation entry vs arity)
    simp only [eval_leaf] at restricted
    cases i <;> exact restricted

#print axioms eval_leaf
#print axioms body_value
#print axioms fits_leaf
#print axioms satisfies_leaf

end
end Owe200.ForkSets
