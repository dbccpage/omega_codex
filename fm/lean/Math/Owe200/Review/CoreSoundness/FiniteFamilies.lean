import CoreEvaluation

namespace Owe200.CoreModel

open Lean4Lean
universe u

/-- A finite expression in the semantic operations with individual values
    as parameters. An external function is never a parameter of a template. -/
inductive Template (D : Type u) where
  | var (index : Nat)
  | param (value : D)
  | app (fn arg : Template D)
  | lam (domain body : Template D)
  | pi (domain body : Template D)

variable {D : Type u} (M : Operations D)

def Template.value (ρ : Values D) : Template D → D
  | .var i => ρ i
  | .param d => d
  | .app f a => M.app (Template.value ρ f) (Template.value ρ a)
  | .lam A b => M.lam (Template.value ρ A) (fun x => Template.value (push x ρ) b)
  | .pi A b => M.pi (Template.value ρ A) (fun x => Template.value (push x ρ) b)

def Template.scoped (n : Nat) : Template D → Prop
  | .var i => i < n
  | .param _ => True
  | .app f a => f.scoped n ∧ a.scoped n
  | .lam A b | .pi A b => A.scoped n ∧ b.scoped (n+1)

def Presented (f : D → D) : Prop :=
  ∃ t : Template D, t.scoped 1 ∧ ∀ x, t.value M (push x (fun _ => M.sort 0)) = f x

variable (C : Symbols D)

/-- Resolve all variables outside the retained binders to individual values
    from the supplied valuation. The resulting finite tree records precisely
    the constants and parameters that this occurrence uses. -/
def specialize (vs : List Nat) (ρ : Values D) (n : Nat) : VExpr → Template D
  | .bvar i => if i < n then .var i else .param (ρ (i-n))
  | .sort l => .param (M.sort (l.eval vs))
  | .const c ls => .param (C c (ls.map (fun l => l.eval vs)))
  | .app f a => .app (specialize vs ρ n f) (specialize vs ρ n a)
  | .lam A b => .lam (specialize vs ρ n A) (specialize vs ρ (n+1) b)
  | .forallE A b => .pi (specialize vs ρ n A) (specialize vs ρ (n+1) b)

theorem specialize_scoped (t : VExpr) (vs : List Nat) (ρ : Values D) (n : Nat) :
    (specialize M C vs ρ n t).scoped n := by
  induction t generalizing n with
  | bvar i => by_cases h : i < n <;> simp [specialize, Template.scoped, h]
  | sort | const => trivial
  | app _ _ ih jh => exact ⟨ih _, jh _⟩
  | lam _ _ ih jh | forallE _ _ ih jh => exact ⟨ih _, jh _⟩

private def prefixValues : List D → Values D → Values D
  | [], ρ => ρ
  | x::xs, ρ => push x (prefixValues xs ρ)

private theorem prefix_lookup (xs : List D) (ρ τ : Values D) (i : Nat) :
    prefixValues xs ρ i = if i < xs.length then prefixValues xs τ i else ρ (i-xs.length) := by
  induction xs generalizing i with
  | nil => simp [prefixValues]
  | cons x xs ih => cases i <;> simp [prefixValues, push, ih, Nat.succ_lt_succ_iff]

private theorem specialized_value (t : VExpr) (vs : List Nat) (ρ τ : Values D) (xs : List D) :
    (specialize M C vs ρ xs.length t).value M (prefixValues xs τ) = eval M C vs (prefixValues xs ρ) t := by
  induction t generalizing xs with
  | bvar i =>
    rw [eval, prefix_lookup xs ρ τ i]
    by_cases h : i < xs.length <;> simp [specialize, h, Template.value]
  | sort | const => rfl
  | app f a ih jh => simp only [specialize, Template.value, eval, ih, jh]
  | lam A b ih jh | forallE A b ih jh =>
    simp only [specialize, Template.value, eval, ih]
    congr 1
    funext x
    exact jh (x :: xs)

theorem body_presented (b : VExpr) (vs : List Nat) (ρ : Values D) :
    Presented M (fun x => eval M C vs (push x ρ) b) :=
  ⟨specialize M C vs ρ 1 b, specialize_scoped M C b vs ρ 1,
    fun x => specialized_value M C b vs ρ (fun _ => M.sort 0) [x]⟩

#print axioms specialize_scoped
#print axioms body_presented

end Owe200.CoreModel
