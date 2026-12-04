import FiniteFamilies
import Lean4Lean.Theory.Typing.Strong

namespace Owe200.CoreModel

open Lean4Lean
universe u

/-- Algebraic operations need their function-space laws for finitely
    presented families. Their values away from the domain may differ. -/
structure Laws {D : Type u} (M : Operations D) : Prop where
  sort_mem (n : Nat) : M.mem (M.sort n) (M.sort (n+1))
  irrelevant {p a b} : M.mem p (M.sort 0) → M.mem a p → M.mem b p → a = b
  pi_congr {A : D} {B B' : D → D} : Presented M B → Presented M B' →
    (∀ x, M.mem x A → B x = B' x) → M.pi A B = M.pi A B'
  lam_congr {A : D} {F F' : D → D} : Presented M F → Presented M F' →
    (∀ x, M.mem x A → F x = F' x) → M.lam A F = M.lam A F'
  formation {i j A B} : Presented M B → M.mem A (M.sort i) →
    (∀ x, M.mem x A → M.mem (B x) (M.sort j)) → M.mem (M.pi A B) (M.sort (Lean.Nat.imax i j))
  intro {j A F B} : Presented M F → Presented M B →
    (∀ x, M.mem x A → M.mem (F x) (B x)) → (∀ x, M.mem x A → M.mem (B x) (M.sort j)) →
    M.mem (M.lam A F) (M.pi A B)
  apply {A B f a} : Presented M B → M.mem f (M.pi A B) → M.mem a A → M.mem (M.app f a) (B a)
  beta {A F a} : Presented M F → M.mem a A → M.app (M.lam A F) a = F a
  eta {j A B f} : Presented M B → M.mem f (M.pi A B) →
    (∀ x, M.mem x A → M.mem (B x) (M.sort j)) → M.lam A (fun x => M.app f x) = f

variable {D : Type u} (M : Operations D) (C : Symbols D)

/-- The only per-declaration terms are membership for each closed header
    and equality for each registered closed computation. Neither ranges over
    typing or conversion derivations. -/
structure Satisfies (E : VEnv) : Prop where
  header {n ci} : E.constants n = some ci → ∀ ls : List Nat, ls.length = ci.uvars →
    M.mem (C n ls) (eval M C ls (fun _ => M.sort 0) ci.type)
  equation {d} : E.defeqs d → ∀ ls : List Nat, ls.length = d.uvars →
    eval M C ls (fun _ => M.sort 0) d.lhs = eval M C ls (fun _ => M.sort 0) d.rhs

def Valid (vs : List Nat) (ρ : Values D) (t s A : VExpr) : Prop :=
  eval M C vs ρ t = eval M C vs ρ s ∧ M.mem (eval M C vs ρ t) (eval M C vs ρ A)

private theorem levels_agree {ls rs : List VLevel} (h : List.Forall₂ (· ≈ ·) ls rs) (vs : List Nat) :
    ls.map (fun l => l.eval vs) = rs.map (fun l => l.eval vs) := by
  induction h with
  | nil => rfl
  | cons eq _ ih => simp [VLevel.equiv_def.mp eq vs, ih]

variable {M C} {E : VEnv}

private theorem constant_valid (ord : E.Ordered) (env : Satisfies M C E) {c ci ls rs}
    (hc : E.constants c = some ci) (size : ls.length = ci.uvars) (same : List.Forall₂ (· ≈ ·) ls rs)
    (vs : List Nat) (ρ : Values D) : Valid M C vs ρ (.const c ls) (.const c rs) (ci.type.instL ls) := by
  refine ⟨congrArg (C c) (levels_agree same vs), ?_⟩
  rw [eval_levels, eval_closed M C (ord.closedC hc) _ ρ (fun _ => M.sort 0)]
  exact env.header hc _ (by simpa using size)

private theorem equation_agrees (ord : E.Ordered) (env : Satisfies M C E) {d ls}
    (hd : E.defeqs d) (size : ls.length = d.uvars) (vs : List Nat) (ρ : Values D) :
    eval M C vs ρ (d.lhs.instL ls) = eval M C vs ρ (d.rhs.instL ls) := by
  have closed := ord.closed.2 hd
  rw [eval_levels, eval_levels, eval_closed M C closed.1.1 _ ρ (fun _ => M.sort 0),
    eval_closed M C closed.2.1 _ ρ (fun _ => M.sort 0)]
  exact env.equation hd _ (by simpa using size)

/-- Simultaneous membership and equality, by induction on the upstream
    strengthened judgment, for every valuation of the context. -/
theorem strong_sound (laws : Laws M) (ord : E.Ordered) (env : Satisfies M C E)
    {U Γ t s A} (h : E.IsDefEqStrong U Γ t s A) (vs : List Nat) {ρ : Values D}
    (fits : Fits M C vs Γ ρ) : Valid M C vs ρ t s A := by
  induction h generalizing ρ with
  | bvar lookup _ _ _ => exact ⟨rfl, lookup_member M C lookup fits⟩
  | symm _ ih =>
    obtain ⟨eq, member⟩ := ih fits
    exact ⟨eq.symm, eq ▸ member⟩
  | trans _ _ ih jh => exact ⟨(ih fits).1.trans (jh fits).1, (ih fits).2⟩
  | sortDF _ _ same => exact ⟨congrArg M.sort (VLevel.equiv_def.mp same vs), laws.sort_mem _⟩
  | constDF c _ _ size same _ _ _ _ _ => exact constant_valid ord env c size same vs ρ
  | appDF _ _ _ _ _ _ _ _ _ fn arg _ =>
    obtain ⟨hf, member⟩ := fn fits
    obtain ⟨ha, input⟩ := arg fits
    refine ⟨by simp only [eval, hf, ha], ?_⟩
    rw [eval_inst]
    exact laws.apply (body_presented M C _ vs ρ) member input
  | lamDF _ _ _ _ _ _ _ dom cod _ body _ =>
    have eq := (dom fits).1
    simp only [Valid, eval, ← eq]
    exact ⟨laws.lam_congr (body_presented M C _ vs ρ) (body_presented M C _ vs ρ)
      (fun x hx => (body (fits.extend M C hx)).1),
      laws.intro (body_presented M C _ vs ρ) (body_presented M C _ vs ρ)
        (fun x hx => (body (fits.extend M C hx)).2) (fun x hx => (cod (fits.extend M C hx)).2)⟩
  | forallEDF _ _ _ _ _ dom cod _ =>
    obtain ⟨eq, hA⟩ := dom fits
    simp only [Valid, eval, ← eq, VLevel.eval]
    exact ⟨laws.pi_congr (body_presented M C _ vs ρ) (body_presented M C _ vs ρ)
      (fun x hx => (cod (fits.extend M C hx)).1),
      laws.formation (body_presented M C _ vs ρ) hA (fun x hx => (cod (fits.extend M C hx)).2)⟩
  | defeqDF _ _ _ types terms => exact ⟨(terms fits).1, (types fits).1 ▸ (terms fits).2⟩
  | @beta _ _ _ _ _ b a _ _ _ _ _ _ _ _ _ _ _ arg _ rhs =>
    have eq := (laws.beta (body_presented M C b vs ρ) (arg fits).2).trans (eval_inst M C b a vs ρ).symm
    exact ⟨eq, (congrArg (fun x => M.mem x _) eq).mpr (rhs fits).2⟩
  | eta _ _ _ _ _ _ _ _ _ cod _ fn _ _ =>
    have member := (fn fits).2
    have eq := laws.eta (body_presented M C _ vs ρ) member
      (fun x hx => (cod (fits.extend M C hx)).2)
    simp only [Valid, eval, eval_lift, push]
    exact ⟨eq, eq.symm ▸ member⟩
  | proofIrrel _ _ _ prop left right =>
    exact ⟨laws.irrelevant (prop fits).2 (left fits).2 (right fits).2, (left fits).2⟩
  | extra hd _ size _ _ _ _ _ _ _ _ _ left _ =>
    exact ⟨equation_agrees ord env hd size vs ρ, (left fits).2⟩

/-- The requested Lean4Lean judgment itself. Its reflexive case gives typing. -/
theorem typed_equality_sound (laws : Laws M) (ord : E.Ordered) (env : Satisfies M C E)
    {U Γ t s A} (wf : OnCtx Γ (E.IsType U)) (h : E.IsDefEq U Γ t s A) (vs : List Nat)
    {ρ : Values D} (fits : Fits M C vs Γ ρ) : Valid M C vs ρ t s A :=
  strong_sound laws ord env (h.strong ord wf) vs fits

theorem typing_sound (laws : Laws M) (ord : E.Ordered) (env : Satisfies M C E)
    {U Γ t A} (wf : OnCtx Γ (E.IsType U)) (h : E.HasType U Γ t A) (vs : List Nat)
    {ρ : Values D} (fits : Fits M C vs Γ ρ) : M.mem (eval M C vs ρ t) (eval M C vs ρ A) :=
  (typed_equality_sound laws ord env wf h vs fits).2

#print axioms strong_sound
#print axioms typed_equality_sound
#print axioms typing_sound

end Owe200.CoreModel
