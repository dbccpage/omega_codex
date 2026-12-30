import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.InnerSymmetries02

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations Lin.Sub
open GaussianFoundations.Laurent (Op)
open scoped BigOperators

variable {N : Lin} {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ]

variable (N α) in
abbrev power : Lin where
  M := α → N.M
  IsSub {ι} A := ∃ X : N.Sub (ι × α), ∀ x, x ∈ A ↔ (fun p => x p.1 p.2) ∈ X
  top := ⟨⊤, by simp⟩
  inf := fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X ⊓ Y, by simp [h, k]⟩
  map f _ := fun ⟨X, h⟩ => ⟨X.map (Subquot.mat α f), fun y => by
    have e (x : _ → α → N.M) (k a) : f.app (x · a) k = f.app x k a := f.app_natural (Pi.evalAddMonoidHom _ a) x k
    simp only [AddSubgroup.mem_map, mem_map, h, funext_iff, Subquot.mat_app, ← e, Prod.forall]
    exact (Equiv.curry ..).surjective.exists⟩
  comap f _ := fun ⟨X, h⟩ => ⟨X.comap (Subquot.mat α f), fun x => by
    have e (k a) : f.app (x · a) k = f.app x k a := f.app_natural (Pi.evalAddMonoidHom _ a) x k
    simp [h, e]⟩

namespace Power

def flat (X : (power N α).Sub ι) : N.Sub (ι × α) := X.isSub.choose

omit [Finite ι] in
@[simp] theorem mem_flat {X : (power N α).Sub ι} {x} : x ∈ flat X ↔ (fun i a => x (i, a)) ∈ X := (X.isSub.choose_spec fun i a => x (i, a)).symm

def curry (X : N.Sub (ι × α)) : (power N α).Sub ι := ⟨X.group.comap (.mk' (fun x p => x p.1 p.2) fun _ _ => rfl), X, fun _ => .rfl⟩

omit [Finite ι] in
@[simp] theorem mem_curry {X : N.Sub (ι × α)} {x} : x ∈ curry X ↔ (fun p => x p.1 p.2) ∈ X := .rfl

def sum (P : α → N.Sub Unit) : (power N α).Sub Unit := curry ((diag P).right Unit)

@[simp] theorem mem_sum {P : α → N.Sub Unit} {x} : x ∈ sum P ↔ ∀ a, (fun _ => x () a) ∈ P a := by simp [sum, Unique.forall_iff]

def op (r : Op N) (e : α → α) : Op (power N α) := ⟨AddMonoidHom.mk' (fun x a => r (x (e a))) fun _ _ => by ext; simp,
  curry (inter fun a => r.graph.comap (.pull (Sum.elim (.inl ·, e a) (.inr ·, a)))), fun v w => by
    simp [Lin.Sub.Rel, mem_graph, funext_iff, Unique.forall_iff]; rfl⟩

@[simp] theorem op_apply (r : Op N) (e : α → α) (x a) : op r e x a = r (x (e a)) := rfl

variable (α) in
def hom : Op N →+* Op (power N α) := ⟨⟨⟨(op · id), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem hom_apply (r : Op N) (x a) : hom α r x a = r (x a) := rfl

variable (P Q : α → N.Sub Unit) (r : Op N)

theorem sum_inf : sum P ⊓ sum Q = sum fun a => P a ⊓ Q a := by ext; simp [forall_and]

theorem sum_sup : sum P ⊔ sum Q = sum fun a => P a ⊔ Q a := by
  ext x; simp only [mem_sum, Lin.Sub.mem_sup]
  refine ⟨fun ⟨a, p, b, q, e⟩ k => ⟨_, p k, _, q k, e ▸ rfl⟩, fun h => ?_⟩
  choose a p b q e using h
  exact ⟨fun _ k => a k (), p, fun _ k => b k (), q, funext₂ fun _ k => congrFun (e k) ()⟩

theorem image_sum : (toMap (hom α r)).image (sum P) = sum fun a => (toMap r).image (P a) := by
  ext; simp [Laurent.exists_unit_fun, funext_iff, Unique.forall_iff, Classical.skolem, forall_and]; rfl

theorem ker_hom : (hom α r).ker = sum fun _ => r.ker := by ext; simp [funext_iff]; rfl

variable [Ranked N] [Nonempty α]

instance : Ranked (power N α) := .of (fun X => rk (flat X) / Fintype.card α) (by rw [show flat (⊤ : (power N α).Sub Unit) = ⊤ by ext; simp]; simp)
  (fun f X => by
    have e (x : _ → α → N.M) (k a) : f.app x k a = f.app (x · a) k := (f.app_natural (Pi.evalAddMonoidHom _ a) x k).symm
    rw [← add_div, ← rk_exact (Subquot.mat α f) (flat X)]; congr 3 <;> ext <;> simp [funext_iff, e]
    exacts [fun _ => .rfl, (Equiv.curry ..).surjective.exists])
  fun {_} _ X Y l => div_lt_div_of_pos_right (rk_strictMono (lt_of_le_not_ge (fun _ m => mem_flat.2 (l.le (mem_flat.1 m)))
    fun h => l.not_ge fun x m => mem_flat.1 (@h (fun p => x p.1 p.2) (mem_flat.2 m)))) (by positivity)

theorem rk_sum : rk (sum P) = 𝔼 a, rk (P a) := by
  rw [show rk (sum P) = rk (flat (sum P)) / Fintype.card α from dite_eq_left (c := Finite Unit) inferInstance,
    show flat (sum P) = (diag P).right Unit by ext; simp [Unique.forall_iff], Fintype.expect_eq_sum_div_card]; simp [diag]

theorem excess_sum_eq_expect : exc (sum P) (sum Q) = 𝔼 a, exc (P a) (Q a) := by simp [excess_eq_rank_sub_rank_inf₂, sum_inf, rk_sum, Finset.expect_sub_distrib]

theorem dist_sum : dist (sum P) (sum Q) = 𝔼 a, dist (P a) (Q a) := by simp [dist_eq_excess_add_excess, excess_sum_eq_expect, Finset.expect_add_distrib]

end Power

end SteinbergRankThree.Bundles.DeFinettiTheory
