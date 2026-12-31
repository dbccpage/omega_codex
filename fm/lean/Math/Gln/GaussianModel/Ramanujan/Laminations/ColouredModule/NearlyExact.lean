import Mathlib

noncomputable section

namespace RamanujanBound.Start

open Filter Finset
open Module (finrank)

variable {k : Type} [Field k]

theorem exists_homotopy {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : ∀ b, g b = 0 → ∃ a, f a = b) : ∃ (u : B →ₗ[k] A) (v : C →ₗ[k] B), ∀ b, f (u b) + v (g b) = b := by
  obtain ⟨u, hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨v, hv⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨u, rfl⟩ := u.exists_extend
  obtain ⟨v, rfl⟩ := v.exists_extend
  refine ⟨u ∘ₗ (.id - v ∘ₗ g), v, fun b => ?_⟩
  obtain ⟨a, e⟩ := h (b - v (g b)) (by rw [map_sub, sub_eq_zero]; exact congr(($hv ⟨g b, b, rfl⟩).1).symm)
  exact add_eq_of_eq_sub (show f (u (b - v (g b))) = _ from e ▸ congr(($hu ⟨f a, a, rfl⟩).1))

theorem exists_kernels {A Z : ℕ → Type} [∀ e, AddCommGroup (A e)] [∀ e, Module k (A e)] [∀ e, AddCommGroup (Z e)] [∀ e, Module k (Z e)]
    [∀ e, Module.Finite k (Z e)] {P : ∀ e, A e → Prop} (H : ∀ᶠ e in atTop, ∃ z : A e →ₗ[k] Z e, ∀ m, z m = 0 → P e m) (zero : ∀ e, P e 0) :
    ∃ K : ∀ e, Submodule k (A e), (∀ᶠ e in atTop, finrank k (_ ⧸ K e) ≤ finrank k (Z e)) ∧ ∀ e, ∀ m ∈ K e, P e m := by
  obtain ⟨z, H⟩ := skolem.1 H
  obtain ⟨n, H⟩ := eventually_atTop.1 H
  refine ⟨fun e => if n ≤ e then (z e).ker else ⊥, eventually_atTop.2 ⟨n, fun e l => ?_⟩, fun e m h => ?_⟩
  · beta_reduce; rw [ite_eq_left l, (z e).quotKerEquivRange.finrank_eq]; exact Submodule.finrank_le _
  · beta_reduce at h; split_ifs at h with l
    exacts [H e l m h, (Submodule.mem_bot k).1 h ▸ zero e]

variable (k) {G : Type} (H : ℕ → G → Type) [∀ e a, AddCommGroup (H e a)] [∀ e a, Module k (H e a)] (P : G → Type) [∀ a, AddCommGroup (P a)]

structure Parts where
  part (a b : G) : (∀ e, H e a →ₗ[k] H e b) →+ P a →+ P b
  part_id (a w) : part a a (fun _ => .id) w = w
  part_part {a b c} (l m w) : part b c m (part a b l w) = part a c (fun e => m e ∘ₗ l e) w

namespace Parts

variable {k H P} (S : Parts k H P) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {d : ι → G} {q : κ → G} {r : μ → G} {b : G}

open Classical in
def row (l : ∀ e, (∀ i, H e (d i)) →ₗ[k] H e b) (w : ∀ i, P (d i)) : P b := ∑ i, S.part _ _ (fun e => l e ∘ₗ .single k (fun i => H e (d i)) i) (w i)

theorem row_row (l : ∀ e, (∀ i, H e (d i)) →ₗ[k] ∀ j, H e (q j)) (m : ∀ e, (∀ j, H e (q j)) →ₗ[k] H e b) (w) :
    S.row m (fun j => S.row (fun e => .proj j ∘ₗ l e) w) = S.row (fun e => m e ∘ₗ l e) w := by
  classical
  simp only [row, map_sum, part_part]
  refine sum_comm.trans (sum_congr rfl fun i _ => ?_)
  rw [← AddMonoidHom.finsetSum_apply, ← map_sum]
  refine congrArg (S.part _ _ · _) (funext fun e => LinearMap.ext fun x => ?_)
  simp only [Finset.sum_apply, LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum]
  exact congrArg _ (univ_sum_single _)

theorem row_add (l m : ∀ e, (∀ i, H e (d i)) →ₗ[k] H e b) (w) : S.row (fun e => l e + m e) w = S.row l w + S.row m w := by
  simp only [row, ← sum_add_distrib, ← AddMonoidHom.add_apply, ← map_add]; rfl

theorem row_proj (j : κ) (w : ∀ j, P (q j)) : S.row (fun e => .proj (φ := fun j => H e (q j)) j) w = w j := by
  classical
  rw [row, Fintype.sum_eq_single j fun i h => ?_]
  · simp only [LinearMap.proj_comp_single_same, part_id]
  · simp only [LinearMap.proj_comp_single_ne _ _ _ _ h.symm]; exact congr($((S.part _ _).map_zero) _)

theorem exact [∀ e a, Module.Finite k (H e a)] (f : ∀ e, (∀ i, H e (d i)) →ₗ[k] ∀ j, H e (q j)) (g : ∀ e, (∀ j, H e (q j)) →ₗ[k] ∀ l, H e (r l))
    {Z : ℕ → Type} [∀ e, AddCommGroup (Z e)] [∀ e, Module k (Z e)] [∀ e, Module.Finite k (Z e)]
    (small : ∀ (Y : ℕ → Type) [∀ e, AddCommGroup (Y e)] [∀ e, Module k (Y e)] [∀ e, Module.Finite k (Y e)],
      (∀ᶠ e in atTop, finrank k (Y e) ≤ finrank k (Z e)) →
        ∀ a b (l : ∀ e, H e a →ₗ[k] Y e) (m : ∀ e, Y e →ₗ[k] H e b) w, S.part a b (fun e => m e ∘ₗ l e) w = 0)
    (h : ∀ᶠ e in atTop, ∃ z : (∀ j, H e (q j)) →ₗ[k] Z e, ∀ m, z m = 0 → g e m = 0 → ∃ n, f e n = m) (w : ∀ j, P (q j))
    (z : ∀ l : μ, S.row (fun e => .proj l ∘ₗ g e) w = 0) : ∃ v : ∀ i, P (d i), ∀ j : κ, S.row (fun e => .proj j ∘ₗ f e) v = w j := by
  classical
  obtain ⟨K, few, h⟩ := exists_kernels h fun _ _ => ⟨0, map_zero _⟩
  choose u v h using fun e => exists_homotopy (f e) ((g e).prod (K e).mkQ) fun m a =>
    h e m ((Submodule.Quotient.mk_eq_zero _).1 congr($(a).2)) congr($(a).1)
  refine ⟨fun i => S.row (fun e => .proj i ∘ₗ u e) w, fun j => ?_⟩
  have a : S.row (fun e => (.proj j ∘ₗ v e ∘ₗ .inl ..) ∘ₗ g e) w = 0 := by rw [← row_row, row]; simp [z]
  have b : S.row (fun e => (.proj j ∘ₗ v e ∘ₗ .inr ..) ∘ₗ (K e).mkQ) w = 0 := sum_eq_zero fun i _ =>
    small (fun e => _ ⧸ K e) few _ _ (fun e => (K e).mkQ ∘ₗ .single k (fun j => H e (q j)) i) (fun e => .proj j ∘ₗ v e ∘ₗ .inr ..) _
  refine .trans ((add_eq_left.2 b).trans (add_eq_left.2 a)).symm ?_
  rw [row_row, ← row_add, ← row_add, ← S.row_proj j w]
  refine congrArg (S.row · w) (funext fun e => LinearMap.ext fun m => .trans ?_ (congrFun (h e m) j))
  rw [← Prod.fst_add_snd ((g e).prod (K e).mkQ m), map_add, ← add_assoc]; rfl

end Parts

end RamanujanBound.Start
