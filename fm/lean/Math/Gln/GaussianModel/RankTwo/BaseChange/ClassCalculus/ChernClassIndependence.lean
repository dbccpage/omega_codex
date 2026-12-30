import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.CostMonotonicity
import Gln.GaussianModel.RankTwo.BaseChange.ChernClass

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {ι κ : Type} [Finite ι] [Finite κ] {Y : (Fun k).Sub ι} {N A N' A' Q : (Fun k).Sub Unit}

theorem cls_submodular (n : S.V.const N) (n' : S.V.const N') (a : S.V.Subsheaf A) (a' : S.V.Subsheaf A')
    (e : exc (N ⊔ N') (A ⊔ A') + exc (N ⊓ N') (A ⊓ A') = exc N A + exc N' A') :
    exc (N ⊔ N') (A ⊔ A') • S.cls (sys (N ⊔ N') (A ⊔ A')) + exc (N ⊓ N') (A ⊓ A') • S.cls (sys (N ⊓ N') (A ⊓ A')) ≼
      exc N A • S.cls (sys N A) + exc N' A' • S.cls (sys N' A') := by
  let C := ![N, N', N ⊔ N', N ⊓ N']
  let B := ![A, A', A ⊔ A', A ⊓ A']
  let q j := ![1, 1, -1, -1] j * exc (C j) (B j)
  have c j : S.V.const (C j) := by fin_cases j <;> dsimp [C] <;> in_class
  have b j : S.V.Subsheaf (B j) := by fin_cases j <;> dsimp [B] <;> in_class
  refine (proj_mono (Varieties.sum_cls_nonneg (𝓕 := S.V.family) (X := fun j _ => sys (C j) (B j)) (q := q) ?_ (fun j z => ?_) (fun _ => tendsto_const_nhds)
    (.of_forall fun _ M m Λ l => ?_) (.of_forall fun _ j => Sys.source_mem_sys.2 (c j)))).congr ?_
  · simp [Fin.sum_univ_four, q, C, B]; linarith
  · exact fixed_sys.2 ⟨c j, (b j).1, (exc_nonneg ..).lt_of_ne' (right_ne_zero_of_mul z), Class.inf _ (subsheaf_const (c j)) (b j)⟩
  · change 0 ≤ ∑ j, q j * (sys (C j) (B j) * M).hull S.V.const Λ
    simp only [q, mul_assoc, Sys.excess_mul_hull_mul (k := S.V.const) (c _) m l, ← mul_div_assoc, ← Finset.sum_div]
    refine div_nonneg ?_ M.rank_nonneg
    simp [Fin.sum_univ_four, C, B]
    linarith [Change.preHull_mul_submodular (k := S.V.const) l N A N' A' M]
  · simp [Fin.sum_univ_four, q, C, B]; abel

theorem cls_congr (n : S.V.const N) (a : S.V.field A) (a' : S.V.field A') (e : N ⊓ A = N ⊓ A') : S.cls (sys N A) = S.cls (sys N A') := by
  have f : S.Fixed (sys N A) ↔ S.Fixed (sys N A') := by simp [fixed_sys, a, a', excess_eq_rank_sub_rank_inf₂, e]
  by_cases x : S.Fixed (sys N A)
  · exact (cls_covers (f.1 x) fun M m Λ l => by simp [Sys.hull_mul_congr n m.source l e]).antisymm
      (cls_covers x fun M m Λ l => by simp [Sys.hull_mul_congr n m.source l e])
  · rw [cls_of_not x, cls_of_not (f.not.1 x)]

theorem chern_eq (A : (Fun k).Sub Unit) : S.chern A = exc ⊤ A • S.cls (sys ⊤ A) := by simp [chern, excess_eq_rank_sub_rank_inf₂]

theorem chern_of_not (a : ¬S.V.Subsheaf A) : S.chern A = 0 := by rw [chern, cls_of_not (by simp [fixed_sys, a]), smul_zero]

theorem nef_chern (A) : Nef (S.chern A) := chern_eq (S := S) A ▸ (nef_cls _).smul (exc_nonneg ..)

namespace Chern

theorem cls_const (n : S.V.const N) (a : S.V.const A) : S.cls (sys N A) = 0 := by
  by_cases p : 0 < exc N A
  · exact (Surf.cls_const (Sys.over_sys.2 ⟨n, a, p⟩)).2
  · exact cls_of_not fun x => p (fixed_sys.1 x).2.2.1

theorem const (a : S.V.const A) : S.chern A = 0 := by rw [chern, cls_const S.V.const.top a, smul_zero]

theorem kernel (n : S.V.const N) (a : S.V.field A) : S.chern (N ⊓ A) = exc N A • S.cls (sys N A) := by
  by_cases s : S.V.Subsheaf (N ⊓ A)
  · rw [chern_eq, cls_congr n a s.1 (by simp)]
    exact IsNefLe.antisymm (by simpa [cls_const, n] using cls_submodular n S.V.const.top s (Class.bot _) (by simp [excess_eq_rank_sub_rank_inf₂]; ring))
      (by simpa [cls_const, n] using cls_submodular S.V.const.top n s (subsheaf_const n) (by simp [excess_eq_rank_sub_rank_inf₂]))
  · rw [chern_of_not s, cls_of_not fun x => s (fixed_sys.1 x).2.2.2, smul_zero]

theorem submodular (a : S.V.Subsheaf A) (a' : S.V.Subsheaf A') : S.chern (A ⊔ A') + S.chern (A ⊓ A') ≼ S.chern A + S.chern A' := by
  simpa only [chern_eq, sup_idem, inf_idem] using cls_submodular S.V.const.top S.V.const.top a a' (by simp [excess_eq_rank_sub_rank_inf₂]; linarith [rk_sup_add_inf A A'])

theorem mul (n : S.V.const N) (n' : S.V.const N') (a : S.V.Subsheaf A) (a' : S.V.Subsheaf A') (i : Indep (N.prod A) (N'.prod A')) :
    S.chern (N ⊓ N' ⊓ (A ⊔ A')) = exc N' A' • S.chern (N ⊓ A) + exc N A • S.chern (N' ⊓ A') := by
  rw [kernel n a.1, kernel n' a'.1, kernel (Class.inf _ n n') (Class.sup _ a.1 a'.1), Cut.excess_inf_sup_of_indep i, ← Cut.sys_mul i]
  obtain z | p := (exc_nonneg N A).eq_or_lt
  · simp [← z]
  obtain z | p' := (exc_nonneg N' A').eq_or_lt
  · simp [← z]
  rw [cls_mul (fixed_sys.2 ⟨n, a.1, p, Class.inf _ (subsheaf_const n) a⟩) (fixed_sys.2 ⟨n', a'.1, p', Class.inf _ (subsheaf_const n') a'⟩)]
  module

theorem sup (a : S.V.Subsheaf A) (a' : S.V.Subsheaf A') (i : Indep A A') : S.chern (A ⊔ A') = (1 - rk A') • S.chern A + (1 - rk A) • S.chern A' := by
  simpa [excess_eq_rank_sub_rank_inf₂] using mul S.V.const.top S.V.const.top a a' (by sites)

theorem inf_const (a : S.V.Subsheaf A) (q : S.V.const Q) (i : Indep A Q) : S.chern (A ⊓ Q) = rk Q • S.chern A := by
  simpa [const S.V.const.bot, inf_comm A] using mul S.V.const.top q a (Class.bot _) (by sites)

theorem smul_chern_le_smul_chern_for_cost {s t : ℝ} (h : ∀ c, Change.IsMultiplicativeRankFunctionalCost S.V S.V.Subsheaf c → s * c A ≤ t * c A') : s • S.chern A ≼ t • S.chern A' := by
  have key (f : S.SystemClass₂ →ₗ[ℝ] ℝ) (m : ∀ {α β}, α ≼ β → f α ≤ f β) : f (s • S.chern A) ≤ f (t • S.chern A') := by
    simpa using h (fun A => f (S.chern A)) ⟨fun _ _ _ => subsheaf_const, fun A => by simpa using m (nef_chern A).nonneg, fun q => by simp [const q],
      fun a b => by simpa using m (submodular a b), fun a q i => by simp [sup a (subsheaf_const q) i, const q]⟩
  exact ⟨fun i => key (.proj i ∘ₗ .fst ..) (·.fst i), fun {γ} n => key (dotL γ).toLinearMap (·.dot n)⟩

theorem poles_eq {Φ} (p : IsPacking Φ) (c : S.V.const Φ) (y : S.V.Subsheaf Y) (i : Indep Y Φ) : S.poles Y = (Nat.card ι : ℝ) • S.chern (pack Φ Y) := by
  have h : ∃ Φ, IsPacking Φ ∧ S.V.const Φ ∧ Indep Y Φ := ⟨Φ, p, c, i⟩
  have ⟨q, d, j⟩ := h.choose_spec
  unfold poles
  rw [dite_eq_left_of_eq_true (eq_true ⟨y, h⟩)]
  exact (smul_chern_le_smul_chern_for_cost fun _ k => by rw [k.pack_congr y p q c d i j]).antisymm (smul_chern_le_smul_chern_for_cost fun _ k => by rw [k.pack_congr y p q c d i j])

end Chern

end RankTwoForms.Surf
