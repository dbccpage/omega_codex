import Mathlib

namespace AutomorphicGLn.Family.Spectral.Poincare
open Matrix Module

variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ)

structure Leads {ι : Type} [LinearOrder ι] (s : ι → E) (j : ι) : Prop where
  eq : s j = 1
  le (l) : v (s l) ≤ 1
  lt : ∀ l < j, v (s l) < 1

theorem exists_leads {ι : Type} [LinearOrder ι] [Fintype ι] {s : ι → E} (h : s ≠ 0) :
    ∃ j, Leads v ((s j)⁻¹ • s) j := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image .univ (fun l => v (s l)) ⟨i, by simp⟩
  obtain ⟨j, hj, min⟩ := Finset.exists_min_image {l | v (s l) = v (s m)} id ⟨m, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id, forall_const] at hj min hm
  have pos : 0 < v (s j) := hj ▸ (v.pos_iff.2 hi).trans_le (hm i)
  refine ⟨j, inv_mul_cancel₀ (v.pos_iff.1 pos), fun l => ?_, fun l hl => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_one₀ pos, hj]
    exact hm l
  · rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_lt_one₀ pos, hj]
    exact (hm l).lt_of_ne fun e => (min l e).not_gt hl

theorem finrank_le_leads {ι : Type} [LinearOrder ι] [Fintype ι] (S : Submodule E (ι → E)) :
    finrank E S ≤ {j | ∃ s ∈ S, Leads v s j}.ncard := by
  classical
  set A := {j | ∃ s ∈ S, Leads v s j}
  have inj : Function.Injective (LinearMap.funLeft E E (Subtype.val : A → ι) ∘ₗ S.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun s hs => Subtype.ext (by_contra fun ne => ?_)
    obtain ⟨j, hj⟩ := exists_leads v (s := s.1) ne
    have : s.1 j = 0 := congrFun hs ⟨j, _, S.smul_mem _ s.2, hj⟩
    simpa [this] using hj.eq
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at this

theorem exists_adjacent {n : ℕ} (S C : Submodule E (Fin (n + 1) → E)) (orth : ∀ s ∈ S, ∀ c ∈ C, s ⬝ᵥ c = 0)
    (hS : 0 < finrank E S) (hC : 0 < finrank E C) (dim : n + 1 ≤ finrank E S + finrank E C) :
    ∃ i : Fin (n + 1), (∃ c ∈ C, Leads (ι := (Fin (n + 1))ᵒᵈ) v c i) ∧ ∃ s ∈ S, Leads v s (i + 1) := by
  set A := {j | ∃ s ∈ S, Leads v s j}
  set B : Set (Fin (n + 1)) := {i | ∃ c ∈ C, Leads (ι := (Fin (n + 1))ᵒᵈ) v c i}
  have hA : finrank E S ≤ A.ncard := finrank_le_leads v S
  have hB : finrank E C ≤ B.ncard := finrank_le_leads (ι := (Fin (n + 1))ᵒᵈ) v C
  have disj : Disjoint A B := by
    refine Set.disjoint_left.2 ?_
    rintro j ⟨s, hs, ls⟩ ⟨c, hc, lc⟩
    have one : v (s j * c j) = 1 := by rw [ls.eq, show c j = 1 from lc.eq, one_mul, map_one]
    have := v.map_sum_eq_of_lt (s := .univ) (f := fun l => s l * c l) (Finset.mem_univ j) fun l hl => by
      rw [one, map_mul]
      rcases lt_or_gt_of_ne (by simpa using hl : l ≠ j) with h | h
      · exact (mul_le_of_le_one_right' (lc.le l)).trans_lt (ls.lt l h)
      · exact (mul_le_of_le_one_left' (ls.le l)).trans_lt (lc.lt l h)
    rw [one, show ∑ l, s l * c l = 0 from orth s hs c hc] at this
    simp at this
  have all : A ∪ B = .univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
    rw [Set.ncard_union_eq disj, Set.ncard_univ, Nat.card_fin]; omega)
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (s := A) (by omega)
  obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (s := B) (by omega)
  by_contra no
  have step (i) (hi : i ∈ B) : i + 1 ∈ B := (Set.eq_univ_iff_forall.1 all (i + 1)).resolve_left fun h => no ⟨i, hi, h⟩
  have (l : Fin (n + 1)) : b + l ∈ B := by
    induction l using Fin.induction with
    | zero => simpa using hb
    | succ l ih => simpa [add_assoc] using step _ ih
  exact Set.disjoint_left.1 disj ha (by simpa using this (a - b))

def trace {R : Type} [CommRing R] {n : ℕ} (p : R) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : R :=
  ∑ i : Fin n, X i.castSucc i.succ + p * X (.last n) 0

theorem exists_smul_vecMulVec {n : ℕ} {p : E} (p0 : p ≠ 0) (hp : ∀ x, v x < 1 ↔ v x ≤ v p) {c s : Fin (n + 1) → E}
    {i : Fin (n + 1)} (lc : Leads (ι := (Fin (n + 1))ᵒᵈ) v c i) (ls : Leads v s (i + 1)) :
    ∃ a : E, (∀ l m, v ((a • vecMulVec c s) l m) ≤ 1) ∧ (∀ l m, m ≤ l → v ((a • vecMulVec c s) l m) < 1) ∧
      v (trace p⁻¹ (a • vecMulVec c s) - 1) < 1 := by
  have le (l m) : v (c l * s m) ≤ 1 := by rw [map_mul]; exact mul_le_one' (lc.le l) (ls.le m)
  have ci : c i = 1 := lc.eq
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.last_add_one] at ls
    have lt (l m) : v ((p • vecMulVec c s) l m) < 1 := by
      rw [Matrix.smul_apply, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_right' (le l m)).trans_lt ((hp p).2 le_rfl)
    refine ⟨p, fun l m => (lt l m).le, fun l m _ => lt l m, ?_⟩
    rw [trace, show p⁻¹ * (p • vecMulVec c s) (.last n) 0 = 1 by simp [vecMulVec_apply, ci, ls.eq, p0], add_sub_cancel_right]
    exact v.map_sum_lt one_ne_zero fun l _ => lt _ _
  | cast i =>
    rw [Fin.coeSucc_eq_succ] at ls
    have lt (l m : Fin (n + 1)) (h : i.1 < l.1 ∨ m.1 < i.1 + 1) : v (c l * s m) < 1 := by
      rw [map_mul]
      rcases h with h | h
      · exact (mul_le_of_le_one_right' (ls.le m)).trans_lt (lc.lt l h)
      · exact (mul_le_of_le_one_left' (lc.le l)).trans_lt (ls.lt m h)
    refine ⟨1, ?_⟩
    simp only [one_smul, trace, vecMulVec_apply]
    refine ⟨le, fun l m h => lt l m (by omega), ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ci, ls.eq, one_mul, add_assoc, add_sub_cancel_left]
    refine v.map_add_lt (v.map_sum_lt one_ne_zero fun l hl => lt _ _ ?_) ?_
    · have := Finset.ne_of_mem_erase hl
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    · rw [← mul_assoc, map_mul]
      refine (mul_le_of_le_one_left' ?_).trans_lt (ls.lt 0 i.succ_pos)
      rw [map_mul, map_inv₀, inv_mul_le_one₀ (v.pos_iff.2 p0), ← hp]
      exact lc.lt (Fin.last n) i.castSucc_lt_last

theorem exists_conj_radical {n r : ℕ} {p : E} (p0 : p ≠ 0) (hp : ∀ x, v x < 1 ↔ v x ≤ v p) (h0 : 0 < r) (hr : r < n + 1)
    (g : GL (Fin (n + 1)) E) : ∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) E,
      (∀ l m : Fin (n + 1), ¬(l < r ∧ r ≤ m) → (g⁻¹.1 * X * g.1) l m = 0) ∧
      (∀ l m, v (X l m) ≤ 1) ∧ (∀ l m, m ≤ l → v (X l m) < 1) ∧ v (trace p⁻¹ X - 1) < 1 := by
  let f₁ := LinearMap.funLeft E E (Subtype.val : {l : Fin (n + 1) // l < r} → _) ∘ₗ g.1.vecMulLinear
  let f₂ := LinearMap.funLeft E E (Subtype.val : {l : Fin (n + 1) // ¬l < r} → _) ∘ₗ g⁻¹.1.mulVecLin
  have k₁ (s) (hs : s ∈ LinearMap.ker f₁) (l : Fin (n + 1)) (hl : l < r) : (s ᵥ* g.1) l = 0 := congrFun hs ⟨l, hl⟩
  have k₂ (c) (hc : c ∈ LinearMap.ker f₂) (l : Fin (n + 1)) (hl : ¬l < r) : (g⁻¹.1 *ᵥ c) l = 0 := congrFun hc ⟨l, hl⟩
  have d₁ := f₁.finrank_range_add_finrank_ker
  have d₂ := f₂.finrank_range_add_finrank_ker
  have r₁ := (LinearMap.range f₁).finrank_le
  have r₂ := (LinearMap.range f₂).finrank_le
  simp only [finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_fin_lt_of_le hr.le, Fintype.card_fin]
    at d₁ d₂ r₁ r₂
  obtain ⟨i, ⟨c, hc, lc⟩, s, hs, ls⟩ := exists_adjacent v (LinearMap.ker f₁) (LinearMap.ker f₂) (fun s hs c hc => by
    have : s ⬝ᵥ c = (s ᵥ* g.1) ⬝ᵥ (g⁻¹.1 *ᵥ c) := by rw [dotProduct_mulVec, vecMul_vecMul, g.mul_inv, vecMul_one]
    refine this.trans (Finset.sum_eq_zero fun l _ => ?_)
    by_cases h : l < r
    · rw [k₁ s hs l h, zero_mul]
    · rw [k₂ c hc l h, mul_zero]) (by omega) (by omega) (by omega)
  obtain ⟨a, ha⟩ := exists_smul_vecMulVec v p0 hp lc ls
  refine ⟨_, fun l m h => ?_, ha⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, Matrix.smul_apply, vecMulVec_apply]
  rcases not_and_or.1 h with h | h
  · rw [k₂ c hc l h, zero_mul, smul_zero]
  · rw [k₁ s hs m (by omega), mul_zero, smul_zero]

end AutomorphicGLn.Family.Spectral.Poincare
