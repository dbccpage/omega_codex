import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Casimir.MonomialMatrices
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Casimir.IntegralBasis

noncomputable section
namespace SteinbergForms.Lam.Casimir
variable {𝔪 : ℕ}
open Finset Matrix

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {n : ℕ}

theorem sum_total (e : Mono 𝔪 d) : ∑ a, total e a = ∑ j, d j := sum_comm.trans (sum_congr rfl fun j _ => (e j).2)

theorem MonomialExponent₂.le (e : MonomialExponent₂ 𝔪 n) (a) : e.1 a ≤ n := (single_le_sum (by simp) (mem_univ a)).trans e.2.le

def mean (𝔪 : ℕ) (d : ι → ℕ) : ℝ := (∑ j, d j : ℕ) / (𝔪 + 1)

theorem sum_sq_total (e : Mono 𝔪 d) : (∑ a, total e a ^ 2 : ℕ) = (𝔪 + 1) * mean 𝔪 d ^ 2 + ∑ a, (total e a - mean 𝔪 d) ^ 2 := by
  have k : ∑ a, (total e a : ℝ) = (𝔪 + 1) * mean 𝔪 d := by rw [mean, ← sum_total e]; push_cast; field_simp
  simp [sub_sq, sum_add_distrib, ← sum_mul, ← mul_sum, k]; ring

def MonomialExponent₂.turn (a b : Fin (𝔪 + 1)) : Equiv.Perm (MonomialExponent₂ 𝔪 n) := (Equiv.arrowCongr (Equiv.swap a b) (.refl ℕ)).subtypeEquiv fun e => by
  simp [Equiv.sum_comp (Equiv.swap a b) e]

variable [DecidableEq ι]

theorem variance_le (le : ∀ j, d j ≤ n) (a) : ∑ e : Mono 𝔪 d, (total e a - mean 𝔪 d) ^ 2 ≤ Fintype.card (Mono 𝔪 d) * (Fintype.card ι * n ^ 2) := by
  let x (e : Mono 𝔪 d) (j) (a) : ℝ := (e j).1 a - d j / (𝔪 + 1)
  have cross {i j} (ne : j ≠ i) : ∑ e, x e i a * x e j a = 0 := by
    have all (b) : ∑ e, x e i a * x e j b = ∑ e, x e i a * x e j a :=
      Fintype.sum_equiv (.piCongrRight fun k => if k = j then MonomialExponent₂.turn a b else .refl _) _ _ fun e => by simp [x, ne.symm, MonomialExponent₂.turn]
    have z : ∑ b, ∑ e, x e i a * x e j b = 0 := sum_comm.trans (sum_eq_zero fun e _ => by
      simp [← mul_sum, x, ← Nat.cast_sum, (e j).2, mul_div_cancel₀, Nat.cast_add_one_ne_zero])
    rw [sum_congr rfl fun b _ => all b] at z; simpa [Nat.cast_add_one_ne_zero] using z
  have s (e : Mono 𝔪 d) : total e a - mean 𝔪 d = ∑ j, x e j a := by simp [x, total, mean, sum_div]
  simp only [s, sq, sum_mul_sum]
  rw [sum_comm, mul_left_comm, ← nsmul_eq_mul, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ => ?_
  rw [sum_comm, Fintype.sum_eq_single i fun j => cross]
  refine sum_le_card_nsmul _ _ _ fun e _ => ?_
  have p : ((e i).1 a : ℝ) ≤ d i := mod_cast (e i).le a
  have q : (d i : ℝ) ≤ n := mod_cast le i
  have r : (0 : ℝ) ≤ (e i).1 a := by positivity
  have u : (0 : ℝ) ≤ d i / (𝔪 + 1) := by positivity
  have v : (d i / (𝔪 + 1) : ℝ) ≤ d i := div_le_self (by simp) (by simp)
  simp only [← sq, x]; apply sq_le_sq' <;> linarith

theorem exists_trace (K : Type) [Field K] (le : ∀ j, d j ≤ n) : ∃ T : ℕ, (cas (lieMat 𝔪 K d)).trace = T ∧
    T - Fintype.card (Mono 𝔪 d) * ((𝔪 + 1) * mean 𝔪 d ^ 2) ≤ (𝔪 + 1) * (2 * 𝔪 + 3) * (Fintype.card (Mono 𝔪 d) * (Fintype.card ι * n ^ 2)) := by
  refine ⟨_, (sum_congr rfl fun e _ => casimir_diag e).trans (Nat.cast_sum ..).symm, ?_⟩
  have k (e : Mono 𝔪 d) (a b) : ∑ j, (e j).1 a * ((e j).1 b + 1) ≤ Fintype.card ι * (2 * n ^ 2) :=
    sum_le_card_nsmul _ _ _ fun j _ => by grw [(e j).le a, (e j).le b, le j]; nlinarith [Nat.le_self_pow two_ne_zero n]
  have l (e : Mono 𝔪 d) : (∑ a, ∑ b, if a = b then total e a ^ 2 else ∑ j, (e j).1 a * ((e j).1 b + 1)) ≤
      ∑ a, total e a ^ 2 + ∑ _ : Fin (𝔪 + 1), ∑ _ : Fin (𝔪 + 1), Fintype.card ι * (2 * n ^ 2) := by
    rw [← sum_add_distrib]; gcongr with a
    rw [← Fintype.sum_ite_eq a fun _ => total e a ^ 2, ← sum_add_distrib]; gcongr with b; split_ifs <;> simp [k]
  grw [sum_le_sum fun e _ => l e, Nat.cast_sum]
  simp only [Nat.cast_add, sum_sq_total]
  have v := sum_le_sum (s := univ) fun a _ => variance_le (𝔪 := 𝔪) le a
  rw [sum_comm] at v
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin] at v ⊢; push_cast at v ⊢
  linarith

variable [SteinbergRankThree.Datum]

def Balanced (P : Mono 𝔪 d → ℚ_[ℓ]) (t : ℝ) : Prop := ∀ e, P e ≠ 0 → ∀ a, |total e a - mean 𝔪 d| ≤ t

variable {h : ℝ} (pos : 0 < h) (big : (𝔪 + 1) * (2 * 𝔪 + 3) ≤ h ^ 3 * Fintype.card ι) (le : ∀ j, d j ≤ n)
include pos big le

theorem IsRep.exists_balanced {E : Fin (𝔪 + 1) → Fin (𝔪 + 1) → Matrix (Mono 𝔪 d) (Mono 𝔪 d) ℚ_[ℓ]} (r : IsRep E total) (tr : (cas E).trace = (cas (lieMat 𝔪 _ d)).trace) :
    ∃ A : Echelon (Mono 𝔪 d), #A.bad ≤ h * Fintype.card (Mono 𝔪 d) ∧ ∀ M, Commute (cas E) M → ∀ i, Balanced (M *ᵥ A.row i) (h * Fintype.card ι * n) := by
  obtain rfl | np := n.eq_zero_or_pos
  · refine ⟨⟨∅, 1, fun i e => by rw [one_apply]; split_ifs <;> simp, by simp, fun _ _ _ => rfl⟩, by simp only [card_empty, Nat.cast_zero]; positivity, fun _ _ _ e _ a => ?_⟩
    simp [total, mean, fun j => Nat.le_zero.1 (le j), fun j => Nat.le_zero.1 (((e j).le a).trans (le j))]
  have mp : (0 : ℝ) < Fintype.card ι := pos_of_mul_pos_right (big.trans_lt' (by positivity)) (pow_pos pos 3).le
  obtain ⟨T, e, small⟩ := exists_trace (𝔪 := 𝔪) ℚ_[ℓ] le
  obtain ⟨R, rank, k⟩ := r.exists_short (c := (𝔪 + 1) * mean 𝔪 d ^ 2) (t := (h * Fintype.card ι * n) ^ 2)
    (fun e => by rw [sum_sq_total]; exact le_add_of_nonneg_right (by positivity)) (tr.trans e)
  obtain ⟨A, m, few⟩ := exists_echelon R
  refine ⟨A, ?_, fun M o i e z a => abs_le_of_sq_le_sq ?_ (by positivity)⟩
  · refine le_of_mul_le_mul_right (a := (h * Fintype.card ι * n) ^ 2) ?_ (by positivity)
    have few : (#A.bad : ℝ) ≤ Fintype.card (Mono 𝔪 d) - Module.finrank ℚ_[ℓ] R := le_sub_iff_add_le.2 (mod_cast few)
    grw [few, rank, small, big]; apply le_of_eq; ring
  · have k := k M o _ (m i) e z
    rw [sum_sq_total, add_le_add_iff_left] at k
    exact (single_le_sum (fun a _ => sq_nonneg (total e a - mean 𝔪 d)) (mem_univ a)).trans k

theorem exists_rows : ∃ A : Echelon (Mono 𝔪 d), #A.bad ≤ h * Fintype.card (Mono 𝔪 d) ∧ ∀ g i, Balanced (rep d g *ᵥ A.row i) (h * Fintype.card ι * n) :=
  (isRep.exists_balanced pos big le rfl).imp fun _ k => ⟨k.1, fun g => k.2 _ (commute_rep g)⟩

theorem exists_duals : ∃ A : Echelon (Mono 𝔪 d), #A.bad ≤ h * Fintype.card (Mono 𝔪 d) ∧ ∀ g i, Balanced (A.row i ᵥ* rep d g) (h * Fintype.card ι * n) := by
  obtain ⟨A, few, k⟩ := isRep.transpose.exists_balanced pos big le (by rw [casimir_transpose, trace_transpose])
  refine ⟨A, few, fun g i => mulVec_transpose (rep d g) _ ▸ k _ ?_ i⟩
  rw [casimir_transpose, commute_iff_eq, ← transpose_mul, ← transpose_mul, commute_rep g]

end SteinbergForms.Lam.Casimir
