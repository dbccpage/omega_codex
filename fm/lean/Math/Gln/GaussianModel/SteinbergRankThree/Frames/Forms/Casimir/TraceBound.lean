import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.MonomialMatrices
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.IntegralBases

noncomputable section
namespace SteinbergRankThree.Casimir
open Finset Matrix

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {n : ℕ}

theorem sum_total (e : Mono d) : ∑ a, total e a = ∑ j, d j := sum_comm.trans (sum_congr rfl fun j _ => (e j).2)

theorem TernaryMonomialExponent.le (e : TernaryMonomialExponent n) (a) : e.1 a ≤ n := (single_le_sum (by simp) (mem_univ a)).trans e.2.le

def mean (d : ι → ℕ) : ℝ := (∑ j, d j : ℕ) / 3

theorem sum_sq_total (e : Mono d) : (∑ a, total e a ^ 2 : ℕ) = 3 * mean d ^ 2 + ∑ a, (total e a - mean d) ^ 2 := by
  rw [mean, ← sum_total e]; simp only [Fin.sum_univ_three]; push_cast; ring

def TernaryMonomialExponent.turn : Equiv.Perm (TernaryMonomialExponent n) := (Equiv.arrowCongr (Equiv.addRight 1).symm (.refl ℕ)).subtypeEquiv fun e => by
  simp [Fin.sum_univ_three]; omega

variable [DecidableEq ι]

theorem variance_le (le : ∀ j, d j ≤ n) (a) : ∑ e : Mono d, (total e a - mean d) ^ 2 ≤ Fintype.card (Mono d) * (Fintype.card ι * n ^ 2) := by
  let x (e : Mono d) (j) (a) : ℝ := (e j).1 a - d j / 3
  have cross {i j} (ne : j ≠ i) : ∑ e, x e i a * x e j a = 0 := by
    have t (b) : ∑ e, x e i a * x e j (b + 1) = ∑ e, x e i a * x e j b :=
      Fintype.sum_equiv (.piCongrRight fun k => if k = j then TernaryMonomialExponent.turn else .refl _) _ _ fun e => by simp [x, ne.symm, TernaryMonomialExponent.turn]
    have z : ∑ b, ∑ e, x e i a * x e j b = 0 := sum_comm.trans (sum_eq_zero fun e _ => by
      simp [← mul_sum, x, ← Nat.cast_sum, (e j).2, mul_div_cancel₀])
    have all (b) : ∑ e, x e i a * x e j b = ∑ e, x e i a * x e j 0 := by fin_cases b; exacts [rfl, t 0, (t 2).symm]
    rw [sum_congr rfl fun b _ => all b] at z; rw [all]; simpa using z
  have s (e : Mono d) : total e a - mean d = ∑ j, x e j a := by simp [x, total, mean, sum_div]
  simp only [s, sq, sum_mul_sum]
  rw [sum_comm, mul_left_comm, ← nsmul_eq_mul, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ => ?_
  rw [sum_comm, Fintype.sum_eq_single i fun j => cross]
  refine sum_le_card_nsmul _ _ _ fun e _ => ?_
  have p : ((e i).1 a : ℝ) ≤ d i := mod_cast (e i).le a
  have q : (d i : ℝ) ≤ n := mod_cast le i
  have r : (0 : ℝ) ≤ (e i).1 a := by positivity
  simp only [← sq, x]; apply sq_le_sq' <;> linarith

theorem exists_trace (K : Type) [Field K] (le : ∀ j, d j ≤ n) : ∃ T : ℕ, (cas (lieMat K d)).trace = T ∧
    T - Fintype.card (Mono d) * (3 * mean d ^ 2) ≤ 21 * (Fintype.card (Mono d) * (Fintype.card ι * n ^ 2)) := by
  refine ⟨_, (sum_congr rfl fun e _ => casimir_diag₂ e).trans (Nat.cast_sum ..).symm, ?_⟩
  have k (e : Mono d) (a b) : ∑ j, (e j).1 a * ((e j).1 b + 1) ≤ Fintype.card ι * (2 * n ^ 2) :=
    sum_le_card_nsmul _ _ _ fun j _ => by grw [(e j).le a, (e j).le b, le j]; nlinarith [Nat.le_self_pow two_ne_zero n]
  have l (e : Mono d) : (∑ a, ∑ b, if a = b then total e a ^ 2 else ∑ j, (e j).1 a * ((e j).1 b + 1)) ≤
      ∑ a, total e a ^ 2 + 9 * (Fintype.card ι * (2 * n ^ 2)) := by
    simp [Fin.sum_univ_three]; linarith [k e 0 1, k e 0 2, k e 1 0, k e 1 2, k e 2 0, k e 2 1, Nat.zero_le (Fintype.card ι * (2 * n ^ 2))]
  grw [sum_le_sum fun e _ => l e, Nat.cast_sum]
  simp only [Nat.cast_add, sum_sq_total]
  simp only [Fin.sum_univ_three, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; push_cast
  linarith [variance_le le 0, variance_le le 1, variance_le le 2]

variable [Datum]

def Balanced (P : Mono d → ℚ_[ℓ]) (t : ℝ) : Prop := ∀ e, P e ≠ 0 → ∀ a, |total e a - mean d| ≤ t

variable {h : ℝ} (pos : 0 < h) (big : 21 ≤ h ^ 3 * Fintype.card ι) (le : ∀ j, d j ≤ n)
include pos big le

theorem IsRep.exists_balanced {E : Fin 3 → Fin 3 → Matrix (Mono d) (Mono d) ℚ_[ℓ]} (r : IsRep E total) (tr : (cas E).trace = (cas (lieMat _ d)).trace) :
    ∃ A : Echelon (Mono d), #A.bad ≤ h * Fintype.card (Mono d) ∧ ∀ M, Commute (cas E) M → ∀ i, Balanced (M *ᵥ A.row i) (h * Fintype.card ι * n) := by
  obtain rfl | np := n.eq_zero_or_pos
  · refine ⟨⟨∅, 1, fun i e => by rw [one_apply]; split_ifs <;> simp, by simp, fun _ _ _ => rfl⟩, by simp only [card_empty, Nat.cast_zero]; positivity, fun _ _ _ e _ a => ?_⟩
    simp [total, mean, fun j => Nat.le_zero.1 (le j), fun j => Nat.le_zero.1 (((e j).le a).trans (le j))]
  have mp : (0 : ℝ) < Fintype.card ι := pos_of_mul_pos_right (by linarith) (pow_pos pos 3).le
  obtain ⟨T, e, small⟩ := exists_trace ℚ_[ℓ] le
  obtain ⟨R, rank, k⟩ := r.exists_short (c := 3 * mean d ^ 2) (t := (h * Fintype.card ι * n) ^ 2)
    (fun e => by rw [sum_sq_total]; exact le_add_of_nonneg_right (by positivity)) (tr.trans e)
  obtain ⟨A, m, few⟩ := exists_echelon R
  refine ⟨A, ?_, fun M o i e z a => abs_le_of_sq_le_sq ?_ (by positivity)⟩
  · refine le_of_mul_le_mul_right (a := (h * Fintype.card ι * n) ^ 2) ?_ (by positivity)
    have few : (#A.bad : ℝ) ≤ Fintype.card (Mono d) - Module.finrank ℚ_[ℓ] R := le_sub_iff_add_le.2 (mod_cast few)
    grw [few, rank, small, big]; apply le_of_eq; ring
  · have k := k M o _ (m i) e z
    rw [sum_sq_total, add_le_add_iff_left] at k
    exact (single_le_sum (fun a _ => sq_nonneg (total e a - mean d)) (mem_univ a)).trans k

theorem exists_rows : ∃ A : Echelon (Mono d), #A.bad ≤ h * Fintype.card (Mono d) ∧ ∀ g i, Balanced (rep d g *ᵥ A.row i) (h * Fintype.card ι * n) :=
  (isRep.exists_balanced pos big le rfl).imp fun _ k => ⟨k.1, fun g => k.2 _ (commute_rep g)⟩

theorem exists_duals : ∃ A : Echelon (Mono d), #A.bad ≤ h * Fintype.card (Mono d) ∧ ∀ g i, Balanced (A.row i ᵥ* rep d g) (h * Fintype.card ι * n) := by
  obtain ⟨A, few, k⟩ := isRep.transpose.exists_balanced pos big le (by rw [casimir_transpose₂, trace_transpose])
  refine ⟨A, few, fun g i => mulVec_transpose (rep d g) _ ▸ k _ ?_ i⟩
  rw [casimir_transpose₂, commute_iff_eq, ← transpose_mul, ← transpose_mul, commute_rep g]

end SteinbergRankThree.Casimir
