import Gln.GaussianModel.MaassForms.Descent.Counting.Yomdin

noncomputable section
namespace Maass.Descent.Counting
open GaussianFoundations Lin.Sub Real Filter Topology

variable {Ω : Lin} [World Ω] {A C I K Z : Ω.Sub Unit} {Λ u : ℝ}

section
variable (h : IsCompl K C)
include h

theorem rk_sup_compl (l : Z ≤ K) : rk (Z ⊔ C) = rk Z + 1 - rk K := by
  have a := rk_sup_add_inf Z C
  have b := rk_sup_add_inf K C
  rw [(h.1.mono_left l).eq_bot, rk_bot] at a
  simp [h.inf_eq_bot, h.sup_eq_top] at b; linarith

theorem target_piece (A) : 1 - rk (A ⊓ K ⊔ C) = exc K A := by rw [rk_sup_compl h inf_le_right, excess_eq_rank_sub_rank_inf₂, inf_comm]; ring

theorem excess_piece₂ (l : Z ≤ K) (A) : exc (Z ⊔ C) (A ⊓ K ⊔ C) = exc Z A := by
  have := rk_sup_add_inf Z (A ⊓ K)
  rw [show Z ⊓ (A ⊓ K) = Z ⊓ A by order] at this
  rw [excess_eq_rank_sub_rank_inf₂ Z, exc, ← sup_sup_distrib_right, rk_sup_compl h inf_le_right, rk_sup_compl h (sup_le l inf_le_right)]; linarith

theorem exists_projection (k : Neutral K) (c : Neutral C) (z : Neutral Z) (A) :
    ∃ Y, Neutral Y ∧ rk Z ≤ rk Y + 1 - rk K ∧ exc Z (A ⊓ K ⊔ C) = exc Y A := by
  have e : (Z ⊔ C) ⊓ K ⊔ C = Z ⊔ C := by rw [inf_sup_assoc_of_le _ le_sup_right, h.sup_eq_top, inf_top_eq]
  refine ⟨(Z ⊔ C) ⊓ K, by in_class, ?_, ?_⟩
  · rw [← rk_sup_compl h inf_le_right, e]; exact rk_mono le_sup_left
  · rw [← excess_piece₂ h inf_le_right, e, exc, exc]; congr 2; order

theorem above_piece (k : IsMinimiser A Λ K) (c : Neutral C) : Above Λ (A ⊓ K ⊔ C) := fun Z z => by
  obtain ⟨Y, y, l, e⟩ := exists_projection h k.neutral c z A
  have a := k.le y
  rw [cost, cost, ← e, ← target_piece h, exc] at a; linarith

theorem hull_le_piece (k : Neutral K) (c : Neutral C) (p : 0 ≤ u) (A) : hull A u - (1 - rk K) ≤ hull (A ⊓ K ⊔ C) u := le_hull fun Z z => by
  obtain ⟨Y, y, l, e⟩ := exists_projection h k c z A
  have a := cost_hull_le_hullFunctional A p y
  rw [cost] at a ⊢; rw [e]; linarith

theorem hull_pieces (k : Neutral K) (c : Neutral C) (p : 0 ≤ u) (A) : hull (A ⊓ K ⊔ C) u + hull (A ⊔ K) u ≤ hull A u := le_hull fun Z z => by
  have a := cost_hull_le_hullFunctional (A ⊓ K ⊔ C) p (Neutral.sup (Neutral.inf z k) c)
  have b := cost_hull_le_hullFunctional (A ⊔ K) p (Neutral.sup z k)
  have s := cost_hullFunctional_submodular A Z K p
  rw [cost, excess_piece₂ h inf_le_right, rk_sup_compl h inf_le_right] at a
  rw [cost, show exc (Z ⊔ K) (A ⊔ K) = exc (Z ⊔ K) A - exc K A by simp only [exc, sub_sub_sub_cancel_right]; congr 2 <;> order] at b
  unfold cost at s ⊢; linarith

theorem entropy_pieces (k : Neutral K) (c : Neutral C) (iA : Indep A I) (iK : Indep K I) (iC : Indep C I) (n : I ≠ ⊤) :
    exc K A * entropy (A ⊓ K ⊔ C ⊔ I) + (1 - rk (A ⊔ K)) * entropy (A ⊔ K ⊔ I) ≤ (1 - rk A) * entropy (A ⊔ I) := by
  have := area_linear (profile_profile (A ⊓ K ⊔ C ⊔ I)) (profile_profile (A ⊔ K ⊔ I)) (profile_profile (A ⊔ I))
    (exc K A) (-(1 - rk (A ⊔ K))) (1 - rk A) fun u hu => by
    have p : 0 ≤ u := by linarith
    have a := hull_pieces h k c p (A ⊔ I)
    have b : hull (A ⊓ K ⊔ C ⊔ I) u ≤ hull ((A ⊔ I) ⊓ K ⊔ C) u := by
      have e : A ⊓ K ⊔ I = (A ⊔ I) ⊓ (K ⊔ I) := by simpa using inf_sup_pow iA iK
      exact hull_anti (by order) p
    have s := (add_le_add_left b _).trans a
    rw [sup_right_comm A I, ← mul_profile _ p, ← mul_profile _ p, ← mul_profile _ p, target_sup iA, target_sup (iA.sup_left iK),
      target_sup ((iA.inf_left iK).sup_left iC), target_piece h] at s
    exact le_of_mul_le_mul_left (by linarith) (target_pos.2 n)
  simp only [entropy, exc, sup_comm K A] at *; linarith

theorem entropy_le_piece (k : IsMinimiser A Λ K) (c : Neutral C) (l : 1 ≤ Λ) :
    (1 - rk A) * entropy A ≤ exc K A * entropy (A ⊓ K ⊔ C) + (1 - rk (A ⊔ K)) * log Λ := by
  have := area_linear (profile_profile A) (profile_profile (A ⊓ K ⊔ C)) (profile_min k.nonneg)
    (1 - rk A) (exc K A) (1 - rk (K ⊔ A)) fun u hu => by
    have p : 0 ≤ u := by linarith
    rw [← target_piece h, mul_profile _ p, mul_profile _ p]
    rcases le_total u Λ with l | l
    · rw [min_eq_right l, (above_piece h k c).hull_eq p l, target_piece h, exc]; linarith [hull_le_mul A p]
    have a := k.excess_le_mul_excess_sup Neutral.top
    simp [exc] at a
    rw [min_eq_left l]; linarith [hull_le_piece h k.neutral c p A]
  simp only [entropy, exc, sup_comm K A, area_min l] at *; linarith
end

theorem of_layers {P : Ω.Sub Unit → Prop} {b w : ℝ} (n : I ≠ ⊤) (hw : 0 ≤ w)
    (split : ∀ A, P A → ∀ Λ ≥ 0, Bdl A ∧ Indep A I ∧ ∃ K C, IsMinimiser A Λ K ∧ Neutral C ∧ IsCompl K C ∧ Indep K I ∧ Indep C I ∧
      P (A ⊓ K ⊔ C) ∧ P (A ⊔ K))
    (H : ∀ A, P A → A ≠ ⊤ → ∀ ν ≥ 1, Above ν A → log ν + b ≤ entropy (A ⊔ I) + w * degree A) (a : P A) (nA : A ≠ ⊤) :
    entropy A + b ≤ entropy (A ⊔ I) + w * degree A := by
  have H' (A) (a : P A) (ν) (hν : 1 ≤ ν) (s : Above ν A) : (1 - rk A) * (log ν + b) ≤ (1 - rk A) * entropy (A ⊔ I) + w * ht A := by
    rcases eq_or_ne A ⊤ with rfl | nA
    · simp
    have e := target_pos.2 nA
    exact (mul_le_mul_of_nonneg_left (H A a nA ν hν s) e.le).trans_eq (by rw [degree]; field_simp)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have r := one_lt_exp_iff.2 hδ
  have key (j : ℕ) : ∀ A, P A → ∀ ν ≥ 1, Above ν A →
      (1 - rk A) * (entropy A + b - δ) ≤ (1 - rk A) * entropy (A ⊔ I) + w * ht A + ν⁻¹ / exp δ ^ j := by
    induction j with (intro A a ν hν s; have ν0 : 0 < ν := by linarith)
    | zero =>
      rcases eq_or_ne A ⊤ with rfl | nA
      · simpa using ν0.le
      have e := target_pos.2 nA
      have u := entropy_le nA Neutral.top le_rfl one_pos le_rfl (by simpa using e.le) (by simp [exc])
      have v := one_sub_inv_le_log_of_pos (mul_pos e ν0)
      rw [log_mul e.ne' ν0.ne', mul_inv] at v
      rw [log_one] at u
      rw [pow_zero]
      linear_combination H' A a ν hν s + mul_le_mul_of_nonneg_left (add_le_add u v) e.le + ν⁻¹ * mul_inv_cancel₀ e.ne' + (mul_pos e hδ).le
    | succ j ih =>
      have l := one_le_mul_of_one_le_of_one_le hν r.le
      obtain ⟨bA, iA, K, C, k, c, h, iK, iC, p₁, p₂⟩ := split A a (ν * exp δ) (by positivity)
      have u := ih _ p₁ _ l (above_piece h k c)
      have v := entropy_le_piece h k c l
      have x := entropy_pieces h k.neutral c iA iK iC n
      have y : ht (A ⊓ K ⊔ C) + ht (A ⊔ K) ≤ ht A := by
        linarith [ht_sup_add_inf bA k.neutral.1, k.neutral.2, ht_sup_neutral (Bdl.inf bA k.neutral.1) c]
      rw [target_piece h] at u
      rw [log_mul ν0.ne' (exp_ne_zero _), log_exp] at v
      simp only [exc, sup_comm K A] at u v x
      linear_combination u + v + x + mul_le_mul_of_nonneg_left y hw + H' _ p₂ ν hν (s.mono ν0.le le_sup_left)
  have e := target_pos.2 nA
  have := ge_of_tendsto' (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt r)))
    fun j => key j A a 1 le_rfl (above_one A)
  rw [degree]; field_simp; linarith

end Maass.Descent.Counting
