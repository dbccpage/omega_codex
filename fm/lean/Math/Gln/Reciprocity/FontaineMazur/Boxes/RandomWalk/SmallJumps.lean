import Mathlib

open Finset
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Boxes

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {V : H → ℝ} {s : Finset ι}
  {w : ι → ℝ} {ξ : ι → H} {δ η K : ℝ}

theorem exists_greedy_step (hw : ∀ i ∈ s, 0 ≤ w i) (hK : 0 ≤ K) {h : ℝ} (pos : 0 ≤ h)
    (small : h * ∑ i ∈ s, w i ≤ 1) {c : H} (gain : ∑ i ∈ s, w i * (V (c + ξ i) - V c) ≤ δ) (e : H) :
    ∃ c', V c' + K * ‖c' - (e + h • ∑ i ∈ s, w i • ξ i)‖ ^ 2 ≤
      V c + K * ‖c - e‖ ^ 2 + h * (δ + K * ∑ i ∈ s, w i * ‖ξ i‖ ^ 2) := by
  classical
  set D := ∑ i ∈ s, w i • ξ i with hD
  set v := c - (e + h • D) with hv
  set f : H → ℝ := fun y => V (c + y) - V c + K * (2 * ⟪v, y⟫ + ‖y‖ ^ 2) with hf
  obtain ⟨y, -, least⟩ := exists_min_image (insert 0 (s.image ξ)) f (insert_nonempty ..)
  have nonpos : f y ≤ 0 := (least 0 (by simp)).trans (by simp [hf])
  have mean : (∑ i ∈ s, w i) * f y ≤ δ + K * (2 * ⟪v, D⟫ + ∑ i ∈ s, w i * ‖ξ i‖ ^ 2) := by
    grw [← gain]
    simp only [hD, inner_sum, inner_smul_right, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left
      (least _ (mem_insert_of_mem (mem_image_of_mem ξ hi))) (hw i hi)).trans_eq ?_
    simp only [hf]
    ring
  have key : f y ≤ h * (δ + K * (2 * ⟪v, D⟫ + ∑ i ∈ s, w i * ‖ξ i‖ ^ 2)) := by
    grw [← mean]
    nlinarith
  refine ⟨c + y, ?_⟩
  rw [show c + y - (e + h • D) = v + y by rw [hv]; abel, show c - e = v + h • D by rw [hv]; abel,
    norm_add_sq_real, norm_add_sq_real, inner_smul_right]
  have : 0 ≤ K * ‖h • D‖ ^ 2 := by positivity
  simp only [hf] at key
  linarith

theorem le_of_drift (hw : ∀ i ∈ s, 0 ≤ w i) (hK : 0 ≤ K) (cont : ∀ c c', V c ≤ V c' + η + K * ‖c' - c‖ ^ 2)
    (gain : ∀ c, ∑ i ∈ s, w i * (V (c + ξ i) - V c) ≤ δ) {T : ℝ} (hT : 0 ≤ T) (c : H) :
    V (c + T • ∑ i ∈ s, w i • ξ i) ≤ V c + η + T * (δ + K * ∑ i ∈ s, w i * ‖ξ i‖ ^ 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (T * ∑ i ∈ s, w i)
  have pos : (0 : ℝ) < n := (mul_nonneg hT (sum_nonneg hw)).trans_lt hn
  have steps (k : ℕ) : ∃ c', V c' + K * ‖c' - (c + (k * (T / n)) • ∑ i ∈ s, w i • ξ i)‖ ^ 2 ≤
      V c + k * (T / n) * (δ + K * ∑ i ∈ s, w i * ‖ξ i‖ ^ 2) := by
    induction k with
    | zero => exact ⟨c, by simp⟩
    | succ k ih =>
      obtain ⟨c₁, h₁⟩ := ih
      obtain ⟨c₂, h₂⟩ := exists_greedy_step hw hK (h := T / n) (by positivity)
        (by rw [div_mul_eq_mul_div, div_le_one pos]; exact hn.le) (gain c₁)
        (c + (k * (T / n)) • ∑ i ∈ s, w i • ξ i)
      refine ⟨c₂, ?_⟩
      rw [Nat.cast_succ, add_one_mul, add_smul, ← add_assoc]
      linarith
  obtain ⟨c', h⟩ := steps n
  rw [mul_div_cancel₀ _ pos.ne'] at h
  linarith [cont (c + T • ∑ i ∈ s, w i • ξ i) c']

theorem le_of_drift_cells {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {V : (I → J → ℂ) → ℝ}
    {ξ : ι → I → J → ℂ} {r : ℝ} (hw : ∀ p ∈ s, 0 ≤ w p) (hK : 0 ≤ K) (small : ∀ p i, ‖ξ p i‖ ≤ r)
    (cont : ∀ c c', V c ≤ V c' + η + K * ∑ i, ‖c' i - c i‖ ^ 2)
    (gain : ∀ c, ∑ p ∈ s, w p * ∑ i, (V (c + Pi.single i (ξ p i)) - V c) ≤ δ) {T : ℝ} (hT : 0 ≤ T)
    (c : I → J → ℂ) : V (c + T • ∑ p ∈ s, w p • ξ p) ≤
      V c + η + T * (δ + K * ((∑ p ∈ s, w p) * (Fintype.card I * (Fintype.card J * r ^ 2)))) := by
  obtain ⟨e, he⟩ : ∃ e : (I → J → ℂ) ≃ₗ[ℝ] PiLp 2 fun _ : I × J => ℂ, ∀ c, ‖e c‖ ^ 2 = ∑ i, ∑ j, ‖c i j‖ ^ 2 :=
    ⟨(LinearEquiv.curry ℝ ℂ I J).symm.trans (WithLp.linearEquiv 2 ℝ _).symm, fun c => by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]; rfl⟩
  have lower (x : J → ℂ) : ‖x‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
      Real.le_sqrt_of_sq_le (single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun _ _ => by positivity) (mem_univ j)))
  have upper (p i) : ‖e (Pi.single i (ξ p i))‖ ^ 2 ≤ Fintype.card J * r ^ 2 := by
    rw [he, Fintype.sum_eq_single i fun k ne => by simp [ne], Pi.single_eq_same]
    exact (sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ j).trans (small p i)) 2).trans
      (by simp)
  have key := le_of_drift (V := fun h => V (e.symm h)) (s := s ×ˢ univ) (w := fun a : ι × I => w a.1)
    (ξ := fun a => e (Pi.single a.2 (ξ a.1 a.2))) (η := η) (δ := δ) (fun a ha => hw _ (mem_product.1 ha).1) hK
    (e.surjective.forall₂.2 fun c c' => by
      rw [e.symm_apply_apply, e.symm_apply_apply, ← map_sub, he]
      refine (cont c c').trans ?_
      gcongr with i
      exact lower _)
    (fun h => by simpa only [sum_product, map_add, e.symm_apply_apply, mul_sum] using gain (e.symm h)) hT (e c)
  simp only [sum_product, map_add, map_smul, map_sum, e.symm_apply_apply, ← smul_sum, univ_sum_single,
    ← mul_sum] at key
  refine key.trans ?_
  rw [sum_mul]
  gcongr with p hp
  · exact hw p hp
  · exact (sum_le_sum fun i _ => upper p i).trans (by simp)

end FontaineMazurTheory.Boxes
