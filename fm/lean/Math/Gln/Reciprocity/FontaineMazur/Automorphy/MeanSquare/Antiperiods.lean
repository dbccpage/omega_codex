import Mathlib

namespace FontaineMazurTheory.Automorphy

open Finset

theorem norm_tsum_le_of_antiperiodic {A I : Type*} [AddCommGroup A] {φ : I → A → ℂ} {D : Set A} {s : Finset I} {m : ℕ}
    {ε : ℝ} (periods : ∀ a, ∃ z ∈ D, ∃ σ : I ≃ I, ∀ i y, φ i (y + (z - a)) = φ (σ i) y)
    (anti : ∀ i, ∃ a, Function.Antiperiodic (φ i) a) (few : ∀ z ∈ D, ∀ k ≤ m, ∀ i ∉ s, φ i (k • z) = 0)
    (small : ∀ z ∈ D, ∀ i, ‖(fwdDiff z)^[m] (φ i) 0‖ ≤ ε) : ‖∑' i, φ i 0‖ ≤ #s * ε := by
  classical
  let α (i : I) : A := Classical.epsilon (Function.Antiperiodic (φ i))
  have part (a : A) : ‖∑ i ∈ s with α i = a, φ i 0‖ ≤ ∑ i ∈ s with α i = a, ε := by
    obtain ⟨z, hz, σ, hσ⟩ := periods a
    have same (i) : α (σ i) = α i := congrArg Classical.epsilon <| funext fun c => propext <|
      (Equiv.addRight (z - a)).forall_congr fun y => by simp only [← hσ, Equiv.coe_addRight, add_right_comm y c]
    let f (y : A) := ∑' i, if α i = a then φ i y else 0
    have flip (y) : f (y + z) = -f y := by
      rw [show y + z = y + a + (z - a) by abel]
      simp only [f, hσ, ← tsum_neg]
      refine (tsum_congr fun i => ?_).trans (σ.tsum_eq _)
      rw [← same i]
      split_ifs with h
      · exact h ▸ Classical.epsilon_spec (anti (σ i)) y
      · simp
    have pow (k : ℕ) (y) : (fwdDiff z)^[k] f y = (-2) ^ k * f y := by
      induction k generalizing y with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', fwdDiff, ih, ih, flip]; ring
    have fin (k) (hk : k ≤ m) : f (k • z) = ∑ i ∈ s with α i = a, φ i (k • z) :=
      (tsum_eq_sum fun i hi => by simp [few z hz k hk i hi]).trans (sum_filter ..).symm
    have eq : (fwdDiff z)^[m] f 0 = ∑ i ∈ s with α i = a, (fwdDiff z)^[m] (φ i) 0 := by
      simp only [fwdDiff_iter_eq_sum_shift, zero_add]
      rw [sum_comm]
      exact sum_congr rfl fun k hk => by rw [fin k (mem_range_succ_iff.1 hk), smul_sum]
    refine le_trans ?_ (norm_sum_le_of_le _ fun i _ => small z hz i)
    rw [← eq, pow, ← zero_nsmul z, fin 0 m.zero_le, norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))
  obtain ⟨z, hz, -⟩ := periods 0
  rw [tsum_eq_sum (s := s) fun i hi => by simpa using few z hz 0 m.zero_le i hi,
    ← sum_fiberwise_of_maps_to fun _ => mem_image_of_mem α]
  refine (norm_sum_le_of_le _ fun a _ => part a).trans ?_
  rw [sum_fiberwise_of_maps_to fun _ => mem_image_of_mem α]; simp

end FontaineMazurTheory.Automorphy
