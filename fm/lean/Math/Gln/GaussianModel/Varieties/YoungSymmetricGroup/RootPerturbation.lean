import Mathlib

noncomputable section

namespace GaussianVarieties.Young
open Finset Polynomial Filter Topology Asymptotics

variable {ι J R : Type*} [CommRing R] {U : Set ℂ}

theorem exists_roots (hU : U ∈ 𝓝 1) (n : ℕ) : ∃ δ > 0, ∀ (s : Finset ι) (x : ι → ℂ) (P : ℂ[X]), #s = n → (∀ i, x i ≠ 0) → P.IsMonicOfDegree n →
    (∀ t, ‖P.eval t - ∏ i ∈ s, (t + x i)‖ ≤ δ * ∏ i ∈ s, (‖t‖ + ‖x i‖)) → ∃ u : ι → ℂ, (∀ i, u i ∈ U) ∧ P = ∏ i ∈ s, (X + C (x i * u i)) := by
  classical
  induction n with
  | zero => exact ⟨1, one_pos, fun s x P c _ m _ => ⟨1, fun _ => mem_of_mem_nhds hU, by simp_all⟩⟩
  | succ n ih => ?_
  obtain ⟨δ, δ0, ih⟩ := ih
  obtain ⟨ε, ε0, hU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨η, η0, η1, ηε, ηδ⟩ : ∃ η > 0, η ≤ 1 / 3 ∧ η ≤ ε / 3 ∧ η ≤ δ / (25 * 9 ^ n) :=
    ⟨min (1 / 3) (min (ε / 3) (δ / (25 * 9 ^ n))), by positivity, by simp⟩
  refine ⟨η ^ (n + 1), by positivity, fun s x P c x0 m h => ?_⟩
  have pos i := norm_pos_iff.2 (x0 i)
  obtain ⟨z, r⟩ := Complex.exists_root (f := P) (natDegree_pos_iff_degree_pos.1 (by simp [m.natDegree_eq]))
  obtain ⟨P, rfl⟩ := dvd_iff_isRoot.2 r
  obtain ⟨k, ks, l⟩ : ∃ k ∈ s, ‖z + x k‖ ≤ η * (‖z‖ + ‖x k‖) := by
    by_contra! a
    exact (prod_lt_prod_of_nonempty₀ (fun i _ => by have := pos i; positivity) a (card_pos.1 (by omega))).not_ge (by simpa [prod_mul_distrib, c] using h z)
  have b := abs_le.1 (abs_norm_sub_norm_le z (-x k))
  rw [norm_neg, sub_neg_eq_add] at b
  have l' := l.trans (mul_le_mul_of_nonneg_right η1 (by positivity))
  replace l : ‖z + x k‖ ≤ 3 * η * ‖x k‖ := by nlinarith
  have far (t) (a : ‖x k‖ / 4 ≤ ‖t - z‖) : ‖P.eval t - ∏ i ∈ s.erase k, (t + x i)‖ ≤ 25 * η * ∏ i ∈ s.erase k, (‖t‖ + ‖x i‖) := by
    rw [← mul_le_mul_iff_right₀ (a := ‖t - z‖) (by linarith [pos k]), ← norm_mul, show (t - z) * _ =
      ((X - C z) * P).eval t - ∏ i ∈ s, (t + x i) + (z + x k) * ∏ i ∈ s.erase k, (t + x i) by simp [← mul_prod_erase s _ ks]; ring]
    grw [norm_add_le, h, norm_mul, l, norm_prod, pow_le_of_le_one η0.le (by linarith) n.succ_ne_zero, ← mul_prod_erase s _ ks]
    calc _ ≤ η * ((‖t‖ + ‖x k‖) * ∏ i ∈ s.erase k, (‖t‖ + ‖x i‖)) + 3 * η * ‖x k‖ * ∏ i ∈ s.erase k, (‖t‖ + ‖x i‖) := by gcongr; apply norm_add_le
      _ ≤ _ := by linear_combination (η * ∏ i ∈ s.erase k, (‖t‖ + ‖x i‖)) * (by linarith [norm_sub_norm_le t z] : ‖t‖ + 4 * ‖x k‖ ≤ 25 * ‖t - z‖)
  obtain ⟨u, a, rfl⟩ := ih (s.erase k) x P (by simp [ks, c]) x0 ((isMonicOfDegree_X_sub_one z).of_mul_left (add_comm n 1 ▸ m)) fun t => by
    have e : 25 * η * 9 ^ n ≤ δ := by rw [le_div_iff₀ (by positivity)] at ηδ; linarith
    grw [← e]
    obtain a | a := le_or_gt (‖x k‖ / 4) ‖t - z‖
    · grw [far t a, ← one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9), mul_one]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun t => P.eval t - ∏ i ∈ s.erase k, (t + x i)) Metric.isBounded_ball
      (Differentiable.diffContOnCl (by fun_prop)) (fun y f => ?_) (subset_closure (mem_ball_iff_norm.2 a))
    replace f := mem_sphere_iff_norm.1 (Metric.frontier_ball_subset_sphere f)
    calc _ ≤ 25 * η * ∏ i ∈ s.erase k, 9 * (‖t‖ + ‖x i‖) := by
          grw [far y f.ge]; gcongr with i; linarith [pos i, pos k, norm_sub_norm_le y z, norm_le_norm_add_norm_sub t z]
      _ = _ := by simp [prod_mul_distrib, ks, c, mul_assoc]
  refine ⟨Function.update u k (-z / x k), (Function.forall_update_iff _ fun _ y => y ∈ U).2 ⟨hU ?_, fun i _ => a i⟩, ?_⟩
  · rw [mem_closedBall_iff_norm, div_sub_one (x0 k), ← neg_add', norm_div, norm_neg, div_le_iff₀ (pos k)]; nlinarith [pos k]
  · rw [← mul_prod_erase s _ ks]
    exact congr($(by simp [mul_div_cancel₀ _ (x0 k), sub_eq_add_neg]) * $(prod_congr rfl (by simp +contextual)))

def esym (s : Finset ι) (x : ι → R) (k : ℕ) : R := ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

@[simp] theorem esym_zero (s : Finset ι) (x : ι → R) : esym s x 0 = 1 := by simp [esym]

theorem eventually_roots (hU : U ∈ 𝓝 1) {l : Filter J} {s : Finset ι} {x : J → ι → ℂ} (x0 : ∀ j i, x j i ≠ 0) {b : J → ℕ → ℂ}
    (h : ∀ k, (fun j => b j k - esym s (x j) k) =o[l] fun j => esym s (‖x j ·‖) k) (n : ℕ) :
    ∀ᶠ j in l, b j 0 ≠ 0 ∧ ∃ u : ι → ℂ, (∀ i, u i ∈ U) ∧ ∀ k < n, b j k = b j 0 * esym s (x j * u) k := by
  have t : Tendsto (b · 0) l (𝓝 1) := by simpa [tendsto_sub_nhds_zero_iff] using h 0
  have i := t.inv₀ one_ne_zero
  have pos (j k) : 0 ≤ esym s (‖x j ·‖) k := by unfold esym; positivity
  replace h (k) : (fun j => (b j 0)⁻¹ * b j k - esym s (x j) k) =o[l] fun j => esym s (‖x j ·‖) k :=
    (((i.isBigO_one ℝ).mul_isLittleO (h k)).add (((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 i)).mul_isBigO
      (.of_norm_le (f := fun j => esym s (x j) k) fun j => (norm_sum_le ..).trans (by simp [esym])))).congr (fun _ => by ring) (by simp)
  obtain ⟨δ, δ0, H⟩ := exists_roots (ι := ι) hU #s
  filter_upwards [t.eventually_ne one_ne_zero, (range (n + #s + 1)).eventually_all.2 fun k _ => (h k).bound δ0] with j b0 h
  simp only [mem_range, Real.norm_of_nonneg (pos ..)] at h
  let P := ∑ k ∈ range (#s + 1), monomial k ((b j 0)⁻¹ * b j (#s - k))
  have co (k) : P.coeff k = if k ≤ #s then (b j 0)⁻¹ * b j (#s - k) else 0 := by simp [P, coeff_monomial]
  have ev {K : Type} [Field K] (x : ι → K) (t : K) : ∏ i ∈ s, (t + x i) = ∑ k ∈ range (#s + 1), esym s x (#s - k) * t ^ k :=
    .trans (by simp [eval_prod]) <| (eval_eq_sum_range' (p := ∏ i ∈ s, (X + C (x i))) (by simp [natDegree_prod_of_monic, monic_X_add_C]) t).trans
      (sum_congr rfl fun k m => by rw [prod_X_add_C_coeff _ _ (mem_range_succ_iff.1 m), esym])
  obtain ⟨u, m, e⟩ := H s (x j) P rfl (x0 j) ((isMonicOfDegree_iff ..).2 ⟨natDegree_le_iff_coeff_eq_zero.2 fun k a => by simp [co, a.not_ge], by simp [co, b0]⟩) fun t => by
    simp only [ev, P, eval_finsetSum, eval_monomial, ← sum_sub_distrib, ← sub_mul, mul_sum]
    exact norm_sum_le_of_le _ fun k _ => by grw [norm_mul, h _ (by omega), norm_pow, mul_assoc]
  refine ⟨b0, u, m, fun k a => (inv_mul_eq_iff_eq_mul₀ b0).1 ?_⟩
  obtain c | c := le_or_gt k #s
  · simpa [co, Nat.sub_sub_self c, esym] using congr(($e).coeff _).trans (prod_X_add_C_coeff _ _ (Nat.sub_le #s k))
  · simpa [esym, powersetCard_eq_empty.2 c, -Complex.norm_mul, -norm_mul] using h k (by omega)

end GaussianVarieties.Young
