import Gln.Motives.AbelianVarieties.Shtukas.Theta.Germs

noncomputable section
namespace ShtukaTheory.Abelian.Transport
open Polynomial Theta

variable {v : AbsoluteValue ShtukaTheory.Qbar ℝ} {K : IntermediateField ℚ ShtukaTheory.Qbar}

theorem descend_linear {ι S : Type} (u : IsNonarchimedean v) {r : S → ℝ} (pos : ∀ t, 0 < r t) (s : Finset ι)
    {a : ι → S → ShtukaTheory.Qbar} {b : S → ShtukaTheory.Qbar} (ha : ∀ i t, a i t ∈ K) (hb : ∀ t, b t ∈ K)
    (bdd : ∀ i, ∃ B, ∀ t, v (a i t) ≤ B * r t) {z : ι → ShtukaTheory.Qbar} {c c' : ℝ} (c0 : 0 < c) (lt : c < c')
    (h : ∀ t, v (∑ i ∈ s, z i * a i t - b t) ≤ c * r t) :
    ∃ z : ι → ShtukaTheory.Qbar, (∀ i, z i ∈ K) ∧ ∀ t, v (∑ i ∈ s, z i * a i t - b t) ≤ c' * r t := by
  classical
  induction s using Finset.induction_on generalizing a b c with
  | empty => exact ⟨0, fun _ => zero_mem _, fun t => (h t).trans (mul_le_mul_of_nonneg_right lt.le (pos t).le)⟩
  | insert k s hk ih =>
    obtain ⟨d, cd, dc⟩ := exists_between lt
    simp only [Finset.sum_insert hk] at h ⊢
    obtain ⟨α, β, hα, hβ, near⟩ : ∃ (α : ι → ShtukaTheory.Qbar) (β : ShtukaTheory.Qbar), (∀ i, α i ∈ K) ∧ β ∈ K ∧
        ∀ t, v ((z k + ∑ i ∈ s, z i * α i - β) * a k t) ≤ d * r t := by
      by_cases! zero : ∀ t, a k t = 0
      · exact ⟨0, 0, fun _ => zero_mem _, zero_mem _, fun t => by simpa [zero] using (mul_pos (c0.trans cd) (pos t)).le⟩
      obtain ⟨t₁, ne⟩ := zero
      have : Nonempty S := ⟨t₁⟩
      obtain ⟨B, hB⟩ := bdd k
      have le := le_ciSup (f := fun t => v (a k t) / r t) ⟨B, Set.forall_mem_range.2 fun t => (div_le_iff₀ (pos t)).2 (hB t)⟩
      have B0 := (div_pos (v.pos ne) (pos t₁)).trans_le (le t₁)
      have d0 := c0.trans cd
      obtain ⟨t₀, big⟩ := exists_lt_of_lt_ciSup (mul_lt_of_lt_one_right B0 ((div_lt_one d0).2 cd))
      generalize (⨆ t, v (a k t) / r t) = B at le B0 big
      have a0 : 0 < v (a k t₀) := (div_pos_iff_of_pos_right (pos t₀)).1 (lt_trans (by positivity) big)
      refine ⟨fun i => a i t₀ / a k t₀, b t₀ / a k t₀, fun i => div_mem (ha ..) (ha ..), div_mem (hb _) (ha ..), fun t => ?_⟩
      have e : z k + ∑ i ∈ s, z i * (a i t₀ / a k t₀) - b t₀ / a k t₀ =
          (z k * a k t₀ + ∑ i ∈ s, z i * a i t₀ - b t₀) / a k t₀ := by
        simp only [sub_div, add_div, Finset.sum_div, mul_div_assoc, div_self (v.pos_iff.1 a0), mul_one]
      have r0 := pos t₀
      calc _ ≤ c * r t₀ / v (a k t₀) * (B * r t) := by
            rw [map_mul, e, map_div₀]; gcongr; exacts [h t₀, (div_le_iff₀ (pos t)).1 (le t)]
        _ ≤ c * r t₀ / (B * (c / d) * r t₀) * (B * r t) := by
            have := pos t; gcongr; exact (le_div_iff₀ r0).1 big.le
        _ = _ := by field_simp
    have e (z : ι → ShtukaTheory.Qbar) (t : S) : ∑ i ∈ s, z i * (a i t - α i * a k t) =
        ∑ i ∈ s, z i * a i t - (∑ i ∈ s, z i * α i) * a k t := by simp [mul_sub, Finset.sum_mul, mul_assoc]
    obtain ⟨w, mem, hw⟩ := ih (a := fun i t => a i t - α i * a k t) (b := fun t => b t - β * a k t)
      (fun i t => sub_mem (ha ..) (mul_mem (hα i) (ha ..))) (fun t => sub_mem (hb t) (mul_mem hβ (ha ..))) (fun i => by
        choose B hB using bdd
        refine ⟨B i + v (α i) * B k, fun t => (v.sub_le_add _ _).trans ?_⟩
        rw [map_mul, add_mul, mul_assoc]
        gcongr <;> apply hB) (c0.trans cd) dc fun t => by
        refine le_trans (le_of_eq ?_) ((u _ _).trans
          (max_le ((h t).trans (mul_le_mul_of_nonneg_right cd.le (pos t).le)) ((v.map_neg _).trans_le (near t))))
        rw [e]; congr 1; ring
    refine ⟨Function.update w k (β - ∑ i ∈ s, w i * α i), (Function.forall_update_iff w fun _ x => x ∈ K).2
      ⟨sub_mem hβ (sum_mem fun i _ => mul_mem (mem i) (hα i)), fun i _ => mem i⟩, fun t => le_trans (le_of_eq ?_) (hw t)⟩
    rw [e, Function.update_self, Finset.sum_congr rfl fun i hi =>
      congrArg (· * a i t) (Function.update_of_ne (ne_of_mem_of_not_mem hi hk) _ w)]
    congr 1; ring

theorem descend {A : Type} (u : IsNonarchimedean v) (G : Germs A) (mem : ∀ i a m, (G.f i a).coeff m ∈ K)
    (bdd : ∀ i, ∃ B, 0 ≤ B ∧ ∀ a m, v ((G.f i a).coeff m) ≤ B) (π : A → A) {b : A → PowerSeries ShtukaTheory.Qbar}
    (hb : ∀ a m, (b a).coeff m ∈ K) {P : Fin G.D → ShtukaTheory.Qbar[X]} {N : ℕ} {M ε : ℝ} (M0 : 0 < M) (ε0 : 0 < ε)
    (hP : ∀ i, (P i).natDegree ≤ N ∧ ∀ m, v ((P i).coeff m) ≤ M)
    (h : ∀ a m, v ((G.taylor (.id _) P (π a) - b a).coeff m) ≤ M * ε) :
    ∃ P : Fin G.D → ShtukaTheory.Qbar[X], (∀ i, (P i).natDegree ≤ N ∧ ∀ m, (P i).coeff m ∈ K ∧ v ((P i).coeff m) ≤ M + 1) ∧
      ∀ a m, v ((G.taylor (.id _) P (π a) - b a).coeff m) ≤ (M + 1) * ε := by
  let s : Finset (Fin G.D × ℕ) := .univ ×ˢ .range (N + 1)
  let poly (z : Fin G.D × ℕ → ShtukaTheory.Qbar) (i : Fin G.D) : ShtukaTheory.Qbar[X] := ∑ k ∈ .range (N + 1), monomial k (z (i, k))
  have co (z i m) : (poly z i).coeff m = if m ≤ N then z (i, m) else 0 := by simp [poly, coeff_monomial]
  have tay (z a m) : (G.taylor (.id _) (poly z) a).coeff m = ∑ i ∈ s, z i * (.X ^ i.2 * G.f i.1 a).coeff m := by
    simp only [Germs.taylor, poly, ← coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, s, Finset.sum_product]
    simp [← C_mul_X_pow_eq_monomial, mul_assoc]
  obtain ⟨z, hz, le⟩ := descend_linear (K := K) (S := (A × ℕ) ⊕ Fin G.D × ℕ) u (r := Sum.elim (fun _ => ε) fun _ => 1)
    (by rintro (_ | _) <;> simp [ε0]) s
    (a := fun i => Sum.elim (fun t => (.X ^ i.2 * G.f i.1 (π t.1)).coeff t.2) fun t => if i = t then 1 else 0)
    (b := Sum.elim (fun t => (b t.1).coeff t.2) 0)
    (by rintro i (t | t) <;> simp only [Sum.elim_inl, Sum.elim_inr, PowerSeries.coeff_X_pow_mul'] <;> split_ifs <;> simp [mem])
    (by rintro (t | t) <;> simp [hb]) (fun i => by
      obtain ⟨B, B0, hB⟩ := bdd i.1
      have := div_nonneg B0 ε0.le
      refine ⟨B / ε + 1, ?_⟩
      rintro (t | t) <;> simp only [Sum.elim_inl, Sum.elim_inr, PowerSeries.coeff_X_pow_mul'] <;> split_ifs
      · exact (hB ..).trans ((div_le_iff₀ ε0).1 (by simp))
      · rw [map_zero]; positivity
      · simpa
      · rw [map_zero]; positivity) (z := fun i => (P i.1).coeff i.2) M0 (lt_add_one M) (by
      rintro (t | t)
      · have : poly (fun i => (P i.1).coeff i.2) = P := funext fun i => (as_sum_range' _ _ (Nat.lt_succ_of_le (hP i).1)).symm
        simpa only [Sum.elim_inl, ← tay, this, map_sub] using h t.1 t.2
      · by_cases m : t ∈ s <;> simp [m, (hP _).2, M0.le])
  refine ⟨poly z, fun i => ⟨natDegree_le_iff_coeff_eq_zero.2 fun m h => by simp [co, h.not_ge], fun m => ?_⟩,
    fun a m => by rw [map_sub, tay]; exact le (.inl (a, m))⟩
  rw [co]
  split_ifs with c
  · exact ⟨hz _, by simpa [s, c] using le (.inr (i, m))⟩
  · exact ⟨zero_mem _, by rw [map_zero]; positivity⟩

end ShtukaTheory.Abelian.Transport
