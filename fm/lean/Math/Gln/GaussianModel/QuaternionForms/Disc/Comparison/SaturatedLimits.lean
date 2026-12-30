import Gln.GaussianModel.QuaternionForms.Length.Theorems

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal

variable {A M : Type} [NRing A] [HasRank A] [Bezout A] [AddCommGroup M] [Module Aᵐᵒᵖ M] {Y : ℕ → Submodule Aᵐᵒᵖ M}

theorem exists_common {k : Type} [OpField k] {e : ℕ → k} (i : e 0 * e 0 = e 0) (s : Summable fun n => ‖(1 - e (n + 1)) * e n‖) :
    ∃ b, ‖e 0‖ - ‖b‖ ≤ ∑' n, ‖(1 - e (n + 1)) * e n‖ ∧ ∀ n, e n * b = b := by
  choose q r using OpField.regular (R := k)
  let a : ℕ → k := Nat.rec (e 0) fun n a => a * (1 - q ((1 - e (n + 1)) * a) * ((1 - e (n + 1)) * a))
  have step n : a (n + 1) = a n * (1 - q ((1 - e (n + 1)) * a n) * ((1 - e (n + 1)) * a n)) := rfl
  have p n : e n * a n = a n := by
    obtain _ | n := n; exact i
    rw [step]; linear_combination (norm := noncomm_ring) r ((1 - e (n + 1)) * a n)
  have d n : dist (a n) (a (n + 1)) ≤ ‖(1 - e (n + 1)) * e n‖ := by
    rw [dist_eq_norm, step, mul_one_sub, sub_sub_cancel, ← mul_assoc]
    exact (rank_mul_le_right ..).trans (by rw [← p, ← mul_assoc]; exact rank_mul_le_left ..)
  obtain ⟨b, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ d s)
  refine ⟨b, (norm_sub_norm_le ..).trans ((dist_eq_norm (a 0) b).ge.trans (dist_le_tsum_of_dist_le_of_tendsto₀ _ d s t)), fun n => ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq (t.const_mul _) t <| (eventually_ge_atTop n).mono <|
    Nat.le_induction (p n) fun m _ (h : e n * a m = a m) => by simp only [step, ← mul_assoc (e n), h]

theorem rk_top_iInf (I : ℕ → RIdeal A) : Rk ⊤ (⨅ n, Rk.closure (I n)) ≤ Rk ⊤ (I 0) + ∑' n, Rk (I n) (I (n + 1)) := by
  choose e i h using fun n => saturated_iff_img.1 (Rk.closed_closure (I n))
  have r n : Rk (I n) (I (n + 1)) = .ofReal ‖(1 - Bezout.incl (e (n + 1))) * Bezout.incl (e n)‖ := by
    rw [← Rk.closure_left, ← Rk.closure_right, h, h, Bezout.Rk_img_of_le (i _) le_rfl (by simp), Bezout.rkOf_eq]; simp
  rw [← Rk.closure_right _ (I 0)]
  simp only [r, h]
  obtain t | t := eq_or_ne (∑' n, ENNReal.ofReal ‖(1 - Bezout.incl (e (n + 1))) * Bezout.incl (e n)‖) ∞
  · rw [t]; simp
  have s := (ENNReal.summable_toReal t).congr fun _ => ENNReal.toReal_ofReal (norm_nonneg _)
  obtain ⟨b, l, m⟩ := exists_common (e := fun n => Bezout.incl (e n)) (by simp only [← map_mul, i]) s
  obtain ⟨d, -, n, -, c, f⟩ := Bezout.exists_image b
  refine (Rk.anti_right (le_iInf fun n => img_le (a := d).2 ((mem_img_idem (i n)).2 (Bezout.incl_injective (by simp [f, ← mul_assoc, m]))))).trans ?_
  rw [Rk_top_img, Rk_top_img, ← ENNReal.ofReal_tsum_of_nonneg (by simp) s, n, Bezout.rkOf_eq]
  exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) ENNReal.ofReal_add_le

theorem rk_iInf (s : ∀ n, Saturated (Y n)) : Rk (Y 0) (⨅ n, Y n) ≤ ∑' n, Rk (Y n) (Y (n + 1)) := Rk.le_of_fg fun Z l g => by
  have := Module.Finite.iff_fg.2 g
  obtain ⟨m, f, o⟩ := (Bezout.eventually_surjective (A := A) (M := Z)).exists
  have : Z = (Z.subtype ∘ₗ f).range := by simp [LinearMap.range_comp, f.range_eq_top.2 o]
  generalize Z.subtype ∘ₗ f = j at this
  subst this
  obtain ⟨S, b, i, e⟩ := Mx.exists_spread (fun n => (Y n).comap j) fun n => Saturated.fg ((s n).comap j)
  have le : Mx.spread S (⨅ n, Rk.closure (img (b n))) ≤ ⨅ n, (Y n).comap j := le_iInf fun n => (s n).comap j <| by
    rw [e, Mx.gauge_spread i, Rk.le_closure_iff.1 (iInf_le (fun n => Rk.closure (img (b n))) n), mul_zero]
  rw [Rk.range_left, Submodule.comap_iInf]
  grw [← le, Mx.gauge_top_spread i, rk_top_iInf, mul_add, ← ENNReal.tsum_mul_left, ← Mx.gauge_top_spread i, ← e, ← Rk.range_left, Rk.eq_zero l, zero_add]
  exact ENNReal.tsum_le_tsum fun n => by rw [← Mx.gauge_spread i, ← e, ← e]; exact Rk.comap_le ..

theorem exists_limit (s : ∀ n, Saturated (Y n)) (h : ∑' n, Rk (Y n) (Y (n + 1)) ≠ ∞) : ∃ N, Saturated N ∧
    Tendsto (fun n => Rk (Y n) N) atTop (𝓝 0) ∧ ∀ Z (u : ℕ → ℝ≥0∞) r, Tendsto u atTop (𝓝 r) → (∀ n, Rk (Y n) Z ≤ u n) → Rk N Z ≤ r := by
  refine ⟨Rk.closure (⨆ n, ⨅ m ≥ n, Y m), by simp, tendsto_nhds_bot_mono' (ENNReal.tendsto_sum_nat_add _ h) fun n => ?_, fun Z u r t l => ?_⟩
  · rw [Rk.closure_right]
    refine (Rk.anti_right (le_iSup _ n)).trans ?_
    rw [iInf_ge_eq_iInf_nat_add]; simpa [add_right_comm] using rk_iInf fun m => s (m + n)
  · rw [Rk.closure_left, Rk.iSup_left (Monotone.directed_le (f := fun n => ⨅ m ≥ n, Y m) fun _ _ l => le_iInf₂ fun m p => iInf₂_le m (l.trans p))]
    exact iSup_le fun n => ge_of_tendsto t ((eventually_ge_atTop n).mono fun m p => (Rk.mono_left (iInf₂_le m p)).trans (l m))

end QuaternionForms.DiscComparison
