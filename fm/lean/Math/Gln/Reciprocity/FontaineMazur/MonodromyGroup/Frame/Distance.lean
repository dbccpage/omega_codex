import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.Opposite
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.NarrowSamples
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Semicontinuity

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Frame

open CatZeroCone EuclideanCone CompleteMetricLattice
open scoped RealInnerProductSpace NNReal

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {A F : ℝ → G.Sub} {W : G.Sub} {s s' : ℕ}
  {μ : Measure ℝ} {γ γ₁ γ₂ : Grading G.Sub μ} {Ω Ω' : Set ℝ} {I J : Set ℕ}

abbrev Measures (F : ℝ → G.Sub) (s s' : ℕ) (γ : Grading G.Sub μ) : Prop :=
  Grades γ (val (F 0)) (mean false s s' (F 0)) (mean true s s' (F 0))

theorem event_mem (k : Measures F s s' γ) (hs : s ∈ I) (hs' : s' ∈ I) (hJ : J.Infinite) (hΩ : MeasurableSet Ω) :
    γ Ω ∈ closure (span F I J) :=
  k.mem isClosed_closure (subset_closure bot_mem) (subset_closure top_mem) supClosed_closure infClosed_closure
    (step_mean_mem hs hs' hJ 0) (step_mean_mem hs hs' hJ 0) hΩ

namespace IsRandom

variable (h : IsRandom P 𝓠 F)
include h

theorem splits (ne : s ≠ s') (k : Measures F s s' γ) (hW : W ∈ closure (span F univ univ)) : γ.Splits W := fun Ω hΩ => by
  obtain ⟨_, γ', k', splits⟩ := exists_grades (h.isOpposite ne)
  rw [k.eq k' hΩ, k.eq k' hΩ.compl]
  exact splits W (h.inner_centred ne hW 0 0) hΩ

theorem degGE (ne : s ≠ s') (k : Measures F s s' γ) (hΩ : MeasurableSet Ω) : (γ Ω).DegGE 0 := by
  have iff (S : G.Sub) : NearHeight S 0 0 ↔ S.DegGE 0 := by simp [NearHeight]
  have both {S T : G.Sub} (hS : S.DegGE 0) (hT : T.DegGE 0) : (S ⊔ T).DegGE 0 ∧ (S ⊓ T).DegGE 0 := by
    simpa only [add_zero, iff] using ((iff S).2 hS).sup_and_inf ((iff T).2 hT)
  exact k.mem (G.isClosed_degGE 0) ⟨.bot, by simp⟩ ⟨.top, by simp⟩
    (fun _ a _ b => (both a b).1) (fun _ a _ b => (both a b).2)
    (htLE_zero_iff_step.1 (h.htLE_mean ne _)) (htLE_zero_iff_step.1 (h.htLE_mean ne _)) hΩ

theorem ne_bot (k : Measures F 0 1 γ) {r : ℝ} (pos : 0 < r) : γ (Iio r) ≠ ⊥ := fun zero => by
  have bot := le_bot_iff.1 ((γ.mono measurableSet_Iic measurableSet_Iio (Iic_subset_Iio.2 (half_lt_self pos))).trans zero.le)
  obtain ⟨q, hq, near⟩ := h.near (r / 8) (by positivity)
  refine hq.not_ge (ge_of_tendsto (tendsto_relVal_step (tendsto_iff_dist_tendsto_zero.1 (tendsto_mean false 0 1 (F 0) Function.injective_id))
    (by linarith : val (F 0) - r / 2 / 2 < val (F 0) - r / 8)) ?_)
  filter_upwards [near, eventually_gt_atTop 0] with n le pos
  rwa [← k.below, bot, step_runningMean_indicator _ pos, relVal_of_ge bot_le, val_bot, sub_zero]

theorem val_inf (k₁ : Measures F 0 1 γ₁) (k₂ : Measures F 0 2 γ₂) (hΩ : MeasurableSet Ω) (hΩ' : MeasurableSet Ω') :
    val (γ₁ Ω ⊓ γ₂ Ω') = val (γ₁ Ω) * val (γ₂ Ω') := by
  have m₁ := event_mem (I := insert 0 {1}) (J := {n | n % 2 = 0}) k₁ (by simp) (by simp)
    (infinite_of_forall_exists_gt fun n => ⟨2 * n + 2, by simp, by omega⟩) hΩ
  have m₂ := event_mem (I := insert 0 {1}ᶜ) (J := {n | n % 2 = 0}ᶜ) k₂ (by simp) (by simp)
    (infinite_of_forall_exists_gt fun n => ⟨2 * n + 1, by simp, by omega⟩) hΩ'
  simpa [sub_eq_zero] using map_mem_closure₂ (f := fun S T : G.Sub => val (S ⊓ T) - val S * val T) (u := {0})
    ((continuous_val.comp continuous_inf).sub ((continuous_val.comp continuous_fst).mul (continuous_val.comp continuous_snd)))
    m₁ m₂ fun S hS T hT => sub_eq_zero.2 (h.indep _ _ _ S hS T hT)

theorem inner_triangle (hW : W ∈ closure (span F univ univ)) :
    ⟪.indicator W, mean false 0 1 (F 0)⟫ + ⟪.indicator W, mean false 0 2 (F 0)⟫ ≤ ⟪.indicator W, mean false 1 2 (F 0)⟫ + val W * val (F 0) := by
  have cont := RealFiltration.continuous_inner_indicator (L := G.Sub)
  refine closure_minimal (fun W hW => ?_) (isClosed_le ((cont _).add (cont _)) ((cont _).add (continuous_val.mul continuous_const))) hW
  obtain ⟨e, hW⟩ := exists_bound hW
  change ⟪.indicator W, mean false 0 1 (F 0)⟫ + ⟪.indicator W, mean false 0 2 (F 0)⟫ ≤ ⟪.indicator W, mean false 1 2 (F 0)⟫ + val W * val (F 0)
  rw [h.inner_mean (by decide) hW, h.inner_mean (by decide) hW, h.inner_mean (by decide) hW, ← h.val_inf_place (mem_fresh hW) 0 0]
  refine (val_inf_supermodular _ _ _).trans ((add_comm _ _).trans_le (add_le_add (val_mono ?_) (val_mono ?_)))
  exacts [inf_le_inf_left _ (inf_le_inf inf_le_right inf_le_right), inf_le_inf_left _ (sup_le inf_le_left inf_le_left)]

theorem triangle (k₁ : Measures F 0 1 γ₁) (k₂ : Measures F 0 2 γ₂) (k : Measures F 1 2 γ) (a b : ℝ) :
    γ₁ (Iic a) ⊓ γ₂ (Iic b) ≤ γ (Iic (a + b)) := by
  have mem {s s' Ω} {γ : Grading G.Sub μ} (k : Measures F s s' γ) := event_mem (Ω := Ω) k (mem_univ _) (mem_univ _) infinite_univ
  have hX := infClosed_closure (mem k₁ (measurableSet_Iic (a := a))) (mem k₂ (measurableSet_Iic (a := b)))
  have key r (lt : a + b < r) : γ₁ (Iic a) ⊓ γ₂ (Iic b) ⊓ γ (Ici r) = ⊥ := by
    have hZ := infClosed_closure hX (mem k (measurableSet_Ici (a := r)))
    set Z := γ₁ (Iic a) ⊓ γ₂ (Iic b) ⊓ γ (Ici r)
    have weight {x : RealFiltration G.Sub} {t} (le : Z ≤ x.step t) : t * val Z ≤ ⟪.indicator Z, x⟫ := by
      simpa only [val_bot, RealFiltration.inner_indicator_bot, sub_zero] using RealFiltration.mul_sub_le_inner_indicator_sub bot_le le
    refine eq_bot_of_val_nonpos (le_of_mul_le_mul_left ?_ (sub_pos.2 lt))
    linarith [h.inner_triangle hZ, h.inner_add (show 1 ≠ 2 by decide) hZ 0 0, weight (inf_le_left.trans (inf_le_left.trans (k₁.below a).le)),
      weight (inf_le_left.trans (inf_le_right.trans (k₂.below b).le)), weight (inf_le_right.trans (k.above r).le)]
  rw [k.below]
  refine le_trans (le_iInf₂ fun t (ht : t < _) => ?_) (RealFiltration.iInf_le_step _ _)
  have := h.splits (by decide) k hX (measurableSet_Ici (a := 2 * (val (F 0) - t)))
  rw [key _ (by linarith), bot_sup_eq, compl_Ici] at this
  exact this.trans (inf_le_right.trans ((γ.mono measurableSet_Iio measurableSet_Iic Iio_subset_Iic_self).trans (by simp [k.below])))

theorem exists_isFrame {S : ℕ → ℝ → ℝ → G.Sub} (ex : Exchangeable P 𝓠 A F S) (room : F 0 = narrow W) :
    ∃ (μ : Measure ℝ) (D : Grading G.Sub μ), IsFrame P 𝓠 A F S D := by
  choose z hz using fun b => exists_mean_eq b W
  rw [← room] at hz
  have ne : (0 : ℕ) ≠ 1 := by decide
  obtain ⟨μ, D, hD, -⟩ := exists_grades (e := z false) (f := z true) (a := val (F 0))
    ((Isometry.of_dist_eq (onSamples G ne).dist_filt).injective (by
      simp only [Embedding.filt_coneAdd, Embedding.filt_translate, hz, Embedding.filt_zero]; exact h.isOpposite ne))
  have k {s s'} (ne : s ≠ s') : Measures F s s' (D.read (onSamples G ne).sub) :=
    ⟨fun r => by rw [← hz _ _ _ ne, Embedding.step_filt, ← hD.below]; rfl, fun r => by rw [← hz _ _ _ ne, Embedding.step_filt, ← hD.above]; rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Embedding G.toBundle G.toBundle, ∀ (s s' : ℕ) (ne : s ≠ s') V, j.sub ((G.copy₂ ne).sub V) = (onSamples G ne).sub V :=
    ⟨G.relabel (Function.Embedding.inl : ℕ ↪ ℕ ⊕ ℕ), fun _ _ _ _ => Ground.relabel_copy₂ ..⟩
  have near b {s s'} (ne : s ≠ s') u (n : ℕ) (pos : n > 0) :
      dist (runningMean (fun e => .indicator (pair b s s' (F u) e)) n) ((onSamples G ne).filt (z b)) ^ 2 ≤ 1 / n := by
    rw [hz, ← h.mean_eq ne b u]; exact dist_mean_sq_le b s s' _ Function.injective_id pos
  refine ⟨μ, D, ex, ⟨fun hΩ => ?_, fun r pos zero => h.ne_bot (k ne) pos ?_, fun hΩ => ?_, fun hΩ hΩ' => ?_, fun a b => ?_⟩,
    fun ne r e u _ hΩ => h.splits ne (k ne) (subset_closure (place_mem (mem_univ r) (mem_univ e) u)) hΩ,
    ⟨z false, fun t => by simp [hD.below], near false⟩, ⟨z true, fun t => by simp [hD.above], near true⟩⟩
  · exact (onSamples G ne).degGE_sub_iff.1 (h.degGE ne (k ne) hΩ)
  · simp [zero]
  · refine j.isometry_sub.injective ?_
    rw [hj, hj]
    exact (k ne).eq (γ' := D.read (onSamples G ne.symm).sub) (by rw [mean_comm false, mean_comm true]; exact k ne.symm) hΩ
  · rw [← j.val_sub, InfHomClass.map_inf, hj, hj]
    simpa using h.val_inf (k ne) (k (by decide)) hΩ hΩ'
  · rw [← j.sub_le_sub, InfHomClass.map_inf, hj, hj, hj]
    exact h.triangle (k ne) (k (by decide)) (k (by decide)) a b

end IsRandom

end Frame

end FontaineMazurTheory.Monodromy
