import Gln.GaussianModel.Foundations.Motives.Averages.Bundle
import Gln.GaussianModel.Foundations.Motives.Averages.Basic
import Gln.GaussianModel.Foundations.Motives.Ramps.Main

noncomputable section
namespace GaussianFoundations.Motives.Averages
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology RampLaws
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {w : Nat.Primes →₀ ℝ} {s : ℝ}
  {m m' : PrimePlace L → L.SubspaceFlag} {S : Set Site} {y y' z z' : L.SubspaceFlag}

theorem le_rampPairing_add_add (v : L.Place) (a) (h : y.In (On S ·)) (h' : y'.In (On Sᶜ ·)) (k : z.In (On S ·)) (k' : z'.In (On Sᶜ ·)) :
    response v a y z + y'.mean * z.mean + (response v a y' z' + y.mean * z'.mean) ≤ response v a (y + y') (z + z') := by
  rw [← rampPairing_add_disjoint_left v a h k h', ← rampPairing_add_disjoint_left v a h' k' (by simpa using h), add_comm y']
  at_order N p
  unfold hat; rw [(isSpec_redMap v N).scales.map_add fun s t => redAt_inf_indep ⟨S, k s, k' t⟩]; exact le_pair_add_right ..

private theorem add_simple (h : Avg D w s m) (k : IsMarks D m') (o : ∀ ω, (m ω).Simple ∧ (m ω).In (On S ·)) (o' : ∀ ω, (m' ω).Simple ∧ (m' ω).In (On Sᶜ ·)) :
    average D w s (fun ω => m ω + m' ω) = average D w s m + average D w s m' := by
  have h' := h.of_marks k
  have H := h.of_marks (h.marks.map₂ k (· + ·))
  have a := on_of h fun ω => (o ω).2
  have a' := on_of h' fun ω => (o' ω).2
  obtain ⟨f, e⟩ := gain_average h
  obtain ⟨f', e'⟩ := gain_average h'
  have i {m m'} (h : Avg D w s m) (k : IsMarks D m') (z : L.SubspaceFlag) := (integrable_gain h z).fun_add ((k.integrable Flag.mean (β := L.SubspaceFlag)).mul_const z.mean)
  have l := (integral_mono ((i h k _).fun_add (i h' h.marks _)) (integrable_gain H _) fun ω => le_rampPairing_add_add _ _ (o ω).2 (o' ω).2 a a').trans
    (gain_le H (ne_top_of_le_ne_top (by finiteness) (height_add_le ..)))
  rw [integral_add (i h k _) (i h' h.marks _), integral_add (integrable_gain h _) ((k.integrable _).mul_const _),
    integral_add (integrable_gain h' _) ((h.marks.integrable _).mul_const _), integral_mul_const, integral_mul_const, ← mean_eq h, ← mean_eq h', ← gain, ← gain] at l
  have t := div_le_div_of_nonneg_right (ENNReal.toReal_le_add (height_add_le ..) f f') h.pos.le
  refine eq_of_le_pair ?_
  rw [norm_average_add h k o o', Flag.norm_add_sq, (factors_on disjoint_compl_right).pair_eq a a']
  rw [add_div] at t; linarith

theorem converges_average {β : Type*} {μ : PrimePlace L → β} (h : Avg D w s m) (k : IsMarks D μ) (f : β → ℕ → L.SubspaceFlag) (g : β → L.SubspaceFlag)
    (t : ∀ ω, Converges (f (μ ω)) atTop (g (μ ω))) : Converges (fun n => average D w s fun ω => f (μ ω) n) atTop (average D w s fun ω => g (μ ω)) := by
  refine converges_iff_eventually.2 fun ε p => ?_
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p ((loads D w).real univ)
  filter_upwards [w.support.eventually_all.2 fun q _ => ((k.finite q).eventually_all (p := fun b n => d2 (f b n) (g b) < δ)).2
    (forall_mem_range.2 fun v => converges_iff_eventually.1 (t (q, v)) δ p)] with n e
  refine ((d2_le (h.of_marks (k.map (f · n))) (k.map g)).trans (integral_mono_of_nonneg (.of_forall (by simp)) (integrable_const δ) ?_)).trans_lt (by simpa)
  exact ae_loads.2 fun q n => .of_forall fun v => (rampDist_le_l2Dist ..).trans (e q (by simp [n.ne']) _ ⟨v, rfl⟩).le

instance inst : Averages L where
  mean_average := mean_eq
  average_aut h τ := map_eq h (Aut.isEmb τ).toIsSpec (MulAction.surjective τ) (fun _ => Aut.bundle_smul_iff₂ τ) (fun _ => Aut.ht_smul τ) fun v a => rampPairing_aut v a τ
  average_perm := perm_eq
  on_average h := on_of h
  average_add_apart {D w s m m' S} h k o o' := by
    obtain ⟨S, f, g, F, G⟩ := exists_simple_apart h.marks.countable k.countable (forall_mem_range.2 o) (forall_mem_range.2 o')
    rw [forall_mem_range] at F G
    refine (converges_average h (h.marks.prod k) (fun y n => f y.1 n + g y.2 n) (fun y => y.1 + y.2) fun ω => (F ω).2.add (G ω).2).unique ?_
    simp only [fun n => add_simple (h.map (f · n)) (k.map (g · n)) (fun ω => (F ω).1 n) fun ω => (G ω).1 n]
    exact (converges_average h h.marks f id fun ω => (F ω).2).add (converges_average h k g id fun ω => (G ω).2)
  d2_average_le h := d2_le h
  dist_average_le {D w s m m'} h k := by
    have a := add_le_add (excess_le h k (integrable_const 0) measurable_const) (excess_le (h.of_marks k) h.marks (integrable_const 0) measurable_const)
    rw [integral_zero, ← dist_eq_excess, ← integral_add (integrable_rampExcess h k (integrable_const 0) measurable_const)
      (integrable_rampExcess (h.of_marks k) h.marks (integrable_const 0) measurable_const)] at a
    have e (v a) (y z : L.SubspaceFlag) : rampDist₁ v a y z = rampExcess v a y z 0 + rampExcess v a z y 0 := by at_order N p; exact dist_eq_excess ..
    simpa only [e]
  excess_average_le h := excess_le_marks h
  convex_cost_average_le {D w s m m' φ} h k y l := by
    simpa using (cost_average_meanDeviation_le h k y .univ (by simp) one_pos (by rwa [loads_real_univ h.nonneg])).trans (lintegral_mono fun _ => rampCostMeanDeviation_le y ..)
  integral_rampPairing_le h := gain_le h
  height_average_ne_top h := (gain_average h).1
  integral_rampPairing_average h := (gain_average h).2
  isBundle_average h t := (isSteps_average h t).1
  integral_rampPairing_step := gain_step
  average_congr h := smul_eq_smul h

instance : Quotients L := by
  refine ⟨fun {D w s m S K V} c h o i k v l => ?_⟩
  have p := h.pos
  obtain e | q := h.degree_nonneg.eq_or_lt
  · have z : loads D w = 0 := by simpa [← e] using loads_univ (D := D) h.nonneg
    have y : average D w s m = 0 := Flag.norm_eq_zero.1 (le_antisymm (by simpa [z] using h.norm_le) (by simp))
    simp only [z, y, integral_zero_measure, meanOn_zero]; linarith [le_h0 (isSubbundlePair_top k) v l le_top (-c)]
  have b : IsSubbundlePair ⊥ K := ⟨by simp, k, bot_le⟩
  refine (ge_of_tendsto ((tendsto_h1 b).const_add _) ((eventually_gt_atTop (-c)).mono fun r _ => ?_)).trans (add_zero _).le
  obtain ⟨M, n, rfl⟩ : ∃ M > 0, r = s * (w.degree * M) - c := ⟨(r + c) / s / w.degree, div_pos (div_pos (by linarith) p) q, by field_simp; ring⟩
  have h' := h.of_marks (.const (M • ind K))
  have o' : (M • ind K).In (On Sᶜ ·) := ((isLat_class _).ind i).smul (isLat_class _) M
  have H := h.map (· + M • ind K)
  have e (v a ω) : response v a (m ω) (ind V) + M * rk K ≤ response v a (m ω + M • ind K) (ind V) := by
    at_order N p
    rw [rampFlag_add p (unit_pos _) (o ω) o']
    exact le_of_eq_of_le (by simp [-pair_ind, pair_smul_left _ _ n.le]; simp [(redAt _ N).mono l]) (le_pair_add_left ..)
  have A := (integral_mono ((h.integrable (ind V)).fun_add (integrable_const (M * rk K))) (H.integrable (ind V)) fun ω => e _ _ ω).trans (H.integral_ind_le v)
  rw [average_add_apart h h'.marks o fun _ => o', integral_add (h.integrable _) (integrable_const _), integral_const, loads_real_univ h.nonneg] at A
  have g (X t) : gain D w s (fun _ => M • ind K) (ind X) ≤ w.degree * (M * (t * rk X + ((ind K).meanOn (ind K t) - t * rk (ind K t)))) :=
    (integral_mono (h'.integrable _) (integrable_const _) fun _ => response_ind_le_mul_rk_add_excess _ _ (M * t) ..).trans_eq (by
      rw [← Flag.smul_zero M, excess_smul _ _ _ n.le, meanOn_apply_eq_mul_rk_add_excess, integral_const, loads_real_univ h.nonneg, smul_eq_mul]; ring)
  have gK : w.degree * (M * rk K) ≤ gain D w s (fun _ => M • ind K) (ind K) := le_of_eq_of_le
    (by rw [pair_smul_left _ _ n.le]; simp [loads_real_univ h.nonneg])
    (integral_mono (integrable_const (pair (M • ind K) (ind K))) (h'.integrable _) fun _ => pair_le_rampPairing ..)
  obtain ⟨t, rfl⟩ : ∃ t, c = s * t := ⟨c / s, by field_simp⟩
  have B := gain_step h' t
  have x := isBundle_average h' t
  rw [meanOn_apply_eq_mul_rk_add_excess] at B
  generalize average D w s m = Y, (average D w s fun _ => M • ind K) = Y' at *
  have C := meanOn_sub_le (Y + Y') Y t (bot_le (a := V))
  have E := excess_add_le Y Y' Y 0 0 t
  have g₀ := g (Y' t ⊔ K) 0
  have g₁ := g (Y' t ⊓ K) 1
  simp [excess_self _ le_rfl, ind_apply, zero_lt_one.not_ge] at A C E g₀ g₁
  have : gain D w s m (ind V) + w.degree * M * (rk K - rk (Y' t ⊓ K)) - Y.meanOn V - t * (rk V - rk (Y' t)) ≤
      (ht V + ht K - ht (Y' t ⊔ K) - ht (Y' t ⊓ K)) / s := by
    rw [gain]; simp only [sub_div, add_div]; linarith [(isGain h').supermodular x k]
  rw [le_div_iff₀ p, gain] at this
  linarith [le_h0 (isSubbundlePair_top k) (Bdl.sup x k) le_sup_right le_top (-(s * t)), le_h1 b (Bdl.inf x k) bot_le inf_le_right (s * (w.degree * M) - s * t),
    congrArg (s * t * ·) (rk_sup_add_inf (Y' t) K)]

end GaussianFoundations.Motives.Averages
