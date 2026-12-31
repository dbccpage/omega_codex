import Gln.GaussianModel.Foundations.Motives.Readings.Values.Approximation
import Gln.GaussianModel.Foundations.Motives.Readings.Values.Entropy

noncomputable section
namespace Maass.Legs.Patterns
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Readings.Values Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical
variable {L : Lin} [World L] {I A : Type} {ε : ℝ}

def tail (t : ℝ) : ℝ := (gaussianReal 0 1).real (.Ici t)

theorem tail_sub {s t : ℝ} (l : s ≤ t) : tail s - tail t = (gaussianReal 0 1).real (.Ico s t) := by
  rw [tail, tail, ← measureReal_sdiff (Set.Ici_subset_Ici.2 l) measurableSet_Ici, Set.Ici_sdiff_Ici]

theorem tail_strictAnti : StrictAnti tail := fun s t l => sub_pos.1 <| tail_sub l.le ▸ ENNReal.toReal_pos
  (fun h => by simpa [l.not_ge] using gaussianReal_absolutelyContinuous' 0 one_ne_zero h) (measure_ne_top _ _)

theorem tail_eq (t) : tail t = ∫ x in .Ici t, gaussianPDFReal 0 1 x := by
  rw [tail, Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]

@[fun_prop] theorem continuous_tail : Continuous tail := by
  have i := integrable_gaussianPDFReal 0 1
  refine ((continuous_const (y := tail 0)).sub (i.continuous_primitive 0)).congr fun t => ?_
  simp [tail_eq, ← intervalIntegral.integral_Ici_sub_Ici' i.integrableOn i.integrableOn]

theorem tail_zero : tail 0 = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have e := congrArg (·.real (.Ici 0)) (gaussianReal_map_neg (μ := 0) (v := 1))
  simp only [neg_zero, map_measureReal_apply measurable_neg measurableSet_Ici, Set.neg_preimage, Set.neg_Ici] at e
  rw [← measureReal_congr Iio_ae_eq_Iic, ← Set.compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici] at e
  rw [tail]; linarith

theorem exc_le_chebyshev (y z : L.SubspaceFlag) {s t : ℝ} (l : t < s) : exc (y s) (z t) ≤ (d2 y z / (s - t)) ^ 2 := by
  have := sub_pos.2 l
  rw [div_pow, le_div_iff₀' (by positivity), ← joint_real_eq_excess, d2_sq_eq_integral]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) ((memLp_fst y z).sub (memLp_snd y z)).integrable_sq ((s - t) ^ 2))
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun p h => pow_le_pow_left₀ this.le (sub_le_sub h.1 h.2.le) 2) (sq_nonneg _)

theorem dist_step_le (y z : L.SubspaceFlag) {h : ℝ} (p : 0 < h) : dist (y 0) (z 0) ≤ rk (y (-h)) - rk (y h) + 2 * (d2 y z / h) ^ 2 := by
  have a := exc_le_chebyshev y z p
  have b := exc_le_chebyshev z y (neg_lt_zero.2 p)
  rw [sub_zero] at a; rw [zero_sub, neg_neg, d2_comm] at b
  linarith [dist_eq_excess_add_excess (y 0) (z 0), excess_triangle₄ (y 0) (y h) (z 0), excess_triangle₄ (z 0) (y (-h)) (y 0), excess_of_ge₂ (y.antitone p.le),
    excess_of_ge₂ (y.antitone (neg_nonpos.2 p.le))]

variable (I) in
structure Split where
  (S T : Finset I)
  disjoint : Disjoint S T
  card : #T = 3 * #S

variable (I) in
abbrev long : Filter (Split I) := comap (fun p => #p.S) atTop

theorem tendsto_long {k : ℕ} (p : 0 < k) : Tendsto (fun p => k * #p.S) (long I) atTop := tendsto_comap.const_mul_atTop' p

variable (L I A) in
structure Gaussian extends Lists L I A where
  site : I ↪ Site
  on (T : Finset I) (t) : On (site '' ↑T) (value T t)
  neutral (T t) : Neutral (value T t)
  law (t) : Tendsto (fun T => rk (value T (t * √(#T)))) (comap Finset.card atTop) (𝓝 (tail t))
  add : Tendsto (fun p => d2 (value (p.S ∪ p.T)) (value p.S + value p.T) / √(#(p.S ∪ p.T))) (long I) (𝓝 0)

theorem nonempty_gaussian_of_hasReadings [HasReadings L] : Nonempty (Gaussian L ℕ (Fin 2)) := by
  have : Fact (1 < 2) := ⟨one_lt_two⟩
  obtain ⟨R, -⟩ := HasReadings.sited (L := L) 2 ℕ
  refine ⟨ofCharts R, R.site, fun T t => by simpa using! R.on_q (ones T) t, fun _ => R.neutral_q _, fun t => tendsto_const_nhds.congr' ?_,
    tendsto_const_nhds.congr fun p => ?_⟩
  · filter_upwards [tendsto_comap.eventually_gt_atTop 0] with T p
    have e := gaussianReal_map_mul_const (μ := 0) (v := 1) √(#T)
    have p : 0 < √(#T) := by positivity
    rw [← law_Ici, show ((ofCharts R).value T).law = _ from (R.law_ones T).trans (.trans (by congr <;> [simp; (ext; simp)]) e.symm),
      map_measureReal_apply (by fun_prop) measurableSet_Ici, Set.preimage_mul_const_Ici₀ _ p, mul_div_cancel_right₀ _ p.ne', tail]
  · simp [ofCharts, @ones_union _ _ _ (fun a b => Classical.propDecidable (a = b)) p.disjoint, R.q_add]

theorem nonempty_gaussian_of_chargedBits (B : Statement.BitPermutationGraphs L) : Nonempty (Gaussian L Site Bool) := by
  obtain ⟨B⟩ := exists_bits B
  obtain ⟨B, κ, ⟨pos, -⟩, rate⟩ := B.exists_rate
  have c T := (B.centred_value T).smul (√κ)⁻¹
  refine ⟨B.lists pos rate, .refl _, fun T t => by simpa using! (c T).lies t, fun T => (c T).neutral,
    fun t => tendsto_iff_seq_tendsto.2 fun T big => ?_, ?_⟩
  · rw [tendsto_comap_iff] at big
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (L := atTop) (μ := ⟨gaussianReal 0 1, inferInstance⟩)
      (μs := fun n => ⟨_, isProbability ((√(κ * #(T n)))⁻¹ • B.value (T n))⟩) (E := .Ici t)
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => Bits.gaussian pos rate big ‖f‖ f.continuous fun x =>
        (f.norm_coe_le_norm x).trans (le_mul_of_one_le_right (norm_nonneg _) (by simp [sq_nonneg]))) (by simp)
    refine ((ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) _)).comp h).congr' ((big.eventually_gt_atTop 0).mono fun n (p : 0 < #(T n)) =>
      (law_Ici _ t).trans ?_)
    show _ = rk (((√κ)⁻¹ • B.value (T n)) _)
    rw [Flag.smul_apply _ (by positivity), Flag.smul_apply _ (by positivity), Real.sqrt_mul pos.le]; congr 2; field_simp
  · have r {k} (p : 0 < k) := rate.comp (tendsto_long (I := Site) p)
    have h := (((r four_pos).sub ((r one_pos).div_const 4)).sub ((r three_pos).mul_const (3 / 4))).sqrt.const_mul (√κ)⁻¹
    rw [show κ - κ / 4 - κ * (3 / 4) = 0 by ring, Real.sqrt_zero, mul_zero] at h
    refine squeeze_zero (fun _ => div_nonneg (d2_nonneg ..) (Real.sqrt_nonneg _)) (fun p => ?_) h
    rw [Subsingleton.elim (fun a b : Site => Classical.propDecidable (a = b)) inferInstance]
    simp only [Bits.lists]
    grw [← Flag.smul_add _ _ (by positivity), d2_smul _ _ (by positivity), d2_comm, Real.le_sqrt_of_sq_le (B.d2_add_value p.disjoint),
      card_union_of_disjoint p.disjoint, mul_div_assoc, ← Real.sqrt_div' _ (Nat.cast_nonneg _), p.card]
    refine le_of_eq ?_; congr 2; simp; ring_nf

namespace Gaussian
variable (V : Gaussian L I A)

theorem indep {S T : Finset I} (d : Disjoint S T) (s t) : GaussianFoundations.Indep (V.value S s) (V.value T t) :=
  On.indep (V.on S s) (V.on T t) (by simpa [Set.disjoint_image_iff V.site.injective])

theorem half : Tendsto (fun T => rk (V.value T 0)) (comap Finset.card atTop) (𝓝 (1 / 2)) := by simpa [tail_zero] using V.law 0

theorem exists_near (p : 0 < ε) : ∃ η > 0, ∀ᶠ T in comap Finset.card atTop, ∀ z, d2 (V.value T) z / √(#T) ≤ η → dist (V.value T 0) (z 0) ≤ ε := by
  have c : Continuous fun h => tail (-h) - tail h + 2 * h ^ 2 := by fun_prop
  obtain ⟨h, q, l⟩ := ((c.tendsto' 0 0 (by simp)).eventually_lt_const p).exists_gt
  refine ⟨h * h, by positivity, ?_⟩
  filter_upwards [(((V.law (-h)).sub (V.law h)).add_const _).eventually_le_const l, tendsto_comap.eventually_gt_atTop 0] with T l n z d
  refine (dist_step_le _ z (h := h * √(#T)) (by positivity)).trans (le_trans ?_ l)
  have := d2_nonneg (V.value T) z
  rw [neg_mul]; gcongr; rwa [mul_comm, ← div_div, div_le_iff₀ q]

theorem exists_gain : ∃ c > 0, ∀ᶠ p in long I, rk (V.value (p.S ∪ p.T) 0) / 2 + c ≤ rk (V.value (p.S ∪ p.T) 0 ⊓ V.value p.S 0) := by
  obtain ⟨c, pc, e⟩ : ∃ c > 0, tail √3 * (tail (-1) - 1 / 2) = 3 * c := ⟨_, div_pos (mul_pos (measureReal_nonneg.trans_lt (tail_strictAnti (lt_add_one √3)))
    (sub_pos.2 (tail_zero ▸ tail_strictAnti neg_one_lt_zero))) three_pos, by ring⟩
  have s : Tendsto (·.S) (long I) (comap Finset.card atTop) := tendsto_comap_iff.2 tendsto_comap
  have t : Tendsto (·.T) (long I) (comap Finset.card atTop) := tendsto_comap_iff.2 ((tendsto_long three_pos).congr fun p => p.card.symm)
  have u : Tendsto (fun p => p.S ∪ p.T) (long I) (comap Finset.card atTop) :=
    tendsto_comap_iff.2 (tendsto_atTop_mono (fun _ => card_le_card subset_union_left) tendsto_comap)
  obtain ⟨η, q, near⟩ := V.exists_near pc
  have lim := (((V.half.comp s).mul (V.half.comp t)).add (((V.law √3).comp s).mul (((V.law (-1)).sub V.half).comp t))).sub ((V.half.comp u).div_const 2)
  refine ⟨c, pc, ?_⟩
  filter_upwards [lim.eventually_const_le (u := 2 * c) (by linarith), u.eventually near, V.add.eventually_le_const q] with p l near d
  set y := V.value p.S; set w := V.value p.T; set h := √3 * √(#p.S)
  have ph : 0 ≤ h := by positivity
  have e : -1 * √(#p.T) = -h := by simp [h, p.card]
  have i := V.indep p.disjoint
  have k := rk_sup_add_inf (y 0 ⊓ w 0) (y h ⊓ w (-h))
  rw [inf_inf_inf_comm, inf_of_le_right (y.antitone ph), inf_of_le_left (w.antitone (neg_nonpos.2 ph)), (i _ _).rk_inf, (i _ _).rk_inf, (i _ _).rk_inf] at k
  have m : rk (y 0 ⊓ w 0 ⊔ y h ⊓ w (-h)) ≤ rk ((y + w) 0 ⊓ y 0) := rk_mono (sup_le (le_inf (inf_le_add _ _ (by simp)) inf_le_left)
    (le_inf (inf_le_add _ _ (by simp)) (inf_le_of_left_le (y.antitone ph))))
  have n := (abs_le.1 ((abs_rk_sub_le _ _).trans (dist_inf_inf (V.value (p.S ∪ p.T) 0) (y 0) ((y + w) 0) (y 0)))).1
  simp only [Function.comp, e, dist_self] at l n
  linarith [near _ d]

end Gaussian
end Maass.Legs.Patterns
