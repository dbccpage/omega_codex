import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Kakutani
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Density
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine.Hahn

variable {Λ : DepthSpace} {P δ δ' : Λ}

theorem exists_bad {F : Λ → ℝ} {C m r : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C) (pos : 0 < r)
    (add : ∀ δ η : Λ, δ ⊓ η = 0 → F (δ + η) = F δ + F η)
    (lip : ∀ δ η : Λ, 0 ≤ δ → 0 ≤ η → |F δ - F η| ≤ C * ‖δ - η‖) (nonneg : ∀ δ, 0 ≤ δ → 0 ≤ F δ)
    (anti : ∀ δ, 0 ≤ δ → AntitoneOn (fun t : ℝ => F (t • δ) / t) (Ioi 0)) (le : ∀ t > (0 : ℝ), F (t • P) ≤ t * r * m) :
    ∃ b ∈ Icc 0 P, size b ≤ m ∧ ∀ d ∈ Icc 0 (P - b), ∀ t > (0 : ℝ), F (t • d) ≤ r * size (t • d) := by
  obtain ⟨X, _, μ, c, _, rfl, onto⟩ := Depth.exists_chart hP
  obtain ⟨Φ, hΦ⟩ := (c.isPlacewise hC add lip).exists_integrand
  have one : Integrable (1 : X → ℝ) μ := integrable_const 1
  have int (t : ℝ) : Integrable (Φ · t) μ := hΦ.integrable (integrable_const t)
  have eq {A} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) : ∫ x in A, Φ x t ∂μ = F (t • c (A.indicator 1)) := by
    rw [← hΦ.const_eq hA (measure_ne_top μ A) ht.le, c.indicator_const hA (measure_ne_top μ A)]
  have part {A} (hA : MeasurableSet A) := c.indicator_nonneg one zero_le_one hA
  have meas (t : ℝ) : MeasurableSet {x | r * t < Φ x t} := measurableSet_lt measurable_const (hΦ.measurable_left t)
  have markov {t : ℝ} (ht : 0 < t) : μ.real {x | r * t < Φ x t} ≤ m := by
    have a := setIntegral_ge_of_const_le_real (meas t) (measure_ne_top μ _) (fun x (h : r * t < Φ x t) => h.le) (int t).integrableOn
    have b := integral_add_compl (meas t) (int t)
    rw [← setIntegral_univ (μ := μ), eq .univ ht, indicator_univ, eq (meas t).compl ht] at b
    exact le_of_mul_le_mul_left (by linarith [le t ht, nonneg _ (smul_nonneg ht.le (part (meas t).compl))]) (mul_pos pos ht)
  obtain ⟨s, -, spos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let B := ⋃ N, ⋂ n ≥ N, {x | r * s n < Φ x (s n)}
  have hB : MeasurableSet B := .iUnion fun _ => .iInter fun _ => .iInter fun _ => meas _
  have mono (n) : ∀ᵐ x ∂μ, ∀ t, Φ x (max (s n) t) / max (s n) t ≤ Φ x (s n) / s n := by
    have p t : 0 < max (s n) t := lt_max_of_lt_left (spos n)
    refine ae_forall_of_isClosed (fun x => isClosed_le
      (((hΦ.continuous x).comp (by fun_prop)).div (by fun_prop) fun t => (p t).ne') continuous_const) fun t => ?_
    refine ae_le_of_forall_setIntegral_le ((int _).div_const _) ((int _).div_const _) fun A hA _ => ?_
    rw [integral_div, integral_div, eq hA (p t), eq hA (spos n)]
    exact anti _ (part hA) (spos n) (p t) (le_max_left ..)
  refine ⟨c (B.indicator 1), ⟨part hB, c.indicator_le one zero_le_one hB⟩, ?_, fun d hd t ht => ?_⟩
  · rw [c.size_eq (one.indicator hB), integral_indicator_one hB]
    refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ B)).comp (tendsto_measure_iUnion_atTop
      fun _ _ h => biInter_subset_biInter_left fun _ => h.trans)) fun n => ?_
    exact (measureReal_mono (iInter₂_subset n le_rfl)).trans (markov (spos n))
  obtain ⟨f, hf, range, rfl⟩ := onto 0 1 d (by simpa using hd.1) (by simpa using hd.2.trans (sub_le_self _ (part hB)))
  replace hf : Integrable f μ := .of_mem_Icc 0 1 hf.aemeasurable (.of_forall range)
  have off := hd.2
  rw [← c.indicator_add_compl one hB, add_sub_cancel_left, c.le_iff hf (one.indicator hB.compl)] at off
  rw [← c.fun_const_mul t hf, hΦ.eq (hf.const_mul t) fun x => mul_nonneg ht.le (range x).1, c.size_eq (hf.const_mul t),
    ← integral_const_mul]
  refine integral_mono_ae (hΦ.integrable (hf.const_mul t)) ((hf.const_mul t).const_mul r) ?_
  filter_upwards [ae_all_iff.2 mono, off] with x mono off
  obtain e | fx := (range x).1.eq_or_lt
  · simp [← e, hΦ.zero]
  have good : x ∉ B := fun h => fx.not_ge (by simpa [h] using off)
  have often : ∃ᶠ n in atTop, Φ x (s n) ≤ r * s n := by simpa [B, frequently_atTop] using good
  obtain ⟨n, hn, small⟩ := (often.and_eventually (lim.eventually_le_const (mul_pos ht fx))).exists
  have := (mono n (t * f x)).trans ((div_le_iff₀ (spos n)).2 hn)
  rwa [max_eq_right small, div_le_iff₀ (mul_pos ht fx)] at this

variable {E : Bundle Λ} {a z : RealFiltration E.Sub}

def excess (a z : RealFiltration E.Sub) (δ : Λ) : ℝ := pairing δ a z - size δ * ⟪a, z⟫

theorem abs_excess_sub_le {R : ℝ≥0} (ha : a.IsBounded R) (hz : z.IsBounded R) (h : 0 ≤ δ) (h' : 0 ≤ δ') :
    |excess a z δ - excess a z δ'| ≤ (2 * R ^ 2 * E.dim + |⟪a, z⟫|) * ‖δ - δ'‖ := by
  have key {δ δ' : Λ} (h : 0 ≤ δ) (h' : 0 ≤ δ') : relVal (filtLat δ z) (filtLat δ' z) ≤ R * ‖δ - δ'‖ * E.dim := by
    simpa [norm_eq_size_abs] using Bundle.Lat.relVal_le_of_le_vadd (smul_nonneg R.coe_nonneg (abs_nonneg _))
      (filtLat_le_vadd_filtLat h h' hz R.2)
  rw [excess, excess, sub_sub_sub_comm, ← sub_mul, ← size_sub, pairing_eq_lovasz_vol h hz, pairing_eq_lovasz_vol h' hz]
  grw [abs_sub, abs_lovasz_vol_sub_le ha R.2, dist_eq_relVal_add_relVal, key h h', key h' h, abs_mul, abs_size_le,
    norm_sub_rev δ']
  linarith

theorem exists_bounded (a z : RealFiltration E.Sub) {η : ℝ} (pos : 0 < η) :
    ∃ R, ∀ δ, 0 ≤ δ → |excess a z δ - excess (a.truncate R) (z.truncate R) δ| ≤ size δ * η := by
  have ha := a.tendsto_truncate
  have hz := z.tendsto_truncate
  have cont : Continuous fun v : RealFiltration E.Sub × RealFiltration E.Sub =>
    ‖z‖ * dist a v.1 + ‖v.1‖ * dist z v.2 + |⟪a, z⟫ - ⟪v.1, v.2⟫| := by
    simp only [EuclideanCone.inner_def, EuclideanCone.norm_def]; fun_prop
  obtain ⟨R, hR⟩ := (((cont.tendsto' (a, z) 0 (by simp)).comp (ha.prodMk_nhds hz)).eventually_le_const pos).exists
  refine ⟨R, fun δ h => ?_⟩
  have s := size_nonneg h
  grw [excess, excess, sub_sub_sub_comm, abs_sub, abs_pairing_sub_le h, ← mul_sub, abs_mul, abs_of_nonneg s, ← hR]
  dsimp
  linarith

theorem exists_bad_pairing {ε η r : ℝ} (hP : 0 ≤ P) (pos : 0 < r) (hε : 0 ≤ ε) (hη : 0 < η)
    (le : ∀ t > (0 : ℝ), excess a z (t • P) ≤ t * size P * (ε * r)) :
    ∃ b ∈ Icc 0 P, size b ≤ 2 * (ε + η) * size P ∧ ∀ d ∈ Icc 0 (P - b), ∀ t > (0 : ℝ),
      excess a z (t • d) ≤ size (t • d) * r := by
  obtain ⟨R, hR⟩ := exists_bounded a z (lt_min (mul_pos hη pos) (half_pos pos))
  have dim : 0 ≤ E.dim := CompleteMetricLattice.val_nonneg _
  obtain ⟨b, hb, small, good⟩ := exists_bad (F := excess (a.truncate R) (z.truncate R)) (m := 2 * (ε + η) * size P) hP
    (hC := by positivity) (half_pos pos) (fun δ η h => by simp only [excess, pairing_add_depth h, size_add]; ring)
    (fun _ _ => abs_excess_sub_le (isBounded_truncate ..) (isBounded_truncate ..))
    (fun _ h => sub_nonneg.2 (inner_le_pairing h ..))
    (fun δ h s (hs : 0 < s) t (ht : 0 < t) le => by
      simpa [excess, sub_div, mul_assoc, hs.ne', ht.ne'] using antitoneOn_pairing_div h _ _ hs ht le)
    fun t ht => by
      have h := smul_nonneg ht.le hP
      have := (abs_le.1 ((hR _ h).trans (mul_le_mul_of_nonneg_left (min_le_left ..) (size_nonneg h)))).1
      rw [size_smul] at this
      linarith [le t ht]
  refine ⟨b, hb, small, fun d hd t ht => ?_⟩
  have h := smul_nonneg ht.le hd.1
  linarith [good d hd t ht, le_of_abs_le ((hR _ h).trans (mul_le_mul_of_nonneg_left (min_le_right ..) (size_nonneg h)))]

theorem exists_good {J : Type*} [Countable J] {ε r : J → ℝ} (hP : 0 ≤ P) (pos : ∀ j, 0 < r j) (hε : ∀ j, 0 ≤ ε j)
    (summable : Summable ε) {η : ℝ} (hη : 0 < η) : ∃ s : Finset J, ∀ a z : J → RealFiltration E.Sub,
    (∀ j, ∀ t > (0 : ℝ), excess (a j) (z j) (t • P) ≤ t * size P * (ε j * r j)) →
    ∃ e ∈ Icc 0 P, (1 - η) * size P ≤ size e ∧ ∀ j ∉ s, ∀ d ∈ Icc 0 e, ∀ t > (0 : ℝ),
      excess (a j) (z j) (t • d) ≤ size (t • d) * r j := by
  obtain ⟨w, wpos, _, sum, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero J
  have total := (summable.add (NNReal.summable_coe.2 sum.summable)).mul_left 2
  obtain ⟨s, hs⟩ := ((tendsto_tsum_compl_atTop_zero fun j => 2 * (ε j + w j)).eventually_le_const hη).exists
  refine ⟨s, fun a z le => ?_⟩
  choose b hb small good using fun j : {j // j ∉ s} => exists_bad_pairing hP (pos j) (hε j) (η := w j) (wpos j) (le j)
  have bound := (total.subtype (· ∉ s)).hasSum.mul_right (size P)
  have norm j := (norm_eq_size (hb j).1).trans_le (small j)
  have sum := Summable.of_norm_bounded bound.summable norm
  refine ⟨(P - ∑' j, b j) ⊔ 0, ⟨le_sup_right, sup_le (sub_le_self _ (tsum_nonneg fun j => (hb j).1)) hP⟩, ?_,
    fun j hj d hd => good ⟨j, hj⟩ d ⟨hd.1, hd.2.trans (sup_le
      (sub_le_sub_left (sum.le_tsum _ fun j _ => (hb j).1) _) (sub_nonneg.2 (hb _).2))⟩⟩
  have := ((le_of_abs_le (abs_size_le _)).trans (tsum_of_norm_bounded bound norm)).trans
    (mul_le_mul_of_nonneg_right hs (size_nonneg hP))
  grw [← le_sup_left, size_sub]
  linarith

end FontaineMazurTheory.Fine.Hahn
