import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Balls.Defs

namespace SteinbergRankThree.Balls
open Maass Divisor Filter Topology MeasureTheory Metric

variable {G : HaarGroup} {A : Type*} [NormedRing A] {ρ : G →* A}

theorem eventually_mul_le (C : ℝ) {δ : ℝ} (d : 0 < δ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, C * ε ≤ δ :=
  nhdsWithin_le_nhds (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually_le_const d)

theorem eventually_mul_mem (β : Profile G) {O : Set G} (o : IsOpen O) (s : tsupport β ⊆ O) : ∀ᶠ x in 𝓝 1, ∀ u, 0 < β u → u * x ∈ O :=
  let ⟨_, w, l⟩ := compact_open_separated_mul_right β.hasCompactSupport o s
  mem_of_superset w fun _ m _ p => l (Set.mul_mem_mul (subset_tsupport _ p.ne') m)

theorem area_add_smul_le (β χ : Profile G) {s : ℝ} (p : 0 ≤ s) (l : s ≤ 1) : (β + s • χ).area ≤ β.area + s * (β + χ).area := by
  have i := (β + χ).integrable_sq.const_mul s
  rw [area, area, area, ← integral_const_mul, ← integral_add β.integrable_sq i]
  refine integral_mono (integrable_sq _) (β.integrable_sq.add i) fun g => ?_
  simp only [Divisor.add_apply, Divisor.smul_apply, max_eq_left p]
  nlinarith [mul_nonneg p (sq_nonneg (β g)), mul_nonneg (mul_nonneg p (sub_nonneg.2 l)) (sq_nonneg (χ g))]

def IsRealPart (ρ : G →* A) : Prop := ∀ W ∈ 𝓝 (1 : G), ∃ O, IsClopen O ∧ 1 ∈ O ∧ ∀ᶠ g in comap ρ (𝓝 1), g ∈ O → g ∈ W

theorem IsRealPart.frequently_lipschitz (h : IsRealPart ρ) (c : Continuous ρ) :
    ∃ᶠ β : Profile G in thin G, ∀ᶠ x in 𝓝 1, ∀ u, 0 < β u → β u ≤ β (u * x) + 2 * ‖ρ x - 1‖ := fun n => by
  obtain ⟨W, w, δ, d, n⟩ := eventually_thin.1 n
  obtain ⟨K, k, s, cK⟩ := local_compact_nhds w
  obtain ⟨O, o, one, e⟩ := h K k
  obtain ⟨R, p, e⟩ := (nhds_basis_ball.comap ρ).eventually_iff.1 e
  obtain ⟨r, p, r1, rδ, rR⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ δ ∧ r ≤ R := ⟨min 1 (min δ R), by positivity, by simp⟩
  let f := O.indicator fun g => max (r - ‖ρ g - 1‖) 0
  have a {g} (z : f g ≠ 0) : g ∈ O ∧ ‖ρ g - 1‖ < r := by simpa [f] using z
  have b : f.support ⊆ K := fun g z => e (mem_ball_iff_norm.2 ((a z).2.trans_le rR)) (a z).1
  let β := ofFun f (Set.indicator_nonneg (by simp)) (o.continuous_indicator (by fun_prop)) (.of_support_subset_isCompact cK b)
  have v {g} (m : g ∈ O) : β g = max (r - ‖ρ g - 1‖) 0 := by simp [β, f, m]
  refine n β (fun z => by simpa [z, p.le, p.ne] using v one) (b.trans s)
    (fun g => show f g ≤ δ from Set.indicator_apply_le' (fun _ => max_le (by linarith [norm_nonneg (ρ g - 1)]) d.le) fun _ => d.le) ?_
  filter_upwards [eventually_mul_mem β o.2 (closure_minimal (fun _ z => (a z).1) o.1)] with x m u q
  obtain ⟨i, l⟩ := a q.ne'
  have : ‖ρ (u * x) - 1‖ ≤ ‖ρ u - 1‖ + ‖ρ x - 1‖ + ‖ρ u - 1‖ * ‖ρ x - 1‖ := by
    grw [← norm_mul_le, ← norm_add₃_le, map_mul]; exact (congrArg _ (by noncomm_ring)).le
  grw [v i, v (m u q), max_eq_left (by linarith), ← le_max_left]
  nlinarith [norm_nonneg (ρ x - 1)]

variable [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem eventually_le_volume (c : Continuous ρ) {W : Set G} (w : W ∈ 𝓝 1) (cW : IsCompact W) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ (2 * Module.finrank ℝ A + 1) ≤ volume.real (W ∩ {x | ‖ρ x - 1‖ ≤ ε}) := by
  borelize A
  obtain ⟨K, ⟨k, cK⟩, s⟩ := ((compact_basis_nhds (1 : G)).prod_self).eventually_iff.1
    (nhds_prod_eq (X := G) (Y := G) ▸ (Continuous.tendsto' (f := fun p : G × G => p.1⁻¹ * p.2) (by fun_prop) (1, 1) 1 (by simp)).eventually_mem w)
  obtain ⟨R, r⟩ := cK.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨C, i⟩ := cK.exists_bound_of_continuousOn (f := fun g => ρ g⁻¹) (by fun_prop)
  let μ : Measure A := .addHaar
  have p : 0 < μ.real (closedBall 0 1) * volume.real K := mul_pos
    (ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne)
    (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ k).ne' cK.measure_ne_top)
  filter_upwards [self_mem_nhdsWithin, eventually_mul_le 1 one_pos, eventually_mul_le (2 * C) one_pos,
    eventually_mul_le (μ.real (closedBall 0 (R + 1))) p] with ε (e : 0 < ε) e1 eC eR
  set B := W ∩ {x | ‖ρ x - 1‖ ≤ ε}
  let S := {p : G × A | p.1 ∈ K ∧ dist p.2 (ρ p.1) ≤ ε ^ 2}
  have m : MeasurableSet S := ((cK.isClosed.preimage continuous_fst).inter
    (isClosed_le (f := fun p : G × A => dist p.2 (ρ p.1)) (by fun_prop) continuous_const)).measurableSet
  have l : μ (closedBall 0 (ε ^ 2)) * volume K ≤ volume B * μ (closedBall 0 (R + 1)) := by
    rw [← lintegral_indicator_const cK.measurableSet, ← lintegral_indicator_const measurableSet_closedBall]
    trans volume.prod μ S
    · rw [Measure.prod_apply m]
      exact lintegral_mono (Set.indicator_le fun g h => (μ.addHaar_closedBall_center (ρ g) _).ge.trans (measure_mono fun _ d => ⟨h, d⟩))
    rw [Measure.prod_apply_symm m]
    refine lintegral_mono fun a => ?_
    obtain z | ⟨g, h, d⟩ := ((·, a) ⁻¹' S).eq_empty_or_nonempty
    · simp [z]
    rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 (by nlinarith [norm_le_of_mem_closedBall d, r g h])), ← measure_preimage_mul _ g⁻¹ B]
    refine measure_mono fun x ⟨h', d'⟩ => ⟨s (x := (g, x)) ⟨h, h'⟩, ?_⟩
    calc ‖ρ (g⁻¹ * x) - 1‖ = ‖ρ g⁻¹ * (ρ x - ρ g)‖ := by simp [mul_sub, ← map_mul]
      _ ≤ ‖ρ g⁻¹‖ * (ε ^ 2 + ε ^ 2) := by grw [norm_mul_le, ← dist_eq_norm, dist_triangle_left _ _ a]; gcongr
      _ ≤ ε := by grw [i g h]; nlinarith
  have l := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top_of_subset Set.inter_subset_left cW.measure_ne_top) measure_closedBall_lt_top.ne) l
  simp only [ENNReal.toReal_mul, ← measureReal_def] at l
  rw [μ.addHaar_real_closedBall' 0 (sq_nonneg ε), ← pow_mul] at l
  refine le_of_mul_le_mul_left ?_ p
  linear_combination ε * l + volume.real B * eR

theorem IsRealPart.hasBalls (h : IsRealPart ρ) (c : Continuous ρ) : HasBalls G := by
  refine ⟨4 * Module.finrank ℝ A + 6, (h.frequently_lipschitz c).mono fun β lip U u V v => ?_⟩
  obtain ⟨W, w, δ, d, u⟩ := eventually_thin.1 u
  obtain ⟨L, cL, sL, lV⟩ := exists_compact_between β.hasCompactSupport isOpen_interior (subset_interior_iff_mem_nhdsSet.2 v)
  obtain ⟨χ, -, sχ, one, -⟩ := (⊥ : Level G).exists_cutoff cL (by rintro g m _ ⟨⟩; simpa) (subset_interior_iff_mem_nhdsSet.1 lV)
  obtain ⟨O, good, o, m⟩ := _root_.eventually_nhds_iff.1 ((lip.and (eventually_mul_mem β isOpen_interior sL)).and w)
  obtain ⟨K, k, sK, cK⟩ := local_compact_nhds (o.mem_nhds m)
  have t : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    ((continuous_pow 2).tendsto' 0 0 (by simp)).inf (tendsto_principal_principal.2 fun _ p => pow_pos (M₀ := ℝ) p 2)
  filter_upwards [self_mem_nhdsWithin, t.eventually (eventually_le_volume c k cK), t.eventually (eventually_mul_le 1 d),
    t.eventually (eventually_mul_le 5 one_pos), eventually_mul_le (5 * (β + χ).area) one_pos] with ε (e : 0 < ε) vol eδ e1 eA
  have p := pow_pos e 2
  obtain ⟨α, top, sα, le⟩ := exists_profile (cK.inter_right (isClosed_le (f := fun x => ‖ρ x - 1‖) (by fun_prop) (continuous_const (y := ε ^ 2))))
    (o.inter (isOpen_lt (f := fun x => ‖ρ x - 1‖) (by fun_prop) (continuous_const (y := 2 * ε ^ 2))))
    fun x m => ⟨sK m.1, m.2.out.trans_lt (by linarith)⟩
  have val (x) : (ε ^ 2 • α) x = ε ^ 2 * α x := by simp [p.le]
  have s {x} (n : (ε ^ 2 • α) x ≠ 0) := sα (right_ne_zero_of_mul (val x ▸ n))
  refine ⟨ε ^ 2 • α, u _ (fun z => ?_) (fun x n => (good x (s n).1).2) fun x => by grw [val, le]; linarith, β + (5 * ε ^ 2) • χ,
    fun g x a b => ?_, fun g => le_add_of_nonneg_right (nonneg _ g), ?_, ?_, ?_⟩
  · simpa [z, top 1 ⟨mem_of_mem_nhds k, by simp [p.le]⟩, p.ne] using val 1
  · obtain ⟨m, n⟩ := s b.ne'
    obtain ⟨l, i⟩ := (good x m).1
    grw [val, le, Divisor.add_apply, Divisor.smul_apply, smul_eq_mul, one _ (interior_subset (i g a)), ← le_max_left, l g a]
    linarith [n.out]
  · rw [tsupport_add_eq]; exact Set.union_subset (subset_of_mem_nhdsSet v) ((tsupport_smul_subset ..).trans sχ)
  · grw [area_add_smul_le β χ (by positivity) e1]; nlinarith
  · grw [← le_area (ψ := ε ^ 2 • α) p.le fun x m => by rw [val, top x m, mul_one], ← vol]
    exact le_of_eq (by ring)

end SteinbergRankThree.Balls
