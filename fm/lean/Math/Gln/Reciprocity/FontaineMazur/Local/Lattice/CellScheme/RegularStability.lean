import Gln.Reciprocity.FontaineMazur.Local.Fibres.RegularFamily
import Gln.Reciprocity.FontaineMazur.Local.Fibres.Gauge
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart

open Real MeasureTheory Set CatZeroCone EuclideanCone

namespace FontaineMazurTheory.Local.Lattice.Scheme

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {W : Bundle Λ} {T : Sites K Λ} {g : Gauge K} {δ : Λ} {R d : ℝ}

theorem defect_le_add (hδ : 0 ≤ δ) {x y x' y' : RealFiltration W.Sub} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (dx : dist x x' ≤ d)
    (dy : dist y y' ≤ d) (one : d ≤ 1) : defect δ x y ≤ defect δ x' y' + (4 * R + 1) * d * size δ := by
  have s := size_nonneg hδ
  have r := (EuclideanCone.norm_nonneg x).trans hx
  have near (a b : RealFiltration W.Sub) : |‖a‖ - ‖b‖| ≤ dist a b := abs_dist_sub_le a b 0
  have sq {a b : RealFiltration W.Sub} (h : ‖a‖ ≤ R) (k : dist a b ≤ d) : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 + 2 * R * d := by
    have := abs_le.1 ((near a b).trans k)
    nlinarith [EuclideanCone.norm_nonneg a, sq_nonneg (‖a‖ - ‖b‖)]
  have := abs_pairing_sub_le hδ x x' y y'
  grw [hy, dx, show ‖x'‖ ≤ R + 1 by linarith [(abs_le.1 (near x x')).1], dy] at this
  unfold defect
  nlinarith [(abs_le.1 this).1, sq hx dx, sq hy dy]

theorem isRegular_of_near {y y' : Pt K → RealFiltration W.Sub} {ε ε' M M' t : ℝ} (h : T.IsRegular g ε M y) (ht : 0 ≤ t)
    (hε : 2 * ε ≤ ε') (hM : exp t * M ≤ M') (norm : ∀ x, ‖y' x‖ ≤ R)
    (near : ∀ d > 0, ∃ u₀, ∀ x : Pt K, u₀ ≤ x.u → dist (y' x) (y (x * .central (-t))) ≤ d) : T.IsRegular g ε' M' y' := by
  have r := (EuclideanCone.norm_nonneg _).trans (norm 1)
  have pos := h.pos
  have one := h.one_le
  have le : M ≤ M' := by nlinarith [one_le_exp ht]
  have pos' : 0 < M' := by linarith
  obtain ⟨d, hd, small⟩ := exists_between (show 0 < min (min 1 (ε / 2)) (ε ^ 2 / (4 * R + 1)) by positivity)
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀' (c := 4 * R + 1) (by positivity)] at small
  obtain ⟨⟨d₁, d₂⟩, d₃⟩ := small
  obtain ⟨a, near⟩ := near d hd
  have freq (x : Pt K) : (x * .central (-t)).freq = x.freq / exp t := by simp [Pt.freq, exp_add, exp_neg, div_eq_mul_inv]
  have shift {u} {x : Pt K} (h : max a (u + t) ≤ x.u) : u ≤ (x * .central (-t)).u := by simpa using le_of_max_le_right h
  have close {x x' : Pt K} (k : g.dist x x' ≤ M'⁻¹) : g.dist (x * .central (-t)) (x' * .central (-t)) ≤ M⁻¹ := by
    rw [g.dist_mul_right]; exact k.trans (inv_anti₀ (by linarith) le)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · obtain ⟨c, u, k⟩ := h.height
    refine ⟨c / exp t, max a (u + t), fun x hx => ?_⟩
    obtain ⟨z, k₁, k₂, k₃⟩ := k _ (shift hx)
    exact ⟨z, (dist_triangle _ (y (x * .central (-t))) _).trans (by linarith [near x (le_of_max_le_left hx)]), k₂.mono le,
      k₃.mono (by rw [freq]; exact le_of_eq (by ring))⟩
  · obtain ⟨u, k⟩ := h.continuous
    refine ⟨max a (u + t) + M'⁻¹, fun x x' hx dist => ?_⟩
    have k₁ : max a (u + t) ≤ x.u := by linarith [inv_pos.2 pos']
    have k₂ : max a (u + t) ≤ x'.u := by linarith [(Gauge.u_mem_of_dist_le dist).1]
    linarith [dist_triangle4_right (y' x) (y' x') (y (x * .central (-t))) (y (x' * .central (-t))), k _ _ (shift k₁) (close dist),
      near x (le_of_max_le_left k₁), near x' (le_of_max_le_left k₂)]
  obtain ⟨u, k⟩ := h.congruent
  refine ⟨max a (u + t), fun x hx η hη => ?_⟩
  obtain ⟨u', k⟩ := k _ (shift hx) η hη
  refine ⟨max a (u' + t), fun X hX A meas fin mem => ?_⟩
  have key := k _ (shift hX) A meas fin fun v hv => ⟨(mem v hv).1, by rw [← mul_assoc]; exact close (mem v hv).2⟩
  have int : Integrable (A.indicator (1 : T.Place → ℝ)) := (integrable_indicator_iff meas).2 (integrableOn_const fin)
  have ge : 0 ≤ T.depth A := T.chart.nonneg int fun _ => indicator_nonneg (by simp) _
  have sz : size (T.depth A) = volume.real A := (T.chart.size_eq int).trans (integral_indicator_one meas)
  obtain ⟨s, s₀, s₁, e⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x.freq / M' = s * (x.freq / exp t / M) :=
    ⟨exp t * M / M', by positivity, (div_le_one pos').2 hM, by field_simp⟩
  have lower {δ : Λ} (hδ : 0 ≤ δ) (p q : RealFiltration W.Sub) : defect (s • δ) p q ≤ s * defect δ p q := by
    simp only [defect, size_smul]; linarith [mul_pairing_le_pairing_smul hδ p q s₀ s₁]
  rw [freq, freq] at key
  grw [div_le_self X.frequency_pos₂.le (one_le_exp ht)] at key
  refine (defect_le_add (smul_nonneg (by positivity) ge) (norm X) (norm x) (near X (le_of_max_le_left hX))
    (near x (le_of_max_le_left hx)) d₁.le).trans ?_
  rw [size_smul, sz, e, mul_smul]
  grw [lower (smul_nonneg (by positivity) ge), key, d₃.le, ← hε]
  nlinarith [show 0 ≤ η * X.freq by positivity, show 0 ≤ ε ^ 2 * (s * (x.freq / exp t / M) * volume.real A) by positivity]

end FontaineMazurTheory.Local.Lattice.Scheme
