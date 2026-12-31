import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Density

noncomputable section
namespace QuaternionForms.Supplement
open Set Function Filter Topology MeasureTheory Quaternion Spin
open scoped ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {Z : Shape D} {σ : D}

def Steep (Z : Shape D) : Prop := ∃ c ≠ 0, ∃ η > 0, ∀ (n : ℕ) σ, 0 < pos σ → 2 ^ n * pos σ ≤ η → c * .ofReal (2 ^ n) ≤ Z.density 1 1 σ

theorem Steep.exists_top (h : Steep Z) (l : Scaled.Line D) : ∃ η, Z.measure 1 1 (pos ⁻¹' Icc 0 η) = ⊤ := by
  obtain ⟨c, z, η, p, h⟩ := h
  refine ⟨η, not_not.1 fun f => ?_⟩
  let V (n : ℕ) : Set D := pos ⁻¹' Ioc 0 (η / 2 ^ n)
  have m n : MeasurableSet (V n) := continuous_pos.measurable measurableSet_Ioc
  have a : Antitone V := fun i j k => preimage_mono (Ioc_subset_Ioc_right (by gcongr; norm_num))
  have e : ⋂ n, V n = ∅ := eq_empty_of_forall_notMem fun σ k => (mem_iInter.1 k 0).1.not_ge <|
    ge_of_tendsto' ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop η) fun n => (mem_iInter.1 k n).2
  have t := tendsto_measure_iInter_atTop (μ := Z.measure 1 1) (fun n => (m n).nullMeasurableSet) a
    ⟨0, ne_top_of_le_ne_top f (measure_mono (preimage_mono (by simpa using Ioc_subset_Icc_self)))⟩
  have : c * .ofReal η ≤ _ := ge_of_tendsto' t fun n => by
    rw [comp_apply, Shape.measure, withDensity_apply _ (m n)]
    refine le_trans ?_ (setLIntegral_mono (by fun_prop) fun σ k => h n σ k.1 ((le_div_iff₀' (by positivity)).1 k.2))
    rw [setLIntegral_const, l.measurePreserving.measure_preimage measurableSet_Ioc.nullMeasurableSet, Real.volume_Ioc, mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), sub_zero, mul_div_cancel₀ _ (by positivity)]
  simp [e, z, p.not_ge] at this

theorem Steep.of_conj {g : S3} (h : Steep (Z.conj g)) : Steep Z := by
  have e σ : (Z.conj g).density 1 1 σ = Z.density 1 1 σ := by
    have := (Z.conj g).density_mul_left 1 1 (inv_ne_zero (ne_zero_of_mem_unit_sphere g)) σ
    rw [← Z.density_conj 1 1 g]
    rw [← ofReal_norm] at this
    simpa using this.symm
  simpa only [Steep, e] using h

theorem steep_of_circle (l : Scaled.Line D) (i : Injective (pos : D → ℝ)) (e : Z.H = circle ∨ Z.H = pin) : Steep Z := by
  refine ⟨1, one_ne_zero, 1 / 2, by norm_num, fun n σ p k => ?_⟩
  obtain ⟨τ, t⟩ := l (pos σ / 2)
  have s : τ * τ = σ := i (by rw [pos_mul, t, add_halves])
  have m : Z.rot τ * Z.rot τ ∈ Z.H := by
    have := Z.rot_mem_normalizer τ
    rcases e with e | e <;> rw [e] at this ⊢
    · rcases mem_pin.1 this with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [mem_circle, a, b]
    · rw [normalizer_pin] at this; exact mul_mem this this
  have g : (σ, 1) ∈ Z.graph := s ▸ (Z.mem_graph_of_mem (Z.rot_mul_mem τ τ)).2 (by rw [mul_one]; exact inv_mem m)
  have r : |Real.exp (-(pos σ / 2))| < 1 := by simpa using p
  have b (j : ℕ) (a : (0 : ℝ) < j) (b : (j : ℝ) ≤ 4) : ENNReal.ofReal (2 ^ n) ≤ .ofReal (1 - Real.exp (-(pos σ / 2)) ^ j)⁻¹ := by
    rw [← Real.exp_nat_mul, ← one_div]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith)))).2 ?_)
    have : 1 - Real.exp (j * -(pos σ / 2)) ≤ 2 * pos σ := by nlinarith [Real.add_one_le_exp (j * -(pos σ / 2))]
    nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
  rw [Rep.density ⟨1, g, rfl⟩, one_mul, one_mul, smul_inv₀, ← Real.exp_neg, Metric.unitSphere.coe_one, inv_one]
  rcases e with e | e
  · rw [e, newton_circle_one r]; exact b 2 (by norm_num) (by norm_num)
  · rw [e, newton_pin_one r]; exact b 4 (by norm_num) (by norm_num)

theorem steep_of_finite (l : Scaled.Line D) (i : Injective (pos : D → ℝ)) (ne : Z.H ≠ ⊤) [Finite Z.H] : Steep Z := by
  have := Fintype.ofFinite Z.H
  obtain ⟨δ, p, d, gap⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ ∀ h ∈ Z.H, ‖1 - h.1‖ < 8 * δ → h = 1 := by
    obtain ⟨ε, p, h⟩ := Metric.isOpen_iff.1 ((toFinite (Z.H : Set S3)).sdiff (t := {1})).isClosed.isOpen_compl 1 (by simp)
    refine ⟨min (ε / 8) (1 / 2), by positivity, min_le_right .., fun g m k => not_not.1 fun n => h (a := g) ?_ ⟨m, n⟩⟩
    rw [Metric.mem_ball', Subtype.dist_eq, dist_eq_norm]
    exact k.trans_le (by linarith [min_le_left (ε / 8) (1 / 2)])
  obtain ⟨η, q, near⟩ : ∃ η > 0, ∀ σ : D, 0 < pos σ → pos σ ≤ η → ∃ w, Rep Z σ⁻¹ w ∧ ‖1 - w‖ ≤ δ := by
    have o : IsOpen {σ | (ENNReal.ofReal δ ^ 2)⁻¹ < Z.density 1 1 σ} := isOpen_lt continuous_const (by fun_prop)
    have t : Z.density 1 1 1 = ⊤ := by rw [(rep_one Z).density, newton_eq_top_iff ne]; exact ⟨1, one_mem _, by simp⟩
    obtain ⟨ε, q, h⟩ := Metric.isOpen_iff.1 (l.isOpenMap _ o) 0 ⟨1, by simp [t, lt_top_iff_ne_top, p], pos_one⟩
    refine ⟨ε / 2, by positivity, fun σ a b => ?_⟩
    have k := i.mem_set_image.1 (h (a := pos σ) (by simp [abs_of_pos a]; linarith))
    by_contra! f
    refine (lintegral_le_const ((ae_haarOn Z.H).mono fun g m => ?_)).not_gt k
    have := f _ (by simpa using (rep_u Z σ).inv.mul (rep_one_iff.2 ⟨g, m, rfl⟩))
    rw [one_mul, ← ofReal_norm]; gcongr
  have key (n : ℕ) (σ : D) (a : 0 < pos σ) (b : 2 ^ n * pos σ ≤ η) : ∃ w, Rep Z σ⁻¹ w ∧ ‖1 - w‖ ≤ δ ∧ 2 ^ n * ‖1 - w‖ ^ 2 ≤ 1 := by
    induction n generalizing σ with
    | zero => exact (near σ a (by simpa using b)).imp fun w h => ⟨h.1, h.2, by nlinarith [norm_nonneg (1 - w), h.2]⟩
    | succ n ih =>
      obtain ⟨w, r, h⟩ := near σ a ((le_mul_of_one_le_left a.le (one_le_pow₀ one_le_two)).trans b)
      obtain ⟨w', r', h', k⟩ := ih (σ * σ) (by rw [pos_mul]; positivity) (by rw [pos_mul]; rw [pow_succ] at b; linarith)
      obtain ⟨g, m, e⟩ := rep_one_iff.1 (show Rep Z 1 (w'⁻¹ * (w * w)) by simpa [mul_assoc] using r'.inv.mul (r.mul r))
      rw [inv_mul_eq_iff_eq_mul₀ r'.ne_zero] at e
      have s : ‖1 - w * w‖ = ‖1 - w‖ * ‖2 - (1 - w)‖ := by rw [← norm_mul, ← one_add_one_eq_two]; congr 1; noncomm_ring
      have two : ‖(2 : ℍ)‖ = 2 := (norm_coe 2).trans Real.norm_two
      have lo := norm_sub_norm_le 2 (1 - w)
      have hi := norm_sub_le 2 (1 - w)
      have z := norm_nonneg (1 - w)
      obtain rfl := gap g m <| by
        have f : ‖w'‖ * ‖1 - g.1‖ ≤ ‖1 - w * w‖ + ‖1 - w'‖ := by
          rw [← norm_mul, mul_sub, ← e]; exact le_of_eq_of_le (by simp) (norm_sub_le ..)
        have := norm_sub_norm_le 1 w'
        rw [norm_one] at this
        nlinarith [norm_nonneg (1 - g.1)]
      rw [Metric.unitSphere.coe_one, mul_one] at e
      rw [← e, s, mul_pow] at k
      have f : 2 ≤ ‖2 - (1 - w)‖ ^ 2 := by nlinarith
      exact ⟨w, r, h, le_trans (by rw [pow_succ, mul_assoc, mul_comm 2]; gcongr) k⟩
  refine ⟨(Fintype.card Z.H : ℝ≥0∞)⁻¹, by simp, η, q, fun n σ a b => ?_⟩
  obtain ⟨w, r, -, k⟩ := key n σ a b
  rw [← inv_inv σ, r.inv.density, newton_finite]
  gcongr
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ 1))
  rw [ENNReal.le_inv_iff_mul_le, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
  simpa using k

theorem steep (l : Scaled.Line D) (i : Injective (pos : D → ℝ)) (ne : Z.H ≠ ⊤) : Steep Z := by
  rcases classification Z.H with f | ⟨g, e⟩ | ⟨g, e⟩ | e
  · exact steep_of_finite l i ne
  · exact .of_conj (g := g⁻¹) (steep_of_circle l i (by simp [e]))
  · exact .of_conj (g := g⁻¹) (steep_of_circle l i (by simp [e]))
  · exact (ne e).elim

theorem not_finiteAt (l : Scaled.Line D) (n : Z.image (inertia D) ≠ ⊤) : ¬(Z.measure 1 1).FiniteAtFilter (𝓝 1) := by
  have l' : Scaled.Line (D ⧸ inertia D) := fun t => let ⟨σ, e⟩ := l t; ⟨σ, e⟩
  obtain ⟨η, e⟩ := (steep l' injective_pos (Z.base_H ▸ n)).exists_top l'
  rw [Z.measure_base _ _ measurableSet_Icc] at e
  rintro ⟨V, m, f⟩
  refine ((Scaled.isCompact_pos 0 η).measure_lt_top_of_nhdsWithin fun σ _ => Measure.FiniteAtFilter.inf_of_left ?_).ne e
  by_cases! h : ∀ g ∈ Z.H, 1 ≠ 1 * (Z.u σ)⁻¹ * g.1
  · exact Z.finiteAt_measure (newton_lt_top h).ne
  obtain ⟨g, k, h⟩ := h
  have : Z.measure 1 1 = Z.measure 1 (1 * (Z.u σ)⁻¹) := congrArg (haar D).withDensity <| funext fun τ => by
    have r : Rep Z σ⁻¹ 1 := by rw [h]; simpa using (rep_u Z σ).inv.mul (rep_one_iff.2 ⟨g, k, rfl⟩)
    rw [Z.density_move_right, ← inv_inv σ, ((rep_u Z τ).mul r.inv).density, inv_one, mul_one, Shape.density]
  rw [this, Z.measure_move_right] at f
  exact ⟨_, (continuous_mul_const σ⁻¹).tendsto' σ 1 (by simp) m, (Measure.le_map_apply (by fun_prop) V).trans_lt f⟩

end QuaternionForms.Supplement
