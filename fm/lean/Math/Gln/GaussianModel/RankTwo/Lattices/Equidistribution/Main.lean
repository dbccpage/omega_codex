import Gln.GaussianModel.RankTwo.Lattices.Equidistribution.BoxInterior
import Gln.GaussianModel.RankTwo.Lattices.Equidistribution.SmallPerturbations

noncomputable section
namespace RankTwoForms.Lattices.Spread
open Filter MeasureTheory ProbabilityTheory Set
set_option maxRecDepth 4000
variable {R W δ : ℝ} {h : G} {c : Plane} {N : Ideal FldInt}

theorem injOn_ball (l : size h ^ 2 * (3 * δ) < 1) (o : δ ≤ 1) : InjOn ((↑) : G → G ⧸ Γm N) ((· * h) '' {v | move v ≤ δ}) := by
  rintro _ ⟨v, a, rfl⟩ _ ⟨w, b, rfl⟩ e
  refine inv_mul_eq_one.1 (eq_one_of_move (QuotientGroup.eq.1 e) (lt_of_le_of_lt ?_ l))
  grw [show (v * h)⁻¹ * (w * h) = h⁻¹ * (v⁻¹ * w) * h⁻¹⁻¹ by group, move_conj_le, size_inv, move_mul o ((move_inv v).trans_le a) b]

theorem boxLaw_level (k) : (boxLaw c R W).map (ofParts 1 k * ·) = boxLaw c R W := by
  rw [boxLaw, ProbabilityTheory.cond, Measure.map_smul _ (by fun_prop)]
  nth_rw 2 [← box_level k]
  rw [← Measure.restrict_map (by fun_prop) measurableSet_box, map_mul_left_eq_self]

theorem random_narrow : ∀ᶠ m : ℝ in atTop, ∀ N ≠ (0 : Ideal FldInt), Ideal.absNorm N ≤ m → ∀ q ≥ m ^ (42 * fldDeg + 14), ∀ R, R = q ^ 100 → ∀ c : Plane, ‖c‖ ≤ 2 * R →
    ∀ W ∈ Icc 1 m, ∀ h, size h ≤ m → Random (Γm N) (16 * loss / m) ((boxLaw c R W).map (· * h)) := by
  classical
  obtain ⟨a, a0, vol⟩ := volume_move
  filter_upwards [eventually_ge_atTop 9, (eventually_ge_atTop (‖toAdele auxMu‖ * Adele.cellSize)).and (eventually_ge_atTop (Adele.cellSize * ‖Leg.mu⁻¹.val.1‖)),
    eventually_ge_atTop a⁻¹, eventually_ge_atTop (2 * (covol Γ).toReal)]
    with m o C A cov N n Nm q Q R eR c k W w h sh
  have := NeZero.mk n
  have m1 : 1 ≤ m := by linarith
  have w1 := w.1
  have big {j} (l : j ≤ 14) : m ^ j ≤ q := (pow_le_pow_right₀ m1 (by omega)).trans Q
  have q9 : 9 ≤ q := by linarith [big (j := 1) (by simp)]
  have r : 0 < R := eR ▸ by positivity
  obtain ⟨t, T, e⟩ : ∃ t ≥ 1, m ^ 10 * t = R :=
    ⟨R / m ^ 10, (one_le_div (by positivity)).2 ((big (by simp)).trans (eR ▸ le_self_pow₀ (by linarith only [q9]) (by simp))), by field_simp⟩
  obtain ⟨B, mB, share, inner⟩ := exists_inner o C T w (e ▸ k)
  rw [e] at share inner
  have ex {g} (i : g ∈ B) := expands_perturbedMatrix (k := ⌈q ^ 20⌉₊) (g := g) q9
    ⟨Nat.le_ceil _, (Nat.ceil_le_two_mul (by grw [← q9]; norm_num)).trans (by rw [pow_succ' _ 20]; gcongr; linarith only [q9])⟩
    (by grw [(inner g i).2.1, pow_succ' q, ← eR, ← e, ← big (j := 3) (by simp), ← mul_assoc, ← pow_add])
    fun v => le_trans (le_of_mul_le_mul_right (a := q) (by grw [← pow_succ, ← eR, ← e, ← big (j := 2) (by simp)]; exact le_of_eq (by ring)) (by positivity)) ((inner g i).1 v)
  clear eR
  have d1 : (m ^ 14)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ m1)
  replace vol := vol _ ⟨by positivity, d1⟩
  have V0 := lt_of_lt_of_le (by positivity : (0 : ℝ) < a * (m ^ 14)⁻¹ ^ (3 * fldDeg)) vol
  have small : (covol (Γm N)).toReal / q ≤ volume.real {g | move g ≤ (m ^ 14)⁻¹} * m⁻¹ := by
    grw [covol_map, ENNReal.toReal_mul, ENNReal.toReal_natCast, index_gamma_le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nm, mul_right_comm, cov, ← vol, ← inv_le_of_inv_le₀ a0 A, Q,
      inv_pow, ← pow_mul, ← mul_assoc 14, show 14 * 3 = 42 from rfl, pow_add]
    field_simp; exact one_le_pow₀ m1
  have := isProbability_box (c := c) r (by positivity : 0 < W)
  have b0 : 0 < volume.real (box c R W) := by have := ballVol_pos; rw [real_box r (by positivity)]; positivity
  have fin : volume (box c R W) ≠ ⊤ := (ENNReal.toReal_pos_iff.1 b0).2.ne
  refine (Random.of_share (ε := m⁻¹) (by positivity) (by positivity) ((le_div_iff₀ b0).2 share) fun E f b => ?_).mono (by
    rw [loss]; field_simp; linarith only [abs_nonneg axesConst, (Nat.one_le_cast (α := ℝ)).2 fldDeg_pos])
  obtain ⟨F, f, b, inv, x, y⟩ := Random.exists_invariant (μ := (boxLaw c R W).map (· * h)) (fun k => by
    nth_rw 2 [← boxLaw_level k]
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]; simp only [Function.comp_def, mul_assoc]) f b
  have nu (j : _ → Fin ⌈q ^ 20⌉₊) : ‖nudge q j‖ ≤ (m ^ 14)⁻¹ := by grw [norm_nudge (by positivity), ← big le_rfl]
  have := le_setIntegral (F := fun g => F (g * h : G)) (u := fun j : _ → Fin ⌈q ^ 20⌉₊ => upper (nudge q j)) (l := fun j => lower (nudge q j))
    (t := Fintype.card (NumberField.InfinitePlace Fld → Fin ⌈q ^ 20⌉₊) * (volume.real {g | move g ≤ (m ^ 14)⁻¹} * ((∫ x, F x) - m⁻¹)))
    (by fun_prop) (fun _ => b _) (isCompact_move (m ^ 14)⁻¹) measurableSet_box mB fin
    (ne_top_of_le_ne_top fin (measure_mono fun g i => (inner g i).2.2 g (by simp [nrm]; positivity)))
    (fun g i j v l => (inner g i).2.2 _ (by
      grw [mul_assoc, nrm_sub_le d1 ((move_upper _).trans_le (nu j)) (move_mul d1 ((move_lower _).trans_le (nu j)) l), (inner g i).2.1]
      field_simp; linarith only [o])) fun g i => by
      have := neg_le_of_abs_le ((Finset.abs_sum_le_sum_abs ..).trans (sum_ball (by simp only [Fintype.card_fun, Fintype.card_fin]; positivity) (ex i).1 (ex i).2
        ((isCompact_move _).image (continuous_mul_const h))
        (injOn_ball (by have := size_pos h; grw [sh]; field_simp; grw [← o]; norm_num) d1) f b inv))
      simp only [(measurePreserving_mul_right volume h).setIntegral_image_emb (measurableEmbedding_mulRight h), perturbedMatrix, ← mul_assoc] at this
      rw [Finset.sum_sub_distrib, le_sub_iff_add_le, image_mul_right, Measure.real, measure_preimage_mul_right, ← Measure.real, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_div_left_comm] at this
      refine le_trans ?_ this
      grw [small]; exact le_of_eq (by ring)
  rw [← x, ← y, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)), boxLaw, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, ← Measure.real, smul_eq_mul, div_eq_inv_mul, mul_assoc, mul_comm (volume.real B)]
  rw [mul_assoc, mul_assoc] at this
  gcongr
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left this (by simp only [Fintype.card_fun, Fintype.card_fin]; positivity)) V0

theorem restrict_box : volume.restrict (box c R W) = ((markVol.restrict (markBall c R)).prod (volume.restrict (Adele.cell W))).map fun z => horo z.1 z.2 := by
  rw [Measure.prod_restrict, ← (preserving_mark.restrict_preimage (measurableSet_markBall.prod Adele.measurableSet_cell)).map_eq,
    Measure.map_map measurable_horo preserving_mark.1]
  simp [Function.comp_def, box]

theorem sum_box (k : ℕ) : ∑ j : _ → Fin k, (volume.restrict (box c R 1)).map (· * slide (toAdele (Adele.digit j))) = volume.restrict (box c R k) := by
  rw [restrict_box, restrict_box, Adele.restrict_cell, ← Measure.sum_fintype, ← Measure.sum_fintype, Measure.prod_sum_right, Measure.map_sum (by fun_prop)]
  congr 1 with j : 1
  conv_rhs => rw [← Measure.map_id (μ := markVol.restrict _), Measure.map_prod_map _ _ measurable_id (by fun_prop)]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, horo_add]

theorem exists_slide (e) : ∃ S > 0, size (sheetMatrix e) ≤ S ∧ ∀ θ, ∃ h γ, size h ≤ S ∧ slide θ * sheetMatrix e = h * ofInt γ := by
  obtain ⟨a, n, m⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger (I := auxPow e)
    (Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 (datum.aux _).ne_bot))
  have := Ideal.finiteQuotientOfFreeOfNeBot (.span {a}) (by simpa)
  obtain ⟨S, l⟩ := (isCompact_iUnion fun b : _ ⧸ Ideal.span {a} => (isCompact_closedBall 0 Adele.cellSize).image
    (f := fun x => size (slide (x + toAdele b.out) * sheetMatrix e)) (continuous_size.comp ((continuous_slide.comp (continuous_add_const _)).mul_const _))).bddAbove
  refine ⟨max S (size (sheetMatrix e)), lt_max_of_lt_right (size_pos _), le_sup_right, fun θ => ?_⟩
  obtain ⟨b, k⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (.span {a}) θ.floor)).symm)
  obtain ⟨γ, c⟩ := range_ofInt.ge (carries_slide (a := b * a) ((auxPow e).1.smul_mem b m))
  refine ⟨_, γ, le_max_of_le_left (l (mem_iUnion.2 ⟨Ideal.Quotient.mk _ θ.floor, _, mem_closedBall_zero_iff.2 θ.norm_sub_floor, rfl⟩)), ?_⟩
  simp only [c, k, ← mul_assoc, mul_inv_cancel_right, ← slide_add, map_sub]; congr 2; ring

theorem random_wide (u) : ∃ S > 0, ∀ᶠ m : ℝ in atTop, ∀ N ≠ (0 : Ideal FldInt), Ideal.absNorm N ≤ m → ∀ R, R = m ^ ((42 * fldDeg + 14) * 100) → ∀ c : Plane, ‖c‖ ≤ 2 * R →
    ∀ W ≥ 1, ∀ r, size (dil r) * S ≤ m → Random (Γm N) (34 * loss / m) ((boxLaw c R W).map (· * (dil r * sheetMatrix u))) := by
  refine (exists_slide u).imp fun S ⟨S0, b, red⟩ => ⟨S0, ?_⟩
  filter_upwards [random_narrow, eventually_ge_atTop 1] with m h o N n Nm R e c k W w r s
  replace h := h N n Nm _ le_rfl R (e.trans (pow_mul ..)) c k
  have R0 : 0 < R := e ▸ by positivity
  clear e
  have := NeZero.mk n; have := ballVol_pos; have := size_pos (dil r); have := isProbability_box (c := c) R0 (by positivity : 0 < W)
  obtain l | l := le_total W m
  · exact (h W ⟨w, l⟩ _ (by grw [size_mul_le, b, s])).mono (by gcongr; norm_num)
  have x (θ : Adele) : Random (Γm N) (16 * loss / m) (((boxLaw c R 1).map (· * slide θ)).map (· * (dil r * sheetMatrix u))) := by
    obtain ⟨g, γ, b, e⟩ := red (r.val * θ)
    convert (h 1 ⟨le_rfl, o⟩ (dil r * g) (by grw [size_mul_le, b, s])).mul_ofInt γ using 1
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, mul_assoc, ← e]; rw [← mul_assoc (slide θ), slide_mul_dil, mul_assoc]
  refine (Random.of_sum (δ := fldDeg / m) (t := (W ^ fldDeg)⁻¹) (by positivity) (by positivity) (by positivity) ?_
    (fun j : _ → Fin ⌊W⌋₊ => x (Adele.digit j)) ?_).mono (by rw [loss]; field_simp; linarith only [abs_nonneg axesConst])
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, inv_mul_eq_div, ← div_pow]
    grw [← one_add_mul_sub_le_pow (le_trans (b := 0) (by simp) (by positivity)), ← Nat.sub_one_lt_floor, l]
    exact le_of_eq (by field)
  · rw [← Measure.map_finset_sum (by fun_prop), ← Measure.map_smul _ (by fun_prop)]
    refine Measure.map_mono ?_ (by fun_prop)
    simp only [boxLaw, ProbabilityTheory.cond, Measure.map_smul _ (measurable_mul_const _).aemeasurable]
    rw [← Finset.smul_sum, sum_box, smul_smul, volume_box R0, volume_box R0, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), one_pow, mul_one, ← mul_inv_rev]
    gcongr
    exact fun g i => ⟨i.1, Adele.cell_mono (Nat.floor_le (by positivity)) i.2⟩

end RankTwoForms.Lattices.Spread
