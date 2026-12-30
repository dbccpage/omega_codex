import Gln.GaussianModel.RankTwo.Lattices.Equidistribution.SmallBalls

noncomputable section
namespace RankTwoForms.Lattices.Spread
open Filter MeasureTheory ProbabilityTheory Set
variable {m t R W δ : ℝ} {g h : G} {c : Plane}

theorem angle_near {θ : ℂ} {E ρ : ℝ} {v} (p : 0 < ρ) (l : ρ ≤ markAt (mark g) v) (e : ∀ i, ‖(g i 0).1 v - (g i 1).1 v * θ‖ ≤ E) :
    ‖(auxMu * angle g).1 v - θ‖ ≤ 2 * E / ρ := by
  have a i : ‖(coMark (mark g) i).1 v‖ ≤ ρ⁻¹ := by grw [le_markAt, markAt_coMark, ← l]
  have d : (coMark (mark g) 0).1 v * (g 1 1).1 v - (g 0 1).1 v * (coMark (mark g) 1).1 v = 1 := congrArg (·.1 v) (det_coMark (mark_ne_zero g))
  have b : (auxMu * angle g).1 v = (coMark (mark g) 0).1 v * (g 1 0).1 v - (coMark (mark g) 1).1 v * (g 0 0).1 v := congrArg (·.1 v) (mu_mul_angle g)
  exact (congrArg norm (by linear_combination b + θ * d)).trans_le
    ((norm_sub_le_of_le (norm_mul_le_of_le (a 0) (e 1)) (norm_mul_le_of_le (a 1) (e 0))).trans_eq (by ring))

theorem nrm_sub_le {u w : G} (o : δ ≤ 1) (a : move u ≤ δ) (b : move w ≤ 3 * δ) : nrm ((u * g * w).1 - g.1) ≤ 8 * δ * size g := by
  have d := (move_nonneg u).trans a
  have s := size_pos g
  have := size_pos w
  have : size w ≤ 5 := by linarith [size_le_move w]
  rw [show (u * g * w).1 - g.1 = (u.1 - 1) * (g * w).1 + g.1 * (w.1 - 1) by change u.1 * g.1 * w.1 - _ = _ * (g.1 * w.1) + _; noncomm_ring]
  grw [nrm_add_le, nrm_mul_le, nrm_mul_le g.1]
  change move u * size (g * w) + size g * move w ≤ _
  grw [a, size_mul_le, this, b]
  exacts [by linarith, (size_pos _).le]

theorem box_level (k) : (ofParts 1 k * ·) ⁻¹' box c R W = box c R W := by
  ext g
  have e i j v : ((ofParts 1 k * g) i j).1 v = (g i j).1 v := by rw [← atArch_apply, map_mul, atArch_ofParts, one_mul]; rfl
  have a : (angle (ofParts 1 k * g)).1 = (angle g).1 := (Leg.val_mu ▸ Leg.mu.isUnit_val.map (MonoidHom.fst ..)).mul_left_cancel <|
    show (auxMu * angle _).1 = (auxMu * angle _).1 from ArchOf.ext fun v => by simp only [angle_apply, e]
  refine and_congr (and_congr (iff_of_true (mark_ne_zero _) (mark_ne_zero _)) (forall_congr' fun v => ?_)) (forall_congr' fun i => ?_)
  · simp only [markAt, mark, Pi.sub_apply, Prod.fst_sub, ArchOf.sub_apply, e]
  · simp only [a]

theorem real_box (r : 0 < R) (w : 0 ≤ W) : volume.real (box c R W) = ballVol * R ^ (2 * fldDeg) * W ^ fldDeg := by
  have := ballVol_pos
  rw [Measure.real, volume_box r, ENNReal.toReal_ofReal (by positivity)]

theorem mem_box (o : 9 ≤ m) (C : ‖toAdele auxMu‖ * Adele.cellSize ≤ m ∧ Adele.cellSize * ‖Leg.mu⁻¹.val.1‖ ≤ m) (T : 1 ≤ t) (w : W ∈ Icc 1 m) (k : ‖c‖ ≤ 2 * (m ^ 10 * t))
    (x : ∀ v, markAt (mark g - c) v ≤ m ^ 10 * t - t) (y : ∀ i, archBasis.repr (angle g).1 i ∈ Ioc m⁻¹ (W - m⁻¹)) (z : ∀ v, m ^ 8 * t ≤ ‖(g 1 1).1 v‖) :
    size g ≤ m ^ 13 * t ∧ ∀ h : G, nrm (h.1 - g.1) ≤ t → h ∈ box c (m ^ 10 * t) W := by
  have m1 : 1 ≤ m := by linarith
  have m0 : 0 < m⁻¹ := by positivity
  have step (n j : ℕ) (e : j = n + 1) : 9 * (m ^ n * t) ≤ m ^ j * t ∧ t ≤ m ^ n * t :=
    ⟨by grw [e, o, ← mul_assoc, ← pow_succ'], le_mul_of_one_le_left (by positivity) (one_le_pow₀ m1)⟩
  have a : ‖auxMu * angle g‖ ≤ m ^ 2 := by
    grw [norm_mul_le, Adele.norm_le_of_mem_cell (x := angle g) w.1 fun i => ⟨m0.trans (y i).1, by linarith [(y i).2]⟩, ← mul_assoc, sq]
    exact mul_le_mul C.1 w.2 (by linarith [w.1]) (by positivity)
  have b : ‖coMark (mark g)‖ ≤ 1 := (norm_coMark_le one_pos fun v => (T.trans (step 8 9 rfl).2).trans ((z v).trans (le_markAt (mark g) 1 v))).trans (by simp)
  refine ⟨?_, fun h n => ?_⟩
  · have := norm_le_of_mem_closedBall ((mem_markBall (T.trans (step 10 11 rfl).2)).1 ⟨mark_ne_zero g, fun v => (x v).trans (by linarith)⟩).2
    grw [size_le_mark, a, b, this, k]
    linarith only [T, (step 10 11 rfl).1, (step 10 11 rfl).2, (step 11 12 rfl).1, (step 12 13 rfl).1]
  have e i j v : ‖(h i j).1 v - (g i j).1 v‖ ≤ t := (Adele.norm_apply_le _ v).trans ((abs_le_nrm _ i j).trans n)
  refine ⟨⟨mark_ne_zero h, fun v => ?_⟩, fun i => ?_⟩
  · have f i := (norm_sub_le_norm_sub_add_norm_sub _ _ ((c i).1 v)).trans ((add_le_add (e i 1 v) ((le_markAt _ i v).trans (x v))).trans_eq (add_sub_cancel ..))
    exact max_le (f 0) (f 1)
  have d : ‖(auxMu * angle h).1 - (auxMu * angle g).1‖ ≤ 2 * (m ^ 3 * t) / (m ^ 7 * t) := ArchOf.norm_le_iff.2 fun v => by
    refine angle_near (by positivity) (le_trans ?_ (le_markAt _ 1 v)) fun i => ?_
    · rw [mark]; linarith only [T, abs_le.1 ((abs_norm_sub_norm_le ..).trans (e 1 1 v)), z v, (step 7 8 rfl).1, (step 7 8 rfl).2]
    have : g i 0 = coMark (mark g) i + g i 1 * (auxMu * angle g) := by
      conv_lhs => rw [← horo_mark g, coe_horo (mark_ne_zero g)]
      fin_cases i <;> rfl
    have : (g i 0).1 v = (coMark (mark g) i).1 v + (g i 1).1 v * (auxMu * angle g).1 v := congrArg (·.1 v) this
    exact (congrArg norm (by linear_combination this)).trans_le ((norm_sub_le_of_le (norm_add_le_of_le (e i 0 v) ((le_markAt _ i v).trans ((markAt_le ..).trans b)))
      (norm_mul_le_of_le (e i 1 v) ((Adele.norm_apply_le _ v).trans a))).trans (by linarith only [T, (step 2 3 rfl).1, (step 2 3 rfl).2]))
  have : |archBasis.repr (angle h).1 i - archBasis.repr (angle g).1 i| ≤ m⁻¹ := by
    have u (x : Adele) : Leg.mu⁻¹.val.1 * (auxMu * x).1 = x.1 := by rw [← Prod.fst_mul, ← Leg.val_mu, ← mul_assoc, Leg.val_inv_mul, one_mul]
    replace d := norm_mul_le_of_le (le_refl ‖Leg.mu⁻¹.val.1‖) d
    rw [mul_sub, u, u] at d
    have := Adele.cellSize_pos
    refine (le_of_eq (by simp)).trans ((Adele.abs_repr_le (Adele.inf ((angle h).1 - (angle g).1)) i).trans ?_)
    grw [Adele.norm_inf, d, ← mul_assoc, C.2]; field_simp; nlinarith only [o]
  constructor <;> dsimp only <;> linarith [abs_le.1 this, (y i).1, (y i).2]

abbrev loss : ℝ := fldDeg + |axesConst|

theorem exists_inner (o : 9 ≤ m) (C : ‖toAdele auxMu‖ * Adele.cellSize ≤ m ∧ Adele.cellSize * ‖Leg.mu⁻¹.val.1‖ ≤ m) (T : 1 ≤ t) (w : W ∈ Icc 1 m) (k : ‖c‖ ≤ 2 * (m ^ 10 * t)) : ∃ B : Set G, MeasurableSet B ∧
    (1 - 7 * loss / m) * volume.real (box c (m ^ 10 * t) W) ≤ volume.real B ∧
    ∀ g ∈ B, (∀ v, m ^ 8 * t ≤ ‖(g 1 1).1 v‖) ∧ size g ≤ m ^ 13 * t ∧ ∀ h : G, nrm (h.1 - g.1) ≤ t → h ∈ box c (m ^ 10 * t) W := by
  have w1 := w.1
  have := ballVol_pos
  have m0 : 0 < m⁻¹ := by positivity
  have m9 : m⁻¹ ≤ 9⁻¹ := by grw [← o]
  obtain ⟨s, S⟩ : ∃ s, s = 1 - 2 * m⁻¹ := ⟨_, rfl⟩
  have s0 : 0 < s := by linarith
  let A : Set G := {g | ∃ i v, ‖(g i 1).1 v‖ ≤ m⁻¹ * (s * (m ^ 10 * t))}
  have a : MeasurableSet A := measurableSet_setOfPred.2 (.exists fun _ => .exists fun _ => .le' (by fun_prop) measurable_const)
  refine ⟨(· * slide (-Adele.inf (archBasis.equivFun.symm fun _ => m⁻¹))) ⁻¹' (box c (s * (m ^ 10 * t)) (s * W) \ A),
    measurable_mul_const _ (measurableSet_box.diff a), ?_, fun g ⟨⟨x, y⟩, z⟩ => ?_⟩
  · have r : 0 < s * (m ^ 10 * t) := by positivity
    have x := boxLaw_axes (c := c) (W := s * W) (ε := m⁻¹) r
    have y := measureReal_inter_add_sdiff (μ := volume) (s := box c (s * (m ^ 10 * t)) (s * W)) a (by rw [volume_box r]; simp)
    have z : volume.real (box c (s * (m ^ 10 * t)) (s * W)) = s ^ (3 * fldDeg) * volume.real (box c (m ^ 10 * t) W) := by
      rw [real_box r (by positivity), real_box (by positivity) (by positivity)]; ring
    have p : 0 < volume.real (box c (m ^ 10 * t) W) := by rw [real_box (by positivity) (by positivity)]; positivity
    rw [Measure.real, cond_apply measurableSet_box, ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real, z, inv_mul_le_iff₀ (by positivity)] at x
    grw [show axesConst ≤ fldDeg + 7 * |axesConst| by linarith [le_abs_self axesConst, abs_nonneg axesConst, fldDeg.cast_nonneg (α := ℝ)],
      pow_le_one₀ s0.le (by linarith)] at x
    have b := mul_le_mul_of_nonneg_right (one_add_mul_sub_le_pow (a := s) (by linarith) (3 * fldDeg)) p.le
    rw [show s - 1 = -2 * m⁻¹ by linarith] at b
    rw [measureReal_def _ (_ ⁻¹' _), measure_preimage_mul_right, ← Measure.real, div_eq_mul_inv]
    push_cast [loss] at b ⊢; linarith
  have d v : m ^ 8 * t ≤ ‖(g 1 1).1 v‖ := by
    refine le_trans ?_ (not_le.1 fun l => z ⟨1, v, by rwa [← mark, mark_mul_slide]⟩ : m⁻¹ * (s * (m ^ 10 * t)) < _).le
    grw [← show m⁻¹ ≤ s by linarith]; exact le_of_eq (by field)
  refine ⟨d, mem_box o C T w k (fun v => ?_) (fun i => ?_) d⟩
  · have : t ≤ m⁻¹ * (m ^ 10 * t) := by field_simp; grw [← o]; norm_num
    have := x.2 v
    simp only [mark_mul_slide, S] at this; linarith
  · have := y i
    rw [← Module.Basis.equivFun_apply] at this ⊢
    simp only [angle_mul_slide, Prod.fst_add, Prod.fst_neg, map_add, map_neg, Adele.inf_apply, LinearEquiv.apply_symm_apply,
      Pi.add_apply, Pi.neg_apply, S] at this
    constructor <;> nlinarith only [this.1, this.2, w1, m0]

end RankTwoForms.Lattices.Spread
