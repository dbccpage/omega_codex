import Gln.GaussianModel.TensorProducts.Cycles.Tube.AdelicLattice

noncomputable section
open GaussianTensorProducts.Cycle.Tube
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit
open FormsAsCovers.Graph.GraphBandOrders (densityTime_ne_zero)

variable {n q M d : ℕ} {c : Chain n} {σ σ' α B B' : ℝ} {g h : GL (Fin n) 𝔸} {F : GL (Fin n) 𝔸 → ℂ}

theorem away_mul (pos : 0 < c.zp q) (a : M ∈ away c) (b : d ∈ away c) : M * d ∈ away c := mul_away pos a b

@[simp] theorem away_smul : away (g • c) = away c := smul_away

theorem eq_of_dwell (a : densityTime c σ ≠ 0) (b : densityTime c σ' ≠ 0) (l : |σ - σ'| ≤ 2 / 3) : σ = σ' := by
  wlog le : σ ≤ σ'
  · exact (this b a (abs_sub_comm σ σ' ▸ l) (le_of_not_ge le)).symm
  obtain ⟨t, m⟩ := densityTime_ne_zero.1 a
  obtain ⟨t', m'⟩ := densityTime_ne_zero.1 b
  have ⟨_, _, g, d, e⟩ := m
  have := (basis_of_det m' (e ▸ SetLike.coe_mono (FormsAsCovers.Graph.GraphBandOrders.points_le m m' le)) (abs_pos.1 (d ▸ Real.exp_pos _))
    (by rw [d, Real.log_exp]; linarith [abs_le.1 l])).2
  rw [this, d, Real.log_exp, neg_neg]

theorem timesAt_eq (c : Chain n) (σ) : timesAt c σ = .Ico (finish c σ - densityTime c σ) (finish c σ) := by
  obtain ⟨a, b, e⟩ := FormsAsCovers.Graph.GraphBandOrders.exists_Ico c σ
  rw [finish, FormsAsCovers.Graph.GraphBandOrders.densityTime, e]
  obtain l | l := lt_or_ge a b
  exacts [by simp [l, l.le], by simp [l]]

theorem Reaches.mono (r : Reaches B c σ) (l : B ≤ B') : Reaches B' c σ := r.imp fun _ => .imp_left fun s i j => (s i j).imp (·.trans l) (·.trans l)

theorem Reaches.exists_span : Reaches B c σ → 0 < densityTime c σ ∧ ∃ g : GL (Fin n) ℝ, IsSmall B g ∧ -Real.log |g.1.det| = σ ∧
    ∀ t ∈ timesAt c σ, (points c t : Set (Euc (Fin n))) = FormsAsCovers.Graph.spanOf g.1
  | ⟨g, b, s, e⟩ => by
    rw [position_join] at e
    have m := sub_add_cancel (FormsAsCovers.Tube.start _) (((Chain.join g 1)⁻¹ • c).G ((Chain.join g 1)⁻¹ • Chain.origin n)) ▸ s.start_mem
    have x := FormsAsCovers.Graph.GraphBandOrders.mem_join g 1 ((timesAt_stay s).ge m)
    have y := FormsAsCovers.Graph.GraphBandOrders.points_join g 1 ((congrArg SetLike.coe m.2).trans FormsAsCovers.Graph.GraphBandOrders.spanOf_one.symm)
    simp only [smul_inv_smul, zero_sub, e, mul_one] at x y
    exact ⟨(FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..).lt_of_ne' (densityTime_ne_zero.2 ⟨_, x⟩), g, b, e, fun t m => FormsAsCovers.Graph.GraphBandOrders.points_eq x m ▸ y⟩

theorem Reaches.dwell_pos (r : Reaches B c σ) : 0 < densityTime c σ := r.exists_span.1

theorem exists_at (pos : 0 < c.zp q) {a : GL (Fin n) ℝ} (s : Stays ((Chain.join a 1)⁻¹ • c)) : ∃ k, At c (Chain.join a k) :=
  (exists_holds_one (q := q) (by simpa) s.start_mem).imp fun k H => by simpa [join_mul] using (H.of_smul pos den_join (one_away pos)).isAt pos

theorem HasDen.timesAt (k : HasDen d g) (pos : 0 < c.zp q) (a : d ∈ away c) :
    timesAt (g⁻¹ • c) σ = (· + c.G (g • Chain.origin n)) ⁻¹' timesAt c (σ + position g) := by
  have pos' : 0 < (g⁻¹ • c).zp q := by simpa
  refine Set.ext fun t => ⟨fun m => ?_, fun m => ?_⟩
  · obtain ⟨h, H, e⟩ := exists_holds pos' m
    simpa [position_add, e, add_comm σ] using (H.of_smul pos k a).mem pos
  obtain ⟨h, H, e⟩ := exists_holds pos m
  simpa [position_add, position_neg, e] using (H.smul pos k a).mem pos'

theorem HasDen.dwell_inv_smul (k : HasDen d g) (pos : 0 < c.zp q) (a : d ∈ away c) : densityTime (g⁻¹ • c) σ = densityTime c (σ + position g) := by
  simp only [FormsAsCovers.Graph.GraphBandOrders.densityTime, k.timesAt pos a, MeasureTheory.Measure.real, MeasureTheory.measure_preimage_add_right]

theorem HasDen.finish (k : HasDen d g) (pos : 0 < c.zp q) (a : d ∈ away c) (z : GaussianTensorProducts.densityTime (g⁻¹ • c) σ ≠ 0) :
    finish (g⁻¹ • c) σ = finish c (σ + position g) - c.G (g • Chain.origin n) := by
  rw [GaussianTensorProducts.finish, k.timesAt pos a, timesAt_eq, Set.preimage_add_const_Ico, csSup_Ico]
  simpa [k.dwell_inv_smul pos a] using (FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..).lt_of_ne' z

theorem HasDen.at_iff (k : HasDen d g) (pos : 0 < c.zp q) (a : d ∈ away c) : At (g⁻¹ • c) h ↔ At c (g * h) := by
  have e : (g * h)⁻¹ • c = h⁻¹ • g⁻¹ • c := by rw [mul_inv_rev, mul_smul]
  refine ⟨fun ⟨⟨_, b, l⟩, s, r⟩ => ⟨⟨_, mul_away pos a (away_smul ▸ b), den_mul k l⟩, e ▸ s, fun m => e ▸ r (by simpa)⟩, fun ⟨⟨_, b, l⟩, s, r⟩ => ?_⟩
  exact ⟨⟨_, by simpa using mul_away pos a b, inv_mul_cancel_left g h ▸ den_mul (den_inv k) l⟩, e ▸ s, fun m => e ▸ r (away_smul ▸ m)⟩

theorem At.dwell_eq (k : At c h) (pos : 0 < c.zp q) : densityTime c (position h) = duration (h⁻¹ • c) := let ⟨_, a, l⟩ := k.den; by
  rw [← FormsAsCovers.Graph.GraphBandOrders.densityTime_zero k.stays, l.dwell_inv_smul pos a, zero_add]

theorem At.dwell_pos (k : At c h) (pos : 0 < c.zp q) : 0 < densityTime c (position h) := k.dwell_eq pos ▸ k.stays.duration_pos

theorem At.valueAt_eq (k : At c h) (pos : 0 < c.zp q) (right : ∀ h γ, F (h * ratGL γ) = F h) (level : HasLevel M F) (a : M ∈ away c) :
    valueAt F c (position h) = F h := by
  have ex : ∃ g, At c g ∧ position g = position h := ⟨h, k, rfl⟩
  obtain ⟨t, m⟩ := densityTime_ne_zero.1 (k.dwell_pos pos).ne'
  obtain ⟨b, -, e⟩ := FormsAsCovers.Graph.GraphBandOrders.exists_stays m
  obtain ⟨l, γ, o, H⟩ := (holds_of_at k pos m).rebase pos e
  obtain ⟨l', γ', o', H'⟩ := (holds_of_at ex.choose_spec.1 pos (ex.choose_spec.2.symm ▸ m)).rebase pos e
  rw [valueAt, dite_eq_left ex, o', o, right, right]
  refine level_eq (b := b) level fun j => ?_
  obtain ⟨x, g, r, i⟩ := e.ge ⟨Pi.single j 1, rfl⟩
  exact ((H'.address pos g i r M a).symm.trans (H.address pos g i r M a)).2

theorem At.hasSum_mass (k : At c h) (pos : 0 < c.zp q) {t : ℝ} (m : t ∈ timesAt c (position h)) {φ : Test (Fin n) ℝ} (l : φ.level ∣ M) (a : M ∈ away c) :
    HasSum (fun v : Fin n → ℚ => φ (h.1.mulVec (rat v))) (c.mass 1 t φ) := by
  classical
  have H := holds_of_at k pos m
  have o := (Ages.off pos a).of_dvd l
  have z : (φ.level : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne_zero
  let f (v : Fin n → ℚ) := h.1.mulVec (rat ((φ.level : ℚ) • v))
  have inj : Function.Injective fun v => real (f v) := fun v w e => smul_right_injective _ z <| funext fun i =>
    Rat.cast_injective (α := ℝ) (by simpa only [real_rat] using congrArg (· i) (FormsAsCovers.Tube.real_inj.1 e))
  have val (v) : φ (h.1.mulVec (rat v)) = Ages.cleared φ (f v) := by simp only [f, Ages.cleared, map_smul, Matrix.mulVec_smul, inv_smul_smul₀ z]
  have key {u} (r : t + 1 - t ≤ ageOf c (t + 1) u) : ∃ v, Agree c (located c u) (f v) := by
    have ne := ne_zero_of_ageOf (r.trans_lt' (by simp))
    have ⟨i, g⟩ := located_mem ne ((le_ageOf_iff ne (lt_add_one t)).1 r)
    obtain ⟨v, e⟩ := H.only _ g i
    exact ⟨(φ.level : ℚ)⁻¹ • v, by simpa only [f, smul_inv_smul₀ z]⟩
  have zero : real (f 0) = 0 := by simp [f]
  refine ((inj.hasSum_iff fun u no => ?_).2 (sub_add_cancel (c.mass 1 t φ) _ ▸ (o.hasSum H.time (lt_add_one t)).add (hasSum_ite_eq 0 (φ 0)))).congr_fun fun v => ?_
  · rw [ite_eq_right fun r => no ((key r).imp fun _ e => by simpa using (e.real pos).symm), ite_eq_right fun r => no ⟨0, zero.trans r.symm⟩, add_zero]
  obtain rfl | ne := eq_or_ne v 0
  · simp [zero, zero_lt_one.not_ge]
  have ne : real (f v) ≠ 0 := zero ▸ inj.ne ne
  rw [Function.comp, ite_eq_right ne, add_zero, val]
  split_ifs with r
  · obtain ⟨w, e⟩ := key r
    obtain rfl : v = w := inj (by simpa using e.real pos)
    exact ((Ages.fits_cleared φ).periodic (e.real pos) (e _ (o.mul o).away).2).symm
  by_contra no
  have i : finite (f v) ∈ lattice (Fin n) 1 := by simpa using (Ages.fits_cleared φ).support no
  obtain ⟨x, g, e⟩ := H.ex _ i
  exact r (le_ageOf ne ⟨x, g, e.real pos, (e.int pos).2 i⟩)

open Classical in
theorem exists_of_valueAt_ne_zero (z : valueAt F c σ ≠ 0) : ∃ h, At c h ∧ position h = σ ∧ F h ≠ 0 :=
  let ⟨e, z⟩ := dite_ne_right_iff.1 z; ⟨_, e.choose_spec.1, e.choose_spec.2, z⟩

theorem weight_eq_valueAt (pos : 0 < c.zp q) (short : ∀ {h}, F h ≠ 0 → |position h - σ| ≤ 2 / 3) (z : densityTime c σ ≠ 0) : weight F c = valueAt F c σ :=
  finsum_eq_single _ _ fun _ => not_imp_comm.1 fun o => let ⟨_, a, e, f⟩ := exists_of_valueAt_ne_zero o; e ▸ eq_of_dwell (a.dwell_pos pos).ne' z (short f)

theorem weight_eq (pos : 0 < c.zp q) (short : ∀ {h}, F h ≠ 0 → |position h - α| ≤ 1 / 3) (z : densityTime c σ ≠ 0) (l : |σ - α| ≤ 1 / 3) :
    weight F c = valueAt F c σ := weight_eq_valueAt pos (fun f => (abs_sub_le _ α _).trans (by linarith [short f, abs_sub_comm α σ])) z

theorem exists_of_weight_ne_zero (z : weight F c ≠ 0) : ∃ h, At c h ∧ F h ≠ 0 :=
  let ⟨_, o⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero z); (exists_of_valueAt_ne_zero o).imp fun _ => .imp_right (·.2)

theorem HeightLE.reaches (l : HeightLE B F) (pos : 0 < c.zp q) (k : At c h) (z : F h ≠ 0) : Reaches B c (position h) := by
  obtain ⟨g, u, γ, s, e⟩ := l z
  refine ⟨g, s, (FormsAsCovers.Tube.unit_data u⁻¹).1.1 ?_, by rw [e, position_rat, position_join, position_join]⟩
  simpa [smul_smul, FormsAsCovers.Tube.join_inv, join_mul] using (((holds_of_stay k pos k.stays.start_mem).change e ⟨1, one_away pos, den_join⟩).isAt pos).stays

end GaussianTensorProducts
