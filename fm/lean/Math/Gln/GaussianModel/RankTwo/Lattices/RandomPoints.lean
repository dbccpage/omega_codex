import Gln.GaussianModel.RankTwo.Lattices.Equidistribution.Main
import Gln.GaussianModel.RankTwo.Lattices.Equidistribution.PrimitiveVectorCount

noncomputable section
namespace RankTwoForms.Lattices
open Filter MeasureTheory Set

theorem random_sheet (u) : ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ N ≠ (0 : Ideal FldInt), ∀ c, ∀ R ≥ 1, ∀ W ≥ 1, ‖c‖ ≤ 2 * R → ∀ r : Leg,
    Random (Γm N) (C * (Ideal.absNorm N * Real.exp ‖r‖) / R ^ κ) ((boxLaw c R W).map (· * (dil r * sheetMatrix u))) := by
  obtain ⟨S, c0, wide⟩ := Spread.random_wide u
  obtain ⟨D, -, d⟩ := dil_le_exp
  obtain ⟨J, j⟩ := exists_nat_ge D
  obtain ⟨X, o, h⟩ := (atTop_basis' (2 * S + 1)).eventually_iff.1 ((tendsto_pow_atTop J.succ_ne_zero).eventually wide)
  have X1 : 1 ≤ X := by linarith
  have K0 : (42 * fldDeg + 14) * 100 ≠ 0 := by positivity
  generalize (42 * fldDeg + 14) * 100 = K at h K0
  refine ⟨2 * X + 34 * Spread.loss, by positivity, (((J + 1) * K : ℕ) : ℝ)⁻¹, by positivity, fun N n c R R1 W w k r => ?_⟩
  have e := Real.rpow_inv_natCast_pow (x := R) (n := (J + 1) * K) (by positivity) (by positivity)
  have x0 : 0 < R ^ (((J + 1) * K : ℕ) : ℝ)⁻¹ := by positivity
  generalize R ^ (((J + 1) * K : ℕ) : ℝ)⁻¹ = x at e x0
  have a : (1 : ℝ) ≤ Ideal.absNorm N := by simpa [Nat.one_le_iff_ne_zero, Ideal.absNorm_eq_zero_iff]
  have r0 := norm_nonneg' r
  have b := Real.one_le_exp r0
  obtain l | l := le_total x (X * (Ideal.absNorm N * Real.exp ‖r‖))
  · have := NeZero.mk n; have := isProbability_box (c := c) (R := R) (W := W) (by positivity) (by positivity)
    exact Random.two.mono (by grw [le_div_iff₀ x0, l, ← le_add_of_nonneg_right (by positivity), mul_assoc])
  have lx : X ≤ x := by grw [← l, ← a, ← b]; simp
  have s : x ≤ x ^ (J + 1) := le_self_pow₀ (X1.trans lx) (by simp)
  refine (h lx N n (le_trans (by grw [← l, ← X1, ← b]; simp) s) R (by rw [← e, pow_mul]) c k W w r ?_).mono ?_
  · replace d := (d r).1
    generalize ‖r‖ = u at *
    grw [d, j, Real.exp_nat_mul, show Real.exp u ≤ x by grw [← l, ← X1, ← a]; simp, mul_right_comm, show 2 * S ≤ X by linarith, lx, ← pow_succ']
  · grw [← a, ← b]; gcongr ?_ / ?_; linarith

theorem random_box : ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ N ≠ (0 : Ideal FldInt), ∀ c, ∀ R ≥ 1, ∀ W ≥ 1, ‖c‖ ≤ 2 * R → ∀ r : Leg,
    Random (Γm N) (C * (Ideal.absNorm N * Real.exp ‖r‖) / R ^ κ) ((boxLaw c R W).map (· * dil r)) := by
  simpa only [sheetMatrix_zero, mul_one] using random_sheet 0

theorem random_square : ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ N ≠ (0 : Ideal FldInt), ∀ c, ∀ R ≥ 1, ∀ W ≥ 1, ‖c‖ ≤ 2 * R → Random (Γm N) (C * Ideal.absNorm N / R ^ κ) (boxLaw c R W) := by
  obtain ⟨C, p, κ, q, h⟩ := random_box
  exact ⟨C, p, κ, q, fun N n c R r W w k => by simpa using h N n c R r W w k 1⟩

theorem eventually_box {N} (n : N ≠ 0) {ε : ℝ} (e : 0 < ε) : ∀ᶠ R in atTop, ∀ c, ∀ W ≥ 1, ‖c‖ ≤ 2 * R → Random (Γm N) ε (boxLaw c R W) := by
  obtain ⟨C, -, κ, q, h⟩ := random_square
  filter_upwards [eventually_ge_atTop 1, ((tendsto_rpow_atTop q).const_div_atTop _).eventually_le_const e] with R r l c W w k using (h N n c R r W w k).mono l

theorem random_mul {N} (n : N ≠ 0) (h : G) {W ε : ℝ} (w : 1 ≤ W) (e : 0 < ε) : ∀ᶠ R in atTop, Random (Γm N) ε ((boxLaw 0 R W).map (· * h)) := by
  have K : (42 * fldDeg + 14) * 100 ≠ 0 := by positivity
  filter_upwards [eventually_ge_atTop 0, (tendsto_rpow_atTop (inv_pos.2 (Nat.cast_pos.2 K.bot_lt))).eventually (Spread.random_narrow.and <|
    (eventually_ge_atTop (Ideal.absNorm N : ℝ)).and <| (eventually_ge_atTop W).and <| (eventually_ge_atTop (size h)).and ((tendsto_id.const_div_atTop (16 * Spread.loss)).eventually_le_const e))]
    with R r ⟨k, a, b, c, d⟩
  exact (k N n a _ le_rfl R ((Real.rpow_inv_natCast_pow r K).symm.trans (pow_mul ..)) 0 (by simpa) W ⟨w, b⟩ h c).mono d
theorem random_lattice (h : G) {ε : ℝ} (e : 0 < ε) : ∀ᶠ R in atTop, Random Γ ε ((boxLaw 0 R 1).map (· * h)) :=
  (random_mul one_ne_zero h le_rfl e).mono fun _ r => r.of_le (Γm_le 1)
theorem random_marked {ε : ℝ} (e : 0 < ε) : ∀ᶠ R in atTop, Random Γ ε (boxLaw 0 R 1) := by simpa using random_lattice 1 e

theorem norm_centre {T : ℝ} (p : 0 ≤ T) : ‖(fun _ => Adele.inf (algebraMap ℝ _ (2 * T)) : Plane)‖ = 2 * T := by
  rw [pi_norm_const, Adele.norm_inf, norm_algebraMap', Real.norm_of_nonneg (by positivity)]

theorem random_standard : ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ N ≠ (0 : Ideal FldInt), ∀ T ≥ 1, Random (Γm N) (C * Ideal.absNorm N / T ^ κ) (standard T) := by
  obtain ⟨C, p, κ, q, h⟩ := random_square
  exact ⟨C, p, κ, q, fun N n T o => h N n _ T o _ (by grw [o]; norm_num) (norm_centre (by positivity)).le⟩

theorem eventually_standard (A : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ t : ℝ in atTop, ∀ N ≠ (0 : Ideal FldInt), Ideal.absNorm N ≤ Real.exp (A * t) → ∀ r : Leg, ‖r‖ ≤ A * t →
    Random (Γm N) ε ((standard (Real.exp (t ^ 2))).map (· * dil r)) := by
  obtain ⟨C, p, κ, q, h⟩ := random_box
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (C.log - ε.log), (tendsto_id.const_mul_atTop q).eventually_ge_atTop (2 * A + 1)] with t o a b N n x r y
  have T := Real.one_le_exp (sq_nonneg t)
  refine (h N n _ _ T _ (by grw [← T]; norm_num) (norm_centre (by positivity)).le r).mono ?_
  grw [x, y, ← Real.exp_log p, ← Real.exp_log e, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
  rw [id] at b; nlinarith

theorem random_short : ∃ c > (0 : ℝ), ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ N ≠ (0 : Ideal FldInt), Ideal.absNorm N ≤ R ^ c → Random (Γm N) ε (boxLaw 0 R 1) := by
  obtain ⟨C, p, κ, q, h⟩ := random_square
  refine ⟨κ / 2, half_pos q, fun ε e => ?_⟩
  filter_upwards [eventually_ge_atTop 1, ((tendsto_rpow_atTop (half_pos q)).const_div_atTop C).eventually_le_const e] with R r l N n k
  refine (h N n 0 R r 1 le_rfl (by rw [norm_zero]; positivity)).mono ?_
  grw [k, ← l, show R ^ κ = R ^ (κ / 2) * R ^ (κ / 2) by rw [← Real.rpow_add (by positivity), add_halves], mul_div_mul_right _ _ (by positivity)]

theorem card_primitive (N) [NeZero N] (s : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ R in atTop, ∀ g, size g ≤ s → ∀ u ∈ primitive,
    |(primitive ∩ (residue N u ∩ grid g 0 R)).ncard / R ^ (2 * fldDeg) - density N| ≤ ε := by
  have h ε (e : 0 < ε) : ∀ᶠ R in atTop, Random (Γm N) ε (boxLaw 0 R (Ideal.absNorm N)) := by
    filter_upwards [eventually_box (NeZero.ne N) e, eventually_ge_atTop 0] with R h r
    exact h 0 _ (by simpa [Nat.one_le_iff_ne_zero, Ideal.absNorm_eq_zero_iff] using NeZero.ne N) (by simpa)
  have c := isCompact_iUnion fun c : _ ⧸ gamma N => (isCompact_size_le s).image (f := fun g => ((g * ofInt c.out : G) : G ⧸ Γm N))
    (QuotientGroup.continuous_mk.comp (continuous_mul_const _))
  filter_upwards [Eventually.curry (c.mem_prod_nhdsSet_of_forall fun x _ => Spread.count_near h x e)] with R h g l u m
  obtain ⟨γ, x, rfl⟩ := mem_primitive.1 m
  rw [← inter_assoc, ← ncard_image_of_injective _ (vec_injective g), grid, image_inter_preimage, ← marks_class _ x]
  exact h.self_of_nhdsSet _ (mem_iUnion.2 ⟨γ, g, l, (mk_mul_eq_iff ..).2 (by simp)⟩)

end RankTwoForms.Lattices
