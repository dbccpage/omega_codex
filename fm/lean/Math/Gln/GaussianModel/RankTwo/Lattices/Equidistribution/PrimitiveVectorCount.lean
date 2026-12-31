import Gln.GaussianModel.RankTwo.Lattices.Equidistribution.SmallBalls

noncomputable section
namespace RankTwoForms.Lattices.Spread
open Matrix Filter Topology MeasureTheory Set Metric
open scoped ENNReal
variable {N : Ideal FldInt} {k : ℕ} {R δ ε : ℝ} {g : G}

def count (x : G ⧸ Γm N) (R : ℝ) : ℕ := (marks x ∩ closedBall 0 R).ncard

theorem finite_class (x : G ⧸ Γm N) (R) : (marks x ∩ closedBall 0 R).Finite := by
  induction x using QuotientGroup.induction_on with | H g
  exact (finite_marks g 0 R).subset (inter_subset_inter_left _ (marks_subset g))

theorem count_le (x : G ⧸ Γm N) (l : move g ≤ δ) : count x R ≤ count (g • x) ((1 + δ) * R) := by
  refine ncard_le_ncard_of_injOn (g.1 *ᵥ ·) ?_ (Function.LeftInverse.injective (inv_mulVec g)).injOn (finite_class ..)
  rintro _ ⟨⟨h, rfl, rfl⟩, b⟩
  rw [mem_closedBall_zero_iff] at b
  have r := (norm_nonneg _).trans b
  refine ⟨⟨g * h, rfl, rfl⟩, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonempty _).2 fun i => ?_)⟩
  have a j := (norm_le_pi_norm _ j).trans b
  grw [← add_sub_cancel 1 g.1, add_mulVec, one_mulVec, add_mul, one_mul, ← l, move, nrm,
    ← Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i), Finset.sum_mul]
  exact norm_add_le_of_le (a i) (norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le le_rfl (a j))

theorem tsum_cell (p : 0 < k) (e : ↑k ∈ N) : ∃ M : ℕ, k ^ fldDeg = N.absNorm * M ∧ ∀ θ, ∑' n : N, (Adele.cell k).indicator 1 (θ + toAdele n) = (M : ℝ≥0∞) := by
  have z : (0 : ℝ) < k := mod_cast p
  have u (x : Adele) : ∃! a, x + toAdele (k * a) ∈ Adele.cell k := by
    refine (existsUnique_congr fun a => ?_).1 (existsUnique_eq' (a' := -Adele.floor (Adele.inf ((k : ℝ)⁻¹ • x.1))))
    rw [neg_eq_iff_eq_neg, Adele.floor_eq_iff, map_neg, sub_neg_eq_add, ← nsmul_eq_mul, map_nsmul]
    refine forall_congr' fun i => ?_
    simp only [Prod.fst_add, Prod.smul_fst, Adele.inf_apply, map_add, map_smul, map_nsmul, Finsupp.add_apply, Finsupp.smul_apply, mem_Ioc]
    rw [nsmul_eq_mul, smul_eq_mul, ← mul_le_mul_iff_right₀ z, ← mul_pos_iff_of_pos_left z, mul_add, mul_inv_cancel_left₀ z.ne', mul_one]
  let K := Ideal.span {(k : FldInt)}
  refine ⟨Nat.card (Submodule.map K.mkQ N), ?_, fun θ => ?_⟩
  · rw [← intNorm_natCast, mul_comm]; exact (Submodule.card_quotient_mul_card_quotient N K ((Ideal.span_singleton_le_iff_mem _).2 e)).symm
  have b : BijOn (fun n : N => K.mkQ n) {n | θ + toAdele n ∈ Adele.cell k} (Submodule.map K.mkQ N) := by
    refine ⟨fun n _ => ⟨n, n.2, rfl⟩, fun m i n j h => ?_, ?_⟩
    · obtain ⟨a, h⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
      rw [mem_ofPred_eq, sub_eq_iff_eq_add'.1 h, map_add, ← add_assoc] at i
      simpa [(u _).unique (y₂ := 0) i (by simpa using j), sub_eq_zero] using h
    · rintro _ ⟨n, m, rfl⟩
      obtain ⟨a, h, -⟩ := u (θ + toAdele n)
      exact ⟨⟨n + k * a, N.add_mem m (N.mul_mem_right a e)⟩, by rwa [mem_ofPred_eq, map_add, ← add_assoc], Ideal.Quotient.eq.2 (by simp [K, Ideal.mem_span_singleton])⟩
  have := K.finiteQuotientOfFreeOfNeBot (by simp [K, p.ne'])
  rw [← ENat.toENNReal_coe, ← ENat.card_eq_coe_natCard]
  change _ = ENat.toENNReal (Submodule.map K.mkQ N : Set (FldInt ⧸ K)).encard
  rw [← b.image_eq, b.injOn.encard_image, ← ENNReal.tsum_set_one, tsum_subtype {n : N | _} fun _ => 1]
  rfl

variable [NeZero N]

theorem lintegral_count (r : 1 ≤ R) {A : Set (G ⧸ Γm N)} (a : MeasurableSet A) :
    ∫⁻ x in A, count x R = boxLaw 0 R N.absNorm ((↑) ⁻¹' A) * .ofReal (density N * R ^ (2 * fldDeg)) := by
  classical
  have p : 0 < N.absNorm := by simpa [pos_iff_ne_zero, Ideal.absNorm_eq_zero_iff] using NeZero.ne N
  obtain ⟨M, e, sum⟩ := tsum_cell p N.absNorm_mem
  have f x : fold (Γm N) ((box 0 R N.absNorm).indicator 1) x = (M * count x R : ℝ≥0∞) := by
    obtain ⟨g, m, s⟩ := width_Γm.fold_eq x
    trans ∑' y : marks x, (closedBall 0 R).indicator (fun _ => (M : ℝ≥0∞)) y.1
    · refine (s _).trans (tsum_congr fun y => ?_)
      rw [← sum (angle (g y)), ← (m y).2]
      by_cases i : mark (g y) ∈ closedBall 0 R <;> simp [indicator_apply, box, mem_markBall r, mark_ne_zero, i, angle_mul_slide, -mem_closedBall]
    · rw [tsum_subtype, indicator_indicator, ← tsum_subtype, ENNReal.tsum_set_const, ← (finite_class x R).cast_ncard_eq, mul_comm]; rfl
  have j := (measurableSet_box (c := 0) (R := R) (W := N.absNorm)).inter (measurable_mk a)
  have n : (N.absNorm : ℝ) ^ fldDeg = N.absNorm * M := mod_cast e
  have c := covol_pos (Γm N)
  have m : M ≠ 0 := fun h => by simp [h, p.ne'] at n
  have v : volume (box 0 R N.absNorm) = .ofReal (density N * R ^ (2 * fldDeg)) * (covol (Γm N) * M) := by
    rw [volume_box (by positivity), n, ← ENNReal.ofReal_toReal (a := covol _) IsLattice.finite, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul c.le,
      ← ENNReal.ofReal_mul' (by positivity), density]
    congr 1; field_simp
  refine (ENNReal.mul_left_inj (c := covol (Γm N) * M) (mul_ne_zero (covol_ne_zero _) (mod_cast m)) (ENNReal.mul_ne_top IsLattice.finite (by simp))).1 ?_
  rw [mul_assoc, ← v, ProbabilityTheory.cond_mul_eq_inter' measurableSet_box (by rw [volume_box (by positivity)]; simp), ← lintegral_indicator_one j,
    ← lintegral_fold (Γm N) (measurable_one.indicator j), mul_comm, mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), ← lintegral_indicator a]
  simp only [← f]
  exact congrArg _ (lintegral_congr fun x => by by_cases i : x ∈ A <;> simp [fold, indicator, i])

theorem count_near (h : ∀ ε > 0, ∀ᶠ R in atTop, Random (Γm N) ε (boxLaw 0 R N.absNorm)) (x : G ⧸ Γm N) (e : 0 < ε) :
    ∀ᶠ z : ℝ × _ in atTop ×ˢ 𝓝 x, |count z.2 z.1 / z.1 ^ (2 * fldDeg) - density N| ≤ ε := by
  induction x using QuotientGroup.induction_on with | H g
  have d := le_density N
  obtain ⟨δ, p, o, up, lo⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ density N * (1 + 3 * δ) ^ (2 * fldDeg) < density N + ε ∧ density N - ε < density N * (1 + 3 * δ)⁻¹ ^ (2 * fldDeg) :=
    ((eventually_le_nhds one_pos).and (.and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop (disch := simp)) (by simpa)))).exists_gt
  obtain ⟨A, a, i, l⟩ : ∃ A : Set (G ⧸ Γm N), IsOpen A ∧ ↑g ∈ A ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ R, count x R ≤ count y ((1 + 3 * δ) * R) := by
    refine ⟨(↑) '' {k : G | move (k * g⁻¹) < δ}, QuotientGroup.isOpenMap_coe _ (isOpen_lt (continuous_move.comp (continuous_mul_const _)) continuous_const), ⟨g, by simpa, rfl⟩, ?_⟩
    rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩ R
    simpa [mul_assoc] using count_le (R := R) (u : G ⧸ Γm N) (move_mul o (le_of_lt b) ((move_inv _).trans_le (le_of_lt a)))
  have v : 0 < volume.real A := ENNReal.toReal_pos (a.measure_ne_zero _ ⟨_, i⟩) (by simp)
  have t : Tendsto (fun R => (boxLaw 0 R N.absNorm).real ((↑) ⁻¹' A)) atTop (𝓝 (volume.real A)) :=
    nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (h ε e).mono fun _ r => r.set a.measurableSet
  have m {ρ : ℝ} (z : 0 < ρ) : Tendsto (fun R => (∫⁻ x in A, count x (ρ * R)).toReal / volume.real A / R ^ (2 * fldDeg)) atTop (𝓝 (density N * ρ ^ (2 * fldDeg))) := by
    have s := tendsto_id.const_mul_atTop z
    rw [← one_mul (density N * _), ← div_self v.ne']
    refine (((t.comp s).div_const _).mul_const _).congr' ?_
    filter_upwards [s.eventually_ge_atTop 1, eventually_gt_atTop 0] with R (r : 1 ≤ ρ * R) _
    rw [lintegral_count r a.measurableSet, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real, mul_pow]
    dsimp; field_simp
  filter_upwards [prod_mem_prod ((eventually_gt_atTop 0).and (((m (by positivity)).eventually_le_const up).and
    ((m (by positivity)).eventually_const_le lo))) (a.mem_nhds i)] with ⟨R, x⟩ ⟨⟨r, up, lo⟩, j⟩
  dsimp only at r up lo j ⊢
  have b {R'} {c : ℕ} (u : ∀ y ∈ A, count y R' ≤ c) : ∫⁻ y in A, count y R' ≤ c * volume A :=
    (setLIntegral_mono' a.measurableSet fun y k => Nat.cast_le.2 (u y k)).trans (setLIntegral_const ..).le
  have c : (count x R * volume A).toReal = count x R * volume.real A := by simp [Measure.real]
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (le_trans ?_ up), sub_le_comm.1 (lo.trans ?_)⟩ <;> gcongr
  · rw [le_div_iff₀ v, ← c, ← setLIntegral_const]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by finiteness) (b fun y k => l y k x j _))
      (setLIntegral_mono' a.measurableSet fun y k => Nat.cast_le.2 (l x j y k R))
  · rw [div_le_iff₀ v, ← c]
    exact ENNReal.toReal_mono (by finiteness) (b fun y k => (l y k x j _).trans (by rw [mul_inv_cancel_left₀ (by positivity)]))

end RankTwoForms.Lattices.Spread
