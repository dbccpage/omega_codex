import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.HeckeOperators

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane Filter Topology MeasureTheory Set
open scoped MatrixGroups RealInnerProductSpace
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} (n : ¬ℓ ∣ M) {k : ℝ → ℝ} {v : H ℓ} {f : ℍ → ℝ}

theorem apart_act (g : G ℓ) (z w : ℍ) : apart ↑(g • z) ↑(g • w) = apart z w := by
  obtain ⟨g, rfl⟩ := cls_surjective g
  exact apart_smul _ z w

theorem exists_conj_fin (h) (u : SL(2, Af ℓ)) : ∃ u' : SL(2, Af ℓ), u'.toGL = h * u.toGL * h⁻¹ ∧ conj (finiteAdelicGL h) (fin u) = fin u' := by
  have e (u : SL(2, Af ℓ)) : (slToAdelicGL (pairSL (1, u))).1 = finiteAdelicGL u.toGL := Units.ext rfl
  let s : SL(2, Af ℓ) := ⟨(h * u.toGL * h⁻¹).1, (Matrix.det_units_conj h u.1).trans u.2⟩
  refine ⟨s, Units.ext rfl, congrArg cls (Subtype.ext ?_)⟩
  change finiteAdelicGL h * (slToAdelicGL (pairSL (1, u))).1 * (finiteAdelicGL h)⁻¹ = (slToAdelicGL (pairSL (1, s))).1
  rw [e, e, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg _ (Units.ext rfl)

theorem conj_level {h u} (a : h ∈ (order ℓ 1 M).units) (m : u ∈ level ℓ 1 M) : conj (finiteAdelicGL h) u ∈ level ℓ 1 M := by
  obtain ⟨u, m, rfl⟩ := m
  obtain ⟨s, e, q⟩ := exists_conj_fin h u
  exact ⟨s, Subgroup.mem_comap.2 (e ▸ mul_mem (mul_mem a m) (inv_mem a)), q.symm⟩

omit [Fact ℓ.Prime] in
theorem diagonalModLevelUnits_le : DiagonalModLevelUnits ℓ M ≤ (order ℓ 1 M).units := Submonoid.units_mono fun _ ⟨a, b, c⟩ => ⟨a, box_anti (one_dvd M) b, c⟩

def kern (k : ℝ → ℝ) : G ℓ → ℝ := (part ℓ M : Set (G ℓ)).indicator fun g => k (apart I ↑(g • I)) / (exists_density n).choose

def selberg (k : ℝ → ℝ) : H ℓ →L[ℝ] H ℓ := op (kern n k)

theorem kern_congr {g h : G ℓ} (m : g ∈ part ℓ M ↔ h ∈ part ℓ M) (e : apart I ↑(g • I) = apart I ↑(h • I)) : kern n k g = kern n k h := by
  simp only [kern, indicator, e]; congr 1; exact propext m

theorem kern_inv (k g) : kern n k g⁻¹ = kern n k g := kern_congr n inv_mem_iff (by rw [← apart_act g, smul_inv_smul, apart_comm])

theorem kern_mul (k) {u} (m : u ∈ part ℓ M) (e : u • I = I) (g) : kern n k (g * u) = kern n k g := kern_congr n (mul_mem_cancel_right m) (by rw [mul_smul, e])

theorem mul_kern (k) {u} (m : u ∈ part ℓ M) (e : u • I = I) (g) : kern n k (u * g) = kern n k g :=
  kern_congr n (mul_mem_cancel_left m) (by rw [← apart_act u I (g • I), e, mul_smul])

theorem ofLevel_kern (k) : OfLevel M (kern n k) := by
  refine ⟨fun u m => kern_mul n k (level_le (U_le m)) (level_smul m _), fun h m g => kern_congr n ?_ (by rw [conj_smul])⟩
  have l {h g} (m : h ∈ DiagonalModLevelUnits ℓ M) : g ∈ part ℓ M → conj (finiteAdelicGL h) g ∈ part ℓ M := by
    rintro ⟨r, u, a, rfl⟩
    exact ⟨r, _, conj_level (diagonalModLevelUnits_le m) a, by rw [map_mul, conj_finiteAdelicGL_real]⟩
  exact ⟨fun a => by simpa using l (inv_mem m) a, l m⟩

theorem smooth_kern (t : Test k) : Smooth (kern n k) where
  continuous := (isClopen_part n).continuous_indicator (((t.smooth₂.continuous I).comp (by fun_prop)).div_const _)
  compact := .intro (isCompact_part n (t.support I)) fun g m => indicator_apply_eq_zero.2 fun a =>
    div_eq_zero_iff.2 (.inl (image_eq_zero_of_notMem_tsupport (f := fun w : ℍ => k (apart I w)) fun b => m ⟨b, a⟩))
  invariant := mem_of_superset (hasBasis_principal.mem_of_mem n) fun u m => kern_mul n k (level_le (U_le (V_le_U ⟨u, m, rfl⟩))) (fin_smul _ _)
  smooth g := by
    by_cases m : g ∈ part ℓ M
    · let z := g⁻¹ • I
      refine ⟨fun r => k (((r 0 0 - z.re * r 1 0) ^ 2 + (r 0 1 - z.re * r 1 1) ^ 2) / z.im + z.im * (r 1 0 ^ 2 + r 1 1 ^ 2) - 2) / (exists_density n).choose,
        by have := t.1; fun_prop, fun r => ?_⟩
      rw [kern, indicator_of_mem (mul_mem m (real_mem r)), ← apart_act g⁻¹, mul_smul, inv_smul_smul, real_smul]
      congr 2
      change apart z _ = _
      have d := r.2
      rw [Matrix.det_fin_two] at d
      have p : r 1 1 ^ 2 + r 1 0 ^ 2 ≠ 0 := fun e => by simp_all [add_eq_zero_iff_of_nonneg, sq_nonneg]
      have y : ((r • I : ℍ) : ℂ).im = 1 / (r 1 1 ^ 2 + r 1 0 ^ 2) := by 
        rw [coe_specialLinearGroup_apply]; simp [Complex.div_im, Complex.normSq_apply]; linear_combination d / (r 1 1 ^ 2 + r 1 0 ^ 2)
      have x : ((r • I : ℍ) : ℂ).re = (r 0 1 * r 1 1 + r 0 0 * r 1 0) / (r 1 1 ^ 2 + r 1 0 ^ 2) := by
        rw [coe_specialLinearGroup_apply]; simp [Complex.div_re, Complex.normSq_apply]; ring
      rw [apart, x, y, coe_re, coe_im]
      field_simp
      linear_combination -(r 0 0 * r 1 1 - r 0 1 * r 1 0 + 1) * d
    · exact ⟨0, contDiff_const, fun r => indicator_of_notMem (mt (mul_mem_cancel_right (real_mem r)).1 m) _⟩

theorem selberg_symm (t : Test k) (v w) : ⟪selberg n k v, w⟫ = ⟪v, selberg n k w⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, selberg, ← op_inv (smooth_kern n t).integrable]
  simp only [kern_inv]

theorem value_kern (k) {u} (m : u ∈ part ℓ M) (e : u • I = I) (v x) : value (kern n k) v (u • x) = value (kern n k) v x := by
  rw [value, ← integral_mul_left_eq_self _ u]
  simp only [mul_kern n k m e, mul_inv_rev, mul_smul, inv_smul_smul, value]

def shadow (k : ℝ → ℝ) (v : H ℓ) (z : ℍ) : ℝ := value (kern n k) v (real (ℓ := ℓ) z.toSL2R⁻¹)

theorem over_shadow (t : Test k) (v) : Over (value (kern n k) v) (shadow n k v) := by
  obtain ⟨κ, c, e⟩ := exists_kernel (smooth_kern n t).1 (smooth_kern n t).2
  refine ⟨funext (e v) ▸ c.inner continuous_const, fun r => ?_⟩
  rw [← value_kern n k (real_mem ((r⁻¹ • I).toSL2R⁻¹ * r⁻¹)) (by rw [real_smul, mul_smul, inv_smul_eq_iff, toSL2R_smul_I])]
  simp [shadow]

theorem isLift_shadow (t : Test k) (v) : IsLift (selberg n k v) (shadow n k v) := ⟨_, over_shadow n t v, op_ae (smooth_kern n t).1 (smooth_kern n t).2 v⟩

theorem invariant_shadow (t : Test k) (v) : Invariant (M * ℓ) (shadow n k v) :=
  ((over_shadow n t v).invariant_iff n).2 fun _ m => value_kern n k (level_le m) (level_smul m _) v

theorem shadow_eq (t : Test k) (h : IsLift v f) (i : Invariant (M * ℓ) f) : shadow n k v = smear k f := funext fun z => by
  obtain ⟨F, a, h⟩ := h
  obtain ⟨c, p⟩ := (exists_density n).choose_spec
  have e := ((measurePreserving_mul_right volume (real (ℓ := ℓ) z.toSL2R⁻¹)).comp (Measure.measurePreserving_inv volume)).quasiMeasurePreserving.ae ((ae_quotient _).1 h)
  let φ (w : ℍ) := k (apart I w) * f (z.toSL2R • w) / (exists_density n).choose
  have m : Continuous φ := ((t.smooth₂.continuous I).mul (a.continuous_base.comp (continuous_const_smul _))).div_const _
  trans ∫ g in (part ℓ M : Set (G ℓ)), φ (g • I)
  · rw [← integral_indicator (isOpen_part n).measurableSet]
    refine integral_congr_ae (e.mono fun g e => (congrArg (kern n k g * ·) e).trans ?_)
    by_cases m : g ∈ part ℓ M
    · simp only [Function.comp_apply, a.eq_part n i _ (mul_mem (inv_mem m) (real_mem _))]
      simp [kern, m, φ, mul_smul]; ring
    · simp [kern, m]
  · rw [← integral_map p.aemeasurable m.aestronglyMeasurable, p.map_eq, integral_smul_nnreal_measure, integral_div, NNReal.smul_def, smul_eq_mul,
      mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 c)]
    exact (smear_smul k f (Matrix.SpecialLinearGroup.mapGL ℝ z.toSL2R) I).symm.trans (congrArg _ z.toSL2R_smul_I)

structure Classic (M : ℕ) (v : H ℓ) (f : ℍ → ℝ) : Prop where
  lift : IsLift v f
  invariant : Invariant (M * ℓ) f

theorem classic_shadow (t : Test k) (v) : Classic M (selberg n k v) (shadow n k v) := ⟨isLift_shadow n t v, invariant_shadow n t v⟩

theorem Classic.classical_selberg_convolution (h : Classic M v f) (t : Test k) : Classic M (selberg n k v) (smear k f) := shadow_eq n t h.1 h.2 ▸ classic_shadow n t v

theorem Classic.fixed (h : Classic M v f) (n : ¬ℓ ∣ M) : Fixed M v := (h.1.fixed_iff n).2 h.2

theorem Classic.smul (h : Classic M v f) (c : ℝ) : Classic M (c • v) (c • f) := ⟨h.1.smul c, h.2.map (c * ·)⟩

theorem Classic.add {w g} (h : Classic M v f) (k : Classic M w g) : Classic M (v + w) (f + g) :=
  ⟨h.1.add k.1, fun γ m z => congr($(h.2 γ m z) + $(k.2 γ m z))⟩

theorem Acts.comm {A T} (a : Acts A T) (t : Test k) (h : Classic M v f) (x : Fixed M (A v)) : A (selberg n k v) = selberg n k (A v) :=
  ((a (h.classical_selberg_convolution n t).1).1.eq_iff (Classic.classical_selberg_convolution n ⟨(a h.1).1, ((a h.1).1.fixed_iff n).1 x⟩ t).1).2 ((a h.1).2 k t).symm

theorem Acts.eigen {A T} (a : Acts A T) (t : Test k) (h : Classic M v f) {c : ℝ} (e : A v = c • v) : A (selberg n k v) = c • selberg n k v := by
  rw [a.comm n t h (e ▸ (h.smul c).fixed n), e, map_smul]

def bump (δ u : ℝ) : ℝ := expNegInvGlue (δ ^ 2 - u ^ 2)

theorem bump_eq_zero {δ u} (h : |δ| ≤ |u|) : bump δ u = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (sq_le_sq.2 h))

theorem test_bump (δ) : Test (bump δ) :=
  ⟨expNegInvGlue.contDiff.comp (by fun_prop), .intro (isCompact_closedBall 0 |δ|) fun u m => bump_eq_zero (le_of_lt (by simpa using m))⟩

theorem positive (h : ∀ u ∈ part ℓ M, u • I = I → rep u v = v) (z : v ≠ 0) : ∀ᶠ δ in 𝓝[>] 0, 0 < ⟪v, selberg n (bump δ) v⟫ := by
  let φ (w : ℍ) := ⟪v, rep (real w.toSL2R) v⟫
  have e g (m : g ∈ part ℓ M) : ⟪v, rep g v⟫ = φ (g • I) := by
    nth_rw 2 [← h _ (mul_mem (inv_mem m) (real_mem (g • I).toSL2R)) (by rw [mul_smul, real_smul, toSL2R_smul_I, inv_smul_smul])]
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  have c : Continuous φ := continuous_const.inner ((continuous_rep v).comp (continuous_real.comp continuous_toSL2R))
  have o : 0 < ⟪v, rep (1 : G ℓ) v⟫ := by rw [map_one]; exact real_inner_self_pos.2 z
  obtain ⟨ε, p, l⟩ := Metric.eventually_nhds_iff.1 ((c.tendsto _).eventually_const_lt (o.trans_eq (e 1 (one_mem _))))
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Real.one_lt_cosh.2 p.ne'))] with δ ⟨a, b⟩
  have s := smooth_kern n (test_bump δ)
  rw [selberg, inner_op s.integrable]
  refine (s.1.mul (continuous_const.inner (continuous_rep v))).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) s.2.mul_right (fun g => ?_)
    (mul_ne_zero (by simp [kern, apart, bump, a.ne', (exists_density n).choose_spec.1]) o.ne')
  change 0 ≤ kern n _ g * _
  by_cases m : g ∈ part ℓ M
  swap; simp [kern, m]
  rw [kern, indicator_of_mem m]
  obtain d | d := lt_or_ge (dist (g • I) I) ε
  · exact mul_nonneg (div_nonneg (expNegInvGlue.nonneg _) (NNReal.coe_nonneg _)) ((l (by rwa [one_smul])).le.trans (e g m).ge)
  · rw [bump_eq_zero, zero_div, zero_mul]
    rw [abs_of_pos a, apart_comm, apart_eq]
    exact le_abs.2 (.inl (by linarith [Real.cosh_le_cosh.2 (abs_le_abs_of_nonneg p.le d)]))

theorem Classic.positive (h : Classic M v f) : v ≠ 0 → ∀ᶠ δ in 𝓝[>] 0, 0 < ⟪v, selberg n (bump δ) v⟫ := Lift.positive n <| by
  rintro _ ⟨r, u, m, rfl⟩ e
  rw [mul_smul, level_smul m] at e
  rw [map_mul, mul_apply_eq_comp, h.fixed n u m]
  exact ((acts_rep (one_mem _) e (fun s => ⟨_, by rw [mul_one, ← map_inv, ← map_mul]⟩) (one_smul _) h.1).1.eq_iff h.1).2 rfl

end Maass.Automorphic.Lift
