import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.FunctionalEquations
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalTestFunctions
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Divisibility.Main

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open Filter Topology Set Function MeasureTheory BoundedContinuousFunction
open scoped FourierTransform SchwartzMap ContDiff
open Complex (I)

namespace Arch

structure Fraction (γ : ℝ → ℂ) (R : ℕ) (Z W : ℂ → ℂ) : Prop where
  den : AnalyticOnNhd ℂ Z {s | s.re < R}
  num : AnalyticOnNhd ℂ W {s | s.re < R}
  eq (t : ℝ) : W (-5 + t * I) = γ t * Z (-5 + t * I)

theorem Fraction.cross {γ R R' Z W Z' W'} (a : Fraction γ R Z W) (b : Fraction γ R' Z' W') {s : ℂ} (p : s.re < R) (q : s.re < R') :
    W s * Z' s = W' s * Z s := by
  have m (R : ℕ) : (-5 + (0 : ℝ) * I).re < R := lt_of_lt_of_le (by simp) R.cast_nonneg
  refine ((a.num.mono inter_subset_left).mul (b.den.mono inter_subset_right)).eqOn_of_preconnected_of_frequently_eq
    ((b.num.mono inter_subset_right).mul (a.den.mono inter_subset_left))
    ((convex_halfSpace_re_lt _).inter (convex_halfSpace_re_lt _)).isPreconnected ⟨m R, m R'⟩ ?_ ⟨p, q⟩
  have : Tendsto (fun t : ℝ => -5 + t * I) (𝓝[≠] 0) (𝓝[≠] (-5 + (0 : ℝ) * I)) :=
    ContinuousWithinAt.tendsto_nhdsWithin (by fun_prop) fun _ => by simp
  exact this.frequently (.of_forall fun t => by rw [a.eq, b.eq]; ring)

theorem exists_gamma {γ : ℝ → ℂ} (h : ∀ R : ℕ, ∃ C, ∀ s : ℂ, |s.re| < R → C ≤ |s.im| →
    ∃ Z W, Fraction γ R Z W ∧ Z s ≠ 0 ∧ ‖W s / Z s‖ ≤ C * |s.im| ^ (6 - 3 * s.re)) : ∃ g, IsGamma g ∧ ∀ t : ℝ, g (-5 + t * I) = γ t := by
  have (s : ℂ) : ∃ c, (∀ t : ℝ, s = -5 + t * I → c = γ t) ∧ ∀ {R Z W}, Fraction γ R Z W → s.re < R → Z s ≠ 0 → W s / Z s = c := by
    by_cases k : ∃ R Z W, Fraction γ R Z W ∧ s.re < R ∧ Z s ≠ 0
    · obtain ⟨R, Z, W, a, p, n⟩ := k
      exact ⟨W s / Z s, fun t e => (div_eq_iff n).2 (e ▸ a.eq t), fun b q m => (div_eq_div_iff m n).2 (b.cross a q p)⟩
    · exact ⟨γ s.im, by simp +contextual, fun a p n => (k ⟨_, _, _, a, p, n⟩).elim⟩
  choose g l e using this
  have near {s : ℂ} {R : ℝ} (p : s.re < R) : ∀ᶠ z in 𝓝 s, z.re < R := Complex.continuous_re.continuousAt.eventually_lt_const p
  refine ⟨g, ⟨fun s => ?_, fun R => ?_⟩, fun t => l _ t rfl⟩
  · obtain ⟨R, p⟩ := exists_nat_gt |s.re|
    obtain ⟨C, k⟩ := h R
    obtain ⟨Z, W, a, n, -⟩ := k ⟨s.re, C⟩ p (le_abs_self C)
    replace p := lt_of_abs_lt p
    refine ((a.num s p).meromorphicAt.div (a.den s p).meromorphicAt).congr ?_
    filter_upwards [nhdsWithin_le_nhds (near p), (a.den s p).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun z =>
      n (a.den.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_halfSpace_re_lt _).isPreconnected p z p)] with z using e z a
  · obtain ⟨N, p⟩ := exists_nat_gt R
    refine (h N).imp fun C k s q m => ?_
    obtain ⟨Z, W, a, n, b⟩ := k s (q.trans_lt p) m
    replace p := lt_of_abs_lt (q.trans_lt p)
    refine ⟨((a.num s p).div (a.den s p) n).congr ?_, e s a p n ▸ b⟩
    filter_upwards [near p, (a.den s p).continuousAt.eventually_ne n] with z using e z a

variable [Datum] [Algebra E ℝ]

theorem analytic {K : ℂ → (Alg ℝ)ˣ → ℂ} {R : ℝ} (F : (Alg ℝ)ˣ →ᵇ ℂ) (e : ∀ s z g, K (s + z) g = K s g * (‖reducedNorm₂ g.1‖ : ℂ) ^ z)
    (i : ∀ s : ℂ, s.re < R → Integrable (K s)) : AnalyticOnNhd ℂ (fun s => ∫ g, K s g * F g) {s | s.re < R} := by
  have := _root_.Automorphic.Rankin.Divides.differentiableOn_laplace (μ := volume) (K := fun s g => K (R - s) g * F g) (l := fun g => -Real.log ‖reducedNorm₂ g.1‖)
    (Continuous.measurable (by fun_prop)).log.neg (fun s g => by
      rw [sub_eq_add_neg, e, Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (norm_nonneg _)]; push_cast; ring_nf)
    fun s p => (i _ (by simpa)).mul_bdd F.continuous.aestronglyMeasurable (.of_forall F.norm_coe_le_norm)
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt Complex.continuous_re continuous_const)
  simpa [comp_def] using this.comp (f := fun s : ℂ => R - s) (s := {s | s.re < R}) (by fun_prop) fun _ => by simp

theorem integral_affine (f : Alg ℝ → ℂ) {u : ℝ} (n : u ≠ 0) : ∫ x, f x = (|u| ^ 9 : ℝ) * ∫ y, f (1 + u • y) := by
  have := Measure.integral_comp_smul (volume.map toNine) (fun y => f (1 + toNine.symm y)) u
  have e (f : Nine → ℂ) : ∫ y, f y ∂volume.map toNine = ∫ x, f (toNine x) := toNine.toHomeomorph.measurableEmbedding.integral_map f
  simp only [e, map_smul, toNine.symm_apply_apply, integral_add_left_eq_self] at this
  simp [this, n]

theorem exists_flat (k : ℕ) (ξ : Alg ℝ) (n : reducedNorm₂ ξ ≠ 0) : ∃ f : 𝓢(Nine, ℂ), HasCompactSupport f ∧ transform 𝐞 (f ∘ toNine) ξ ≠ 0 ∧
    ∀ χ (s : ℂ), s.re + 1 ≤ k → Integrable (dual 𝐞 χ s (f ∘ toNine)) := by
  obtain ⟨c, L, z, e⟩ := exists_fourier
  let A : Subalgebra ℝ (Nine → ℝ) :=
    { carrier := {P | ∀ f : 𝓢(Nine, ℂ), HasCompactSupport f → ∃ g : 𝓢(Nine, ℂ), HasCompactSupport g ∧ ∀ y, 𝓕 g y = P y • 𝓕 f y}
      mul_mem' p q f c := by
        obtain ⟨g, c, a⟩ := q f c
        exact (p g c).imp fun _ h => ⟨h.1, by simp only [h.2, a, Pi.mul_apply, mul_smul, implies_true]⟩
      add_mem' p q f c := by
        obtain ⟨g, a, x⟩ := p f c
        obtain ⟨h, b, y⟩ := q f c
        exact ⟨g + h, a.add b, by simp [x, y, add_mul]⟩
      algebraMap_mem' r f c := ⟨(r : ℂ) • f, c.mul_left (f := fun _ => (r : ℂ)), by simp⟩ }
  have m := A.pow_mem (reducedNorm_mem_subalgebra L fun l f c => ⟨(2 * Real.pi * I)⁻¹ • LineDeriv.lineDerivOp ((InnerProductSpace.toDual ℝ _).symm l) f,
    .mul_left (f := fun _ => (2 * Real.pi * I)⁻¹) (c.of_isClosed_subset isClosed_closure (f.tsupport_lineDerivOp_subset _)), fun y => by
      rw [FourierTransform.fourier_smul, SchwartzMap.fourier_lineDerivOp_eq, inv_smul_smul₀ (by simp)]
      simp [real_inner_comm ((InnerProductSpace.toDual ℝ _).symm l), l.hasTemperateGrowth]⟩) k
  let b : ContDiffBump (0 : Nine) := default
  have s : HasCompactSupport fun x => Complex.exp ((2 * Real.pi * inner ℝ x (L ξ) : ℝ) * I) * b x := (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
  let g : 𝓢(Nine, ℂ) := s.toSchwartzMap (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))).mul
    contDiff_const).cexp.mul (Complex.ofRealCLM.contDiff.comp b.contDiff))
  obtain ⟨f, c', h⟩ := m g s
  replace e (ξ) : transform 𝐞 (f ∘ toNine) ξ = c * reducedNorm₂ ξ ^ k • 𝓕 g (L ξ) := by simp [e, ← SchwartzMap.fourier_coe, h]
  refine ⟨f, c', e ξ ▸ mul_ne_zero (by simpa) (smul_ne_zero (pow_ne_zero k n) ?_), fun χ s l => integrable_dual_of χ s ?_⟩
  · rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simpa [g, ← mul_assoc, ← Complex.exp_add, integral_complex_ofReal] using b.integral_pos.ne'
  obtain ⟨N, p⟩ := exists_nat_ge (-1 - s.re + k)
  simp only [e, ← mul_smul_comm]
  refine .const_mul (((integrable_schwartz L (𝓕 g) 0).norm.add (integrable_schwartz L (𝓕 g) N).norm).mono'
    ((continuous_reducedNorm₂.norm.measurable.pow_const _).aestronglyMeasurable.smul (Continuous.aestronglyMeasurable (by fun_prop))) (.of_forall fun ξ => ?_)) _
  simp only [Pi.add_apply, Pi.smul_apply', norm_smul, ← mul_assoc, ← add_mul, norm_pow, norm_norm, Real.norm_rpow_of_nonneg (norm_nonneg _)]
  gcongr
  rw [← Real.rpow_natCast _ k, ← Real.rpow_natCast _ N, pow_zero]
  refine (Real.le_rpow_add (norm_nonneg _) ..).trans ((le_total ‖reducedNorm₂ ξ‖ 1).elim (fun o => ?_) fun o => ?_)
  · exact le_add_of_le_of_nonneg (Real.rpow_le_one (norm_nonneg _) o (by linarith)) (by positivity)
  · exact le_add_of_nonneg_of_le zero_le_one (Real.rpow_le_rpow_of_exponent_le o p)

def shrink (b : Alg ℝ → ℂ) (u : ℝ) (x : Alg ℝ) : ℂ := b (u⁻¹ • (x - 1))

variable {b : Alg ℝ → ℂ} {u : ℝ} (χ : Char ℝ) (s : ℂ)

theorem norm_dual_shrink (n : u ≠ 0) (g) : ‖dual 𝐞 χ s (shrink b u) g‖ = |u| ^ 9 * |u| ^ (3 * s.re - 6) * ‖dual 𝐞 χ s b (g * (scalar (.mk0 u n))⁻¹)‖ := by
  have (ξ : Alg ℝ) : transform 𝐞 (shrink b u) ξ = (|u| ^ 9 : ℝ) * (𝐞 (trd ξ) * transform 𝐞 b (u • ξ)) := by
    rw [transform, integral_affine _ n, transform, ← integral_const_mul (𝐞 _ : ℂ)]
    simp [shrink, n, add_mul, AddChar.map_add_eq_mul, mul_left_comm]
  have p := abs_pos.2 n
  rw [show 3 * s.re - 6 = (3 : ℕ) * (s.re - 2) by push_cast; ring, Real.rpow_natCast_mul p.le]
  simp [dual, this, ← Algebra.smul_def, Real.mul_rpow, Real.inv_rpow, field]

theorem eventually_unit (c : HasCompactSupport b) : ∀ᶠ u : ℝ in 𝓝 0, ∀ y ∈ tsupport b, IsUnit (1 + u • y) :=
  c.eventually_forall_of_forall_eventually fun y _ => ContinuousAt.eventually_mem (f := fun z : ℝ × Alg ℝ => 1 + z.1 • z.2) (by fun_prop)
    (isOpenEmbedding_val.isOpen_range.mem_nhds ⟨1, by simp⟩)

theorem continuousAt_phase (d : Continuous b) (c : HasCompactSupport b) {H : Alg ℝ → ℂ} (h : ∀ g : (Alg ℝ)ˣ, ContinuousAt H g.1) {m : ℝ → Alg ℝ → ℝ}
    (k : Continuous fun z : (ℝ × ℝ) × Alg ℝ => m z.1.1 z.2) (σ : ℝ) : ContinuousAt (fun z : ℝ × ℝ =>
      ∫ y, b y * H (1 + z.1 • y) * Complex.exp ((z.2 * z.1 + I) * (m z.1 y * dslope Real.log 1 (reducedNorm₂ (1 + z.1 • y)) : ℝ))) (0, σ) := by
  refine (continuousOn_integral_of_compact_support c ?_ ?_).continuousAt ((eventually_unit c).prod_inl_nhds σ)
  swap; intro _ _ _ t; simp [image_eq_zero_of_notMem_tsupport t]
  refine fun z u => ContinuousAt.continuousWithinAt ?_
  by_cases t : z.2 ∈ tsupport b
  · obtain ⟨g, e : g.1 = 1 + z.1.1 • z.2⟩ := u.1 _ t
    have f : ContinuousAt (fun z : (ℝ × ℝ) × Alg ℝ => 1 + z.1.1 • z.2) z := by fun_prop
    have l : ContinuousAt (dslope Real.log 1) (reducedNorm₂ g.1) := ((continuousOn_dslope (compl_singleton_mem_nhds one_ne_zero)).2
      ⟨Real.continuousOn_log, Real.differentiableAt_log one_ne_zero⟩).continuousAt (compl_singleton_mem_nhds (by simp))
    have l := Tendsto.ofReal (k.continuousAt.fun_mul ((l.comp continuous_reducedNorm₂.continuousAt).comp_of_eq f e.symm))
    have s : Continuous fun z : (ℝ × ℝ) × Alg ℝ => z.1.2 * z.1.1 + I := by fun_prop
    exact ((d.snd'.continuousAt.fun_mul ((h g).comp_of_eq f e.symm)).tendsto.mul ((s.tendsto z).mul l).cexp :)
  · exact EventuallyEq.continuousAt (y := 0) (((notMem_tsupport_iff_eventuallyEq.1 t).prod_inr_nhds z.1).mono fun _ h => by simp [uncurry, h])

theorem exists_lower (d : Continuous b) (c : HasCompactSupport b) (z : transform 𝐞 b ((2 * Real.pi)⁻¹ • 1) ≠ 0) (F : (Alg ℝ)ˣ →ᵇ ℂ) (n : F 1 ≠ 0) (R : ℝ) :
    ∃ ε > 0, ∀ᶠ u : ℝ in 𝓝 0, ∀ s : ℂ, |s.re| ≤ R → s.im * u = 1 → |u| ^ 9 * ε ≤ ‖∫ g, direct χ s (shrink b u) g * F g‖ := by
  obtain ⟨a, p, e⟩ := exists_integral_units ℝ
  let H := extend Units.val (fun g => weight χ (-2) g * F g) 0
  have h (g : (Alg ℝ)ˣ) : H g = weight χ (-2) g * F g := Units.val_injective.extend_apply ..
  let m (u : ℝ) (y : Alg ℝ) := trd y + u * (reducedMiddleCoeff y + u * reducedNorm₂ y)
  let J (z : ℝ × ℝ) := ∫ y, b y * H (1 + z.1 • y) * Complex.exp ((z.2 * z.1 + I) * (m z.1 y * dslope Real.log 1 (reducedNorm₂ (1 + z.1 • y)) : ℝ))
  have j (σ) : ContinuousAt J (0, σ) := continuousAt_phase (m := m) d c
    (fun _ => isOpenEmbedding_val.continuousAt_iff.1 (by simp only [comp_def, h]; fun_prop)) (by unfold m; fun_prop) σ
  have zero (σ) : J (0, σ) = F 1 * transform 𝐞 b ((2 * Real.pi)⁻¹ • 1) := by
    rw [transform, ← integral_const_mul]
    refine congrArg _ (funext fun y => ?_)
    simp [show H 1 = _ from h 1, m, Real.fourierChar_apply]; field_simp
  have q := norm_pos_iff.2 (mul_ne_zero n z)
  refine ⟨_, div_pos (half_pos q) p, ((isCompact_Icc (a := -R) (b := R)).eventually_forall_of_forall_eventually (P := fun u σ => _ ≤ ‖J (u, σ)‖) fun σ _ =>
    (j σ).norm.eventually_const_le ((half_lt_self q).trans_eq (congrArg _ (zero σ).symm))).mono fun u k s l o => ?_⟩
  have n := right_ne_zero_of_mul_eq_one o
  suffices a * ∫ g, direct χ s (shrink b u) g * F g = (|u| ^ 9 : ℝ) * J (u, s.re) by
    grw [← mul_div_assoc, div_le_iff₀' p, k _ (abs_le.1 l)]
    simpa [abs_of_pos p] using (congrArg norm this).ge
  convert (e fun x => shrink b u x * H x * Complex.exp (Real.log (reducedNorm₂ x) * s)).symm using 1
  · congr 2; ext g
    rw [h, direct, show s + 1 = -2 + s + (3 : ℕ) by push_cast; ring, weight_add, weight_add, Complex.cpow_natCast,
      Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (norm_nonneg _)]
    simp; ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x k => by simp [show H x = 0 from extend_apply' _ _ _ k], integral_affine _ n]
  refine congrArg _ (congrArg _ (funext fun y => ?_))
  have : Real.log (reducedNorm₂ (1 + u • y)) = u * m u y * dslope Real.log 1 (reducedNorm₂ (1 + u • y)) :=
    (sub_smul_dslope_of_zero Real.log_one _).symm.trans (by simp [reducedNorm_one_add_smul, m])
  rw [this, shrink, add_sub_cancel_left, inv_smul_smul₀ n, show s.re * u + I = s * u from Complex.ext (by simp) (by simp [o])]
  push_cast; ring_nf

theorem norm_dual_le {R : ℝ} (l : |s.re| ≤ R) (g) : ‖dual 𝐞 χ s b g‖ ≤ ‖dual 𝐞 χ R b g‖ + ‖dual 𝐞 χ (-R) b g‖ := by
  simp only [dual, norm_mul, norm_weight, ← mul_add]
  gcongr
  obtain o | o := le_total 1 ‖reducedNorm₂ g.1‖
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le o (by simpa using (abs_le.1 l).2)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge (by simp) o (by simpa using (abs_le.1 l).1))

theorem main (F H : (Alg ℝ)ˣ →ᵇ ℂ) (n : F 1 ≠ 0) {γ : Char ℝ → ℂ}
    (h : ∀ χ (Φ : Alg ℝ → ℂ), ContDiff ℝ ∞ (fun y => Φ (Alg.coords.symm y)) → Continuous Φ → HasCompactSupport Φ → (∀ x ∈ tsupport Φ, IsUnit x) →
      (∀ s, Integrable (direct χ s Φ)) ∧ Continuous (transform 𝐞 Φ) ∧ ∫ g, dual 𝐞 χ (-5) Φ g * H g = γ χ * ∫ g, direct χ (-5) Φ g * F g) :
    ∃ g, IsGamma g ∧ ∀ t : ℝ, g (-5 + t * I) = γ (twist χ t) := exists_gamma fun R => by
  obtain ⟨f, c, z, i⟩ := exists_flat (R + 1) ((2 * Real.pi)⁻¹ • 1) (by simp [reducedNorm_smul])
  set b := f ∘ toNine
  replace i (s : ℂ) (l : s.re ≤ R) := (i χ s (by simpa)).norm
  replace c : HasCompactSupport b := c.comp_homeomorph toNine.toHomeomorph
  have d : Continuous b := by fun_prop
  obtain ⟨ε, p, low⟩ := exists_lower χ d c z F n R
  obtain ⟨C, -, k⟩ := hasBasis_cobounded_norm.eventually_iff.1 (tendsto_inv₀_cobounded.eventually (low.and (eventually_unit c)))
  let M := ∫ g, ‖dual 𝐞 χ (R : ℝ) b g‖ + ‖dual 𝐞 χ (-(R : ℝ)) b g‖
  refine ⟨max (max C 1) (M * ‖H‖ / ε), fun s r l => ?_⟩
  simp only [max_le_iff] at l
  obtain ⟨low, unit⟩ := @k s.im l.1.1
  have z : s.im ≠ 0 := abs_pos.1 (by linarith)
  replace low := low s r.le (mul_inv_cancel₀ z)
  have n := inv_ne_zero z
  set u := s.im⁻¹
  have t : tsupport (shrink b u) ⊆ (1 + u • ·) '' tsupport b := fun x m =>
    ⟨_, tsupport_comp_subset_preimage b (f := fun x => u⁻¹ • (x - 1)) (by fun_prop) m, by simp [n]⟩
  replace h (χ) := h χ (shrink b u) (by
    simp only [shrink, b, comp_apply, map_smul, map_sub]
    exact (f.smooth ⊤).comp (((Alg.coords.symm.trans toNine).contDiff.sub contDiff_const).const_smul _))
    (by unfold shrink; fun_prop) ((c.image (by fun_prop)).of_isClosed_subset isClosed_closure t) (t.trans (image_subset_iff.2 unit))
  have j (s : ℂ) (l : s.re ≤ R) := ((i s l).comp_mul_right (scalar (.mk0 u n))⁻¹).const_mul (|u| ^ 9 * |u| ^ (3 * s.re - 6))
  refine ⟨_, _, ⟨analytic F (fun s z g => direct_add χ s g z (shrink b u)) fun s _ => (h χ).1 s,
    analytic (K := fun s => dual 𝐞 χ s (shrink b u)) H (fun s z g => dual_add χ s g z 𝐞 (shrink b u)) fun s l => (j s l.le).mono'
      (((h χ).2.1.comp Units.continuous_coe_inv).mul (continuous_weight ..)).aestronglyMeasurable (.of_forall fun g => (norm_dual_shrink χ s n g).le),
    fun t => by simpa only [direct_twist, dual_twist] using (h (twist χ t)).2.2⟩, norm_pos_iff.1 (low.trans_lt' (by positivity)), ?_⟩
  have up := norm_integral_le_of_norm_le ((j s (le_of_abs_le r.le)).mul_const ‖H‖)
    (.of_forall fun g => norm_mul_le_of_le (norm_dual_shrink χ s n g).le (H.norm_coe_le_norm g))
  have m : ∫ g, ‖dual 𝐞 χ s b g‖ ≤ M := integral_mono (i s (le_of_abs_le r.le)) ((i _ (by simp)).add (i _ (by simp))) (norm_dual_le χ s r.le)
  rw [integral_mul_const, integral_const_mul, integral_mul_right_eq_self (‖dual 𝐞 χ s b ·‖)] at up
  grw [norm_div, ← low, up, m, ← le_max_right]
  rw [show |u| ^ (3 * s.re - 6) = |s.im| ^ (6 - 3 * s.re) by rw [abs_inv, ← Real.rpow_neg_eq_inv_rpow, neg_sub]]
  apply le_of_eq; field_simp

end Arch

theorem Local.Solves.real [Datum] {w} {γ : Char ℝ → ℂ} (h : (real w).Solves γ) (χ) : ∃ g, IsGamma g ∧ ∀ t : ℝ, g (-5 + t * I) = γ (twist χ t) := by
  obtain ⟨F, H, n, h⟩ := h
  refine @Arch.main _ (Local.real w).algebra χ F H n γ fun χ Φ a b c d => ?_
  have T : (Local.real w).IsTest Φ := ⟨a, b, c, d⟩
  rw [← show (Local.real w).e = 𝐞 from DFunLike.ext _ _ (e_real w)]
  exact ⟨T.integrable_direct χ, T.continuous_transform, h χ Φ T⟩

end SteinbergRankThree.Analysis.Standard
