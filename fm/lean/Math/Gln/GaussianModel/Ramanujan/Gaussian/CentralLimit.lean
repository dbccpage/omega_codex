import Gln.GaussianModel.Ramanujan.Gaussian.Sums
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Mathlib.Probability.CentralLimitTheorem

noncomputable section

namespace RamanujanBound.Gauss
open GaussianFoundations GaussianFoundations.Flag Maass MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

theorem tendsto_of_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ] (i : MemLp (fun x => x) 2 μ) (z : ∫ x, x ∂μ = 0) {σ : ℝ}
    (v : ∫ x, x ^ 2 ∂μ = σ ^ 2) {ν : ℕ → Measure ℝ} [p : ∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ n s, charFun (ν n) s = charFun μ ((√n)⁻¹ * s) ^ n) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂gaussianReal 0 (σ ^ 2).toNNReal)) := by
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto (μs := fun n => ⟨ν n, p n⟩) (μ := ⟨gaussianReal 0 _, inferInstance⟩)).1
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun s => ?_) f
  simp only [ProbabilityMeasure.coe_mk, h, charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]
  obtain rfl | n := eq_or_ne σ 0
  · have e : ∀ᵐ x ∂μ, x = 0 := ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i.integrable_sq).1 (by simpa using v)).mono fun _ => sq_eq_zero_iff.1
    have k s : charFun μ s = 1 := by rw [charFun_apply, integral_congr_ae (g := fun _ => 1) (e.mono fun _ e => by simp [e])]; simp
    simp [k]
  · convert tendsto_charFun_inv_sqrt_mul_pow (P := μ) (X := (σ⁻¹ * ·)) (by fun_prop) ((integral_const_mul _ fun x => x).trans (by rw [z, mul_zero]))
      (by simp [mul_pow, integral_const_mul, v, n]) (σ * s) using 3
    · rw [charFun_map_mul]; congr 1; field_simp
    · push_cast; ring

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (y z : GaussianFoundations.Flag α)

def diff : Measure ℝ := (joint y z).map fun p => p.1 - p.2

theorem integral_diff (f : ℝ → ℝ) (m : Measurable f := by fun_prop) : ∫ x, f x ∂diff y z = ∫ p, f (p.1 - p.2) ∂joint y z :=
  integral_map (by fun_prop) m.aestronglyMeasurable

instance : IsFiniteMeasure (diff y z) := by unfold diff; infer_instance

@[simp] theorem diff_zero : diff y 0 = y.law := ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
  rw [integral_diff _ _ _ f.continuous.measurable]; simpa using y.integral_joint_const 0 (fun p => f (p.1 - p.2)) (by fun_prop)

theorem integral_diff_id : ∫ x, x ∂diff y z = y.mean - z.mean := by
  rw [integral_diff y z fun x => x, integral_sub (integrable_fst ..) (integrable_snd ..)]; simp

theorem integral_diff_sq : ∫ x, x ^ 2 ∂diff y z = d2 y z ^ 2 := by rw [integral_diff y z (· ^ 2), d2_sq_eq_integral]

theorem diff_smul {c : ℝ} (h : 0 ≤ c) : diff (c • y) (c • z) = (diff y z).map (c * ·) := by
  rw [diff, diff, smul_eq _ h, smul_eq _ h, joint_comp, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, mul_sub]

theorem integral_sq_gaussian (v : NNReal) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  simpa using (variance_eq_integral (μ := gaussianReal 0 v) (X := id) aemeasurable_id).symm

theorem exists_tail (C : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ R > 0, ∀ σ, σ ^ 2 ≤ C → ∫ x, max (x ^ 2 - R) 0 ∂gaussianReal 0 (σ ^ 2).toNNReal ≤ ε := by
  obtain ⟨R, r, l⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_nhds (x := C ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1)).div_atTop tendsto_id).eventually_le_const pos)).exists
  refine ⟨R, r, fun σ b => le_trans ?_ l⟩
  have e : gaussianReal 0 (σ ^ 2).toNNReal = (gaussianReal 0 1).map (σ * ·) := by
    rw [gaussianReal_map_const_mul]; congr 1 <;> simp [← NNReal.coe_inj, sq_nonneg]
  have i : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    simpa [(by decide : Even 4).pow_abs] using (memLp_id_gaussianReal' (μ := 0) (v := 1) (4 : ℕ) (by simp)).integrable_norm_pow'
  rw [e, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul, ← integral_div]
  refine integral_mono_of_nonneg (.of_forall (by simp)) ((i.const_mul _).div_const _) (.of_forall fun x => max_le ?_ (div_nonneg (by positivity) r.le))
  have : (σ ^ 2) ^ 2 * x ^ 4 ≤ C ^ 2 * x ^ 4 := by gcongr
  refine (le_div_iff₀ r).2 ?_; nlinarith [sq_nonneg ((σ * x) ^ 2 - R), mul_nonneg r.le (sq_nonneg (σ * x))]

variable {y z}

theorem moments_of_diff {σ : ℝ} (p : 0 ≤ σ) (h : diff y z = gaussianReal 0 (σ ^ 2).toNNReal) : y.mean = z.mean ∧ d2 y z = σ := by
  rw [← sub_eq_zero, ← integral_diff_id, ← sq_eq_sq₀ (d2_nonneg ..) p, ← integral_diff_sq, h, integral_sq_gaussian]; simp [sq_nonneg]

end

variable {L : Lin}

instance instIsProbabilityMeasureProdRealJointSubUnit [Ranked L] (y z : GaussianFoundations.Flag (L.Sub Unit)) : IsProbabilityMeasure (joint y z) := isProbabilityMeasure_iff_real.2 (by simp)

instance instIsProbabilityMeasureRealLawSubUnit [Ranked L] (y : GaussianFoundations.Flag (L.Sub Unit)) : IsProbabilityMeasure y.law := isProbabilityMeasure_iff_real.2 (by simp)

instance [Ranked L] (y z : GaussianFoundations.Flag (L.Sub Unit)) : IsProbabilityMeasure (diff y z) :=
  ⟨by rw [diff, Measure.map_apply (by fun_prop) .univ]; simp⟩

variable [Tensor L]

theorem exists_sites {I : Type*} [Countable I] (y : I → GaussianFoundations.Flag (L.Sub Unit)) : ∃ S : Set Site, S.Countable ∧ ∀ i, (y i).In (On S ·) :=
  let ⟨S, c, h⟩ := exists_on_family fun p : I × ℚ => y p.1 p.2
  ⟨S, c, fun i => (y i).in_of_dense (On.closed S _) (Rat.denseRange_cast.mono (Set.range_subset_iff.2 fun r => h (i, r)))⟩

def flagLim (𝒰 : Ultrafilter ℕ) (K : ℕ → Lin) [∀ n, Tensor (K n)] : Lim ((FieldUltraproduct 𝒰 K).Sub Unit) 𝒰 fun n => (K n).Sub Unit where
  Rel X a := ulim 𝒰 X = a
  top := ultralimit_top₂
  inf h k := by rw [ultralimit_inf, h, k]
  tendsto h := h ▸ tendsto_rk_ultralimit ..

theorem exists_tends {𝒰 : Ultrafilter ℕ} {K : ℕ → Lin} [∀ n, Tensor (K n)] [∀ n, Complete (K n)] {y : ∀ n, GaussianFoundations.Flag ((K n).Sub Unit)}
    (U : UnifSq 𝒰 y) : ∃ w, (flagLim 𝒰 K).Tends y w :=
  ⟨_, Lim.tends_reg (Y := fun t => ulim 𝒰 (y · t)) (fun _ => rfl) (Lim.tame (Λ := flagLim 𝒰 K) (fun _ => rfl) U)⟩

variable [Complete L] {S : Set Site}

theorem exists_sums (c : S.Countable) (n : ℕ) : ∃ (T : Set Site) (A : GaussianFoundations.Flag (L.Sub Unit) → GaussianFoundations.Flag (L.Sub Unit)), T.Countable ∧ A 0 = 0 ∧
    (∀ y, y.In (On S ·) → (A y).In (On T ·)) ∧ (∀ y, y.In (On S ·) → y.mean = 0 → ‖A y‖ ^ 2 = n * ‖y‖ ^ 2) ∧
      ∀ y z, y.In (On S ·) → z.In (On S ·) → ∀ s, charFun (diff (A y) (A z)) s = charFun (diff y z) s ^ n := by
  induction n with
  | zero =>
    refine ⟨S, fun _ => 0, c, rfl, fun _ _ => (isLat_class _).zero, by simp, fun y z _ _ s => ?_⟩
    have := diff_smul y z le_rfl
    simp only [Flag.zero_smul] at this; rw [this]; simp
  | succ n ih =>
    obtain ⟨T, A, t, zero, o, norm, h⟩ := ih
    obtain ⟨g, -, d⟩ := exists_copy Set.countable_empty c t (by simp)
    have o' {y : GaussianFoundations.Flag (L.Sub Unit)} (h : y.In (On S ·)) : (y.map (.ofEmb (perm g))).In (On (g '' S) ·) := fun t => On.image (h t) g
    refine ⟨T ∪ g '' S, fun y => A y + y.map (.ofEmb (perm g)), t.union (c.image _), by simp [zero], fun y k =>
      In.add (fun t => On.inl (o y k t)) (fun t => On.inr (o' k t)) (isLat_class _) (On.closed _ _), fun y a m => ?_, fun y z a b s => ?_⟩
    · rw [Flag.norm_add_sq, pair_eq_mul fun s t => (On.indep (o y a s) (o' a t) d).rk_inf, norm y a m, (Map.isEmb_ofEmb _).norm, (Map.isEmb_ofEmb _).mean, m]
      push_cast; ring
    rw [diff, joint_add_add d (o y a) (o z b) (o' a) (o' b), (Map.isEmb_ofEmb _).joint, pow_succ, ← h y z a b, ← charFun_conv]
    exact congrArg (charFun · s) (Measure.map_conv_addMonoidHom (AddMonoidHom.fst ℝ ℝ - AddMonoidHom.snd ℝ ℝ) measurable_sub)

variable (L) in
theorem exists_gaussian (c : S.Countable) : ∃ G : GaussianFoundations.Flag (L.Sub Unit) → GaussianFoundations.Flag ((FieldUltrapower (hyperfilter ℕ) L).Sub Unit), G 0 = 0 ∧
    ∀ y z, y.In (On S ·) → z.In (On S ·) → y.mean = 0 → z.mean = 0 → diff (G y) (G z) = gaussianReal 0 (d2 y z ^ 2).toNNReal := by
  choose _ A _ zero _ norm h using exists_sums (L := L) c
  let B (y) (n : ℕ) := (√n)⁻¹ • A n y
  have B0 n : B 0 n = 0 := by simp [B, zero]
  have o0 := (isLat_class (L := L) (ι := Unit) (On S)).zero
  have clt {y z} (a : y.In (On S ·)) (b : z.In (On S ·)) (m : y.mean = 0) (m' : z.mean = 0) f :=
    (tendsto_of_charFun (μ := diff y z) ((memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 (memLp_sub y z)) (by simp [integral_diff_id, m, m'])
      (integral_diff_sq y z) (ν := fun n => diff (B y n) (B z n))
      (fun n s => by rw [diff_smul _ _ (by positivity), charFun_map_mul, h n y z a b]) f).mono_left Nat.hyperfilter_le_atTop
  have U {y} (a : y.In (On S ·)) (m : y.mean = 0) : UnifSq (hyperfilter ℕ) (B y) := fun ε pos => by
    obtain ⟨R, r, l⟩ := exists_tail (‖y‖ ^ 2) (half_pos pos)
    let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x => min (x ^ 2) R) (by fun_prop) R fun x => by rw [Real.norm_of_nonneg (by positivity)]; simp
    have e (μ : Measure ℝ) [IsFiniteMeasure μ] (i : Integrable (· ^ 2) μ) : ∫ x, max (x ^ 2 - R) 0 ∂μ = ∫ x, x ^ 2 ∂μ - ∫ x, f x ∂μ := by
      rw [← integral_sub i (f.integrable _)]; simp [f, ← max_sub_sub_left, max_comm]
    have t := clt a o0 m mean_zero f
    simp only [B0, diff_zero, d2_zero] at t
    refine ⟨R, (t.eventually_const_lt (sub_lt_self _ (half_pos pos))).mono fun n k => ?_⟩
    have l := l _ le_rfl
    rw [e _ (memLp_id_gaussianReal 2).integrable_sq, integral_sq_gaussian, Real.coe_toNNReal _ (sq_nonneg _)] at l
    have : ‖B y n‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [Flag.norm_smul _ (by positivity), mul_pow, norm n y a m, ← mul_assoc]
      exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using inv_mul_le_one (a := (n : ℝ)))
    rw [sqTail, e _ (integrable_sq _), ← norm_sq]; linarith
  choose! G t using fun y a m => exists_tends (K := fun _ => L) (@U y a m)
  refine ⟨G, ?_, fun y z a b m m' => ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => tendsto_nhds_unique ?_ (clt a b m m' f)⟩
  · simpa [B0, eq_comm (a := (0 : ℝ))] using (t 0 o0 mean_zero).norm (U o0 mean_zero)
  · simp only [integral_diff _ _ _ f.continuous.measurable]
    exact (t y a m).integral_joint (t z b m') (U a m) (U b m') (by fun_prop) ‖f‖ fun p =>
      (f.norm_coe_le_norm _).trans (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_left (by positivity)))

end RamanujanBound.Gauss
