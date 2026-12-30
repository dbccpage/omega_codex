import Mathlib

noncomputable section
namespace Automorphic.Vectors.Spectral
open MeasureTheory Filter Topology Metric Module.End
open scoped ContDiff Pointwise BoundedContinuousFunction InnerProductSpace

section Kernel
variable {A X : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace X] [CompactSpace X]

def slices {E : Type} [TopologicalSpace E] (ι : C(X, A)) {g : A → A → E} (c : Continuous g.uncurry) : C(A, C(X, E)) :=
  .curry ⟨fun p => g p.1 (ι p.2), c.comp (continuous_id.prodMap ι.2)⟩

theorem contDiff_slices (ι : C(X, A)) {g : A → A → ℂ} (s : ContDiff ℝ ∞ g.uncurry) : ContDiff ℝ ∞ (slices ι s.continuous) := contDiff_infty.2 fun n => by
  induction n generalizing g with
  | zero => exact contDiff_zero.2 (map_continuous _)
  | succ n ih =>
  have t : ContDiff ℝ ∞ (fun p y => fderiv ℝ (g · y) p).uncurry :=
    ContDiff.fderiv (f := fun (z : A × A) p => g p z.2) (s.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst le_rfl
  let D := slices ι t.continuous
  let L (p) : A →ₗ[ℝ] C(X, ℂ) := ⟨⟨fun v => ⟨(D p · v), by fun_prop⟩, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have d (p) : HasFDerivAt (slices ι s.continuous) (L p).toContinuousLinearMap p := .of_isLittleO <| .of_bound fun ε pos => by
    obtain ⟨r, pos', l⟩ := eventually_nhds_iff_ball.1 (Metric.tendsto_nhds.1 (D.2.tendsto p) ε pos)
    filter_upwards [ball_mem_nhds p pos'] with q m
    exact (ContinuousMap.norm_le _ (by positivity)).2 fun x => (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le' (f := (g · (ι x))) (φ := D p x)
      (fun z _ => (s.comp (contDiff_prodMk_left (ι x))).differentiable (by simp) z)
      (fun z m => ((D z - D p).norm_coe_le_norm x).trans (dist_eq_norm (D z) _ ▸ (l z m).le)) (mem_ball_self pos') m
  refine (contDiff_succ_iff_fderiv_apply (n := n)).2 ⟨fun p => (d p).differentiableAt, by simp, fun v => ?_⟩
  simp only [(d _).fderiv]
  exact ih (g := fun p y => fderiv ℝ (g · y) p v) (t.clm_apply contDiff_const)

theorem exists_kernel {Ψ : Aˣ → ℂ} (c : Continuous Ψ) (n : Ψ 1 ≠ 0) : ∃ (K : Set Aˣ) (_ : CompactSpace K) (_ : MeasurableSpace K) (_ : BorelSpace K)
    (μ : Measure K) (_ : IsFiniteMeasure μ) (κ : A → C(K, ℂ)), ContDiffAt ℝ ∞ κ 1 ∧ ∫ x, star (κ 1) x * Ψ x ∂μ ≠ 0 ∧
      ∀ᶠ y : Aˣ in 𝓝 1, ∀ Φ : Aˣ → ℂ, ∫ x, κ y x * Φ x ∂μ = ∫ x, κ 1 x * Φ (y * x) ∂μ := by
  borelize Aˣ
  have := FiniteDimensional.proper ℝ A
  have d : Continuous fun x => Ψ x / Ψ 1 := by fun_prop
  obtain ⟨V, m, pos, compact⟩ := local_compact_nhds (((Complex.continuous_re.comp d).tendsto 1).eventually_const_lt (u := 0) (by simp [n]))
  obtain ⟨b, sub, -, s, r, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) (Units.isOpenMap_val.image_mem_nhds m)
  have zero (x) (h : x ∉ V) : b x = 0 := image_eq_zero_of_notMem_tsupport fun m => h (Units.val_injective.mem_set_image.1 (sub m))
  have k := compact.mul compact
  have := isCompact_iff_compactSpace.1 k
  have t : ContDiff ℝ ∞ (fun p y : A => (b (p * y) : ℂ)).uncurry := Complex.ofRealCLM.contDiff.comp (s.comp contDiff_mul)
  let κ (p : A) := slices (X := ↥(V * V)) ⟨fun x => x.1.1, by fun_prop⟩ t.continuous (Ring.inverse p)
  let μ : Measure ↥(V * V) := .comap Subtype.val .haar
  have key (y) (m : y ∈ V) (Φ : Aˣ → ℂ) : ∫ x, κ y x * Φ x ∂μ = ∫ x : Aˣ, b x * Φ (y * x) ∂.haar := by
    refine (integral_subtype_comap k.measurableSet fun x : Aˣ => b (Ring.inverse y.1 * x) * Φ x).trans ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x h => ?_, ← integral_mul_left_eq_self _ y]
    · simp
    · simpa using Or.inl (zero (y⁻¹ * x) fun m' => h ⟨_, m, _, m', by simp⟩)
  have base := key 1 (mem_of_mem_nhds m)
  simp only [Units.val_one, one_mul] at base
  refine ⟨V * V, this, inferInstance, inferInstance, μ, ⟨by simpa [μ, comap_subtype_coe_apply k.measurableSet] using k.measure_lt_top⟩, κ,
    (contDiff_slices _ t).comp_contDiffAt _ (contDiffAt_ringInverse ℝ 1), fun e => ?_, mem_of_superset m fun y m Φ => (key y m Φ).trans (base _).symm⟩
  rw [show star (κ 1) = κ 1 from ContinuousMap.ext fun _ => Complex.conj_ofReal _, base] at e
  have := s.continuous
  have i : Integrable (fun x : Aˣ => b x * (Ψ x / Ψ 1)) .haar := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.intro compact (by simp +contextual [zero]))
  refine (integral_pos_of_integrable_nonneg_nonzero (x := 1) (by fun_prop) i.re (fun x => ?_) (by simp_all)).ne' ?_
  · by_cases m : x ∈ V
    · simpa using mul_nonneg (r ⟨x, rfl⟩).1 (le_of_lt (pos m))
    · simp [zero x m]
  · rw [integral_re i]; simp only [← mul_div_assoc, integral_div, e]; simp

end Kernel

variable {B X H : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem isCompactOperator_of_finset (T : B →L[ℂ] X →ᵇ ℂ)
    (h : ∀ ε > 0, ∃ t : Finset X, ∀ b, ‖b‖ ≤ 2 → (∀ p ∈ t, ‖T b p‖ ≤ ε) → ‖T b‖ ≤ 2 * ε) : IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap one_pos).2
    ((TotallyBounded.closure (totallyBounded_iff.2 fun ε pos => ?_)).isCompact_of_isClosed isClosed_closure)
  obtain ⟨t, l⟩ := h (ε / 3) (by positivity)
  let e : B →L[ℂ] t → ℂ := .pi fun p => BoundedContinuousFunction.evalCLM ℂ p.1 ∘L T
  obtain ⟨s, sub, fin, c⟩ := Set.exists_subset_image_finite_and.1 (finite_approx_of_totallyBounded
    ((e.lipschitzWith.isBounded_image (isBounded_closedBall (x := 0) (r := 1))).isCompact_closure.totallyBounded.subset subset_closure) (ε / 3) (by positivity))
  refine ⟨_, fin.image T, Set.forall_mem_image.2 fun b m => ?_⟩
  obtain ⟨_, ⟨a, m', rfl⟩, d⟩ := Set.mem_iUnion₂.1 (c ⟨b, m, rfl⟩)
  refine Set.mem_biUnion ⟨a, m', rfl⟩ (mem_ball_iff_norm.2 ?_)
  grw [ContinuousLinearMap.coe_coe, ← map_sub, l _ (by grw [norm_sub_le, mem_closedBall_zero_iff.1 m, mem_closedBall_zero_iff.1 (sub m')]; norm_num)
    fun p m => (norm_le_pi_norm (e (b - a)) ⟨p, m⟩).trans (map_sub e b a ▸ (mem_ball_iff_norm.1 d).le)]
  linarith

theorem exists_eigenvalue [CompleteSpace B] {S : B →L[ℂ] B} (c : IsCompactOperator S) (j : B →L[ℂ] H) (s : ∀ x y, ⟪j (S x), j y⟫_ℂ = ⟪j x, j (S y)⟫_ℂ)
    {x} (n : ⟪j x, j (S x)⟫_ℂ ≠ 0) : ∃ μ ≠ 0, HasEigenvalue S.toLinearMap μ := by
  by_contra! h
  have z : spectralRadius ℂ S = 0 := by
    simp only [spectralRadius, ENNReal.iSup_eq_zero, ENNReal.coe_eq_zero, nnnorm_eq_zero]
    exact fun μ m => by_contra fun n => h μ n ((c.hasEigenvalue_iff_mem_spectrum n).2 ((mem_quasispectrum_iff.1 m).resolve_left n))
  let a (n : ℕ) := ‖j ((S ^ n) x)‖
  have p : 0 < a 0 ∧ 0 < a 1 := by constructor <;> refine norm_pos_iff.2 fun e => n ?_ <;> simp_all
  obtain ⟨r, pos, e⟩ : ∃ r > 0, r * a 0 = a 1 := ⟨_, div_pos p.2 p.1, div_mul_cancel₀ _ p.1.ne'⟩
  have grow (n) : r ^ n * a 0 ≤ a n ∧ r * a n ≤ a (n + 1) := by
    induction n with
    | zero => simp [e]
    | succ n ih =>
    have : a (n + 1) ^ 2 ≤ a n * a (n + 1 + 1) := by
      simp only [a, pow_succ' S, mul_apply_eq_comp]; rw [norm_sq_eq_re_inner (𝕜 := ℂ), s]; exact re_inner_le_norm ..
    have q : 0 < a n := (mul_pos (by positivity) p.1).trans_le ih.1
    exact ⟨by grw [pow_succ', mul_assoc, ih.1, ih.2], le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _ : 0 ≤ a (n + 1))]) q⟩
  obtain ⟨n, l, ne, small⟩ := (((z ▸ spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius S).eventually_le_const
    (ENNReal.ofReal_pos.2 (by positivity : 0 < r * 2⁻¹))).and ((eventually_ne_atTop 0).and
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).mul_const (‖j‖ * ‖x‖)).eventually_lt_const
      ((zero_mul _).trans_lt p.1)))).exists
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity), Real.rpow_natCast] at l
  have : a n ≤ ‖j‖ * ((r * 2⁻¹) ^ n * ‖x‖) := j.le_opNorm_of_le ((S ^ n).le_of_opNorm_le l x)
  rw [mul_pow] at this
  linarith [(grow n).1, mul_lt_mul_of_pos_left small (pow_pos pos n)]

theorem exists_common {ι : Type} (A : ι → Module.End ℂ B) (c : ∀ i j, Commute (A i) (A j)) (E : Submodule ℂ B) [FiniteDimensional ℂ E] (n : E ≠ ⊥)
    (s : ∀ i, ∀ x ∈ E, A i x ∈ E) : ∃ x ∈ E, x ≠ 0 ∧ ∀ i, ∃ μ : ℂ, A i x = μ • x := by
  induction e : Module.finrank ℂ E using Nat.strong_induction_on generalizing E with | _ d ih
  by_cases! h : ∀ i, ∃ μ, E ≤ (A i).eigenspace μ
  · exact (Submodule.exists_mem_ne_zero_of_ne_bot n).imp fun x ⟨m, n⟩ => ⟨m, n, fun i => (h i).imp fun _ l => mem_eigenspace_iff.1 (l m)⟩
  obtain ⟨i, h⟩ := h
  have := Submodule.nontrivial_iff_ne_bot.2 n
  obtain ⟨μ, v⟩ := Module.End.exists_eigenvalue ((A i).restrict (s i))
  obtain ⟨x, v⟩ := v.exists_hasEigenvector
  exact (ih _ (e ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 (h μ))) (E ⊓ (A i).eigenspace μ)
    ((Submodule.ne_bot_iff _).2 ⟨x, ⟨x.2, mem_eigenspace_iff.2 (congrArg Subtype.val v.apply_eq_smul)⟩, by simpa using v.2⟩)
    (fun j x m => ⟨s j x m.1, mapsTo_genEigenspace_of_comm (c i j) μ 1 m.2⟩) rfl).imp fun _ m => ⟨m.1.1, m.2⟩

end Automorphic.Vectors.Spectral
