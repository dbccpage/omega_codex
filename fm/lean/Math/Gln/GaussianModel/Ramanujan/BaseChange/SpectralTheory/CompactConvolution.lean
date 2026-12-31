import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.TestVectors
import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.SquareIntegrable

noncomputable section
namespace RamanujanBound.Change.Spectral
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Bounded Automorphic.Tate Filter Topology
open _root_.MeasureTheory.Measure (haar)
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction Pointwise
variable {n j : ℕ} {E : Type} [Field E] [NumberField E] {φ : GA n E → ℂ} {κ : GA n E → ℝ} {g : GA n E} {w y : L2 n E} {U : Set (GA n E)} {A : Op n E}

def constant (j : ℕ) (φ : GA n E → ℂ) (g : GA n E) : ℂ := ∫ x, φ (unipotent j x * g) ∂box n E

@[simp] theorem detPos_unipotent (x : Fin n → Fin n → Adele E) : detPos (unipotent j x) = 0 := by
  rw [← upper_entries (g := unipotent j x) (fun i k l => by rw [unipotent_apply, ite_eq_right l.ne', ite_eq_right (by omega), add_zero]) (by simp [unipotent_apply]),
    detPos_upper]

variable (n E) in
theorem exists_box : ∃ C, IsCompact C ∧ (box n E).restrict C = box n E :=
  have ⟨r, _, s⟩ := exists_domain_subset E
  ⟨_, isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_cube (r := r),
    Measure.restrict_eq_self_of_ae_mem (ae_mem_domain.mono fun _ h i _ k _ => s (h i k))⟩

theorem mean_conv {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [SFinite μ]
    (i : ∀ f : X → ℝ, Continuous f → Integrable f μ) {f : GA n E → ℂ} (k : Nice f) {F : X → GA n E → ℂ} (c : Continuous F.uncurry) :
    ∫ x, ∫ h, f h * F x h ∂haar ∂μ = ∫ h, f h * ∫ x, F x h ∂μ ∂haar := by
  have d : Continuous (Function.uncurry fun x h => f h * F x h) := (k.1.comp continuous_snd).mul c
  simp only [← integral_const_mul]
  refine integral_integral_swap ((integrable_prod_iff d.aestronglyMeasurable).2 ⟨.of_forall fun x =>
    (d.uncurry_left x).integrable_of_hasCompactSupport k.2.mul_right, i _ (continuousOn_univ.1 ?_)⟩)
  exact continuousOn_integral_of_compact_support k.2 d.norm.continuousOn fun x h _ o => by simp [image_eq_zero_of_notMem_tsupport o]

theorem constant_conv (k : IsKernel κ) (c : Continuous φ) : constant j (conv κ φ) g = conv κ (constant j φ) g := by
  simp only [constant, Bounded.conv, mul_assoc, Complex.real_smul]
  exact mean_conv (fun _ => integrable_box) (nice k) (by fun_prop)

def constantTermKernel (j : ℕ) (κ : GA n E → ℝ) : L2 n E := ∫ x, probe κ (unipotent j x) ∂box n E

theorem inner_constantTermKernel (k : IsKernel κ) (r : Rep w φ) : ⟪constantTermKernel j κ, w⟫_ℂ = constant j (conv κ φ) 1 := by
  rw [← inner_conj_symm, constantTermKernel, ← integral_inner (integrable_box ((continuous_testVector k).comp' continuous_unipotent)), ← integral_conj]
  simp only [inner_conj_symm, inner_probe_eq_conv k r, constant, mul_one]

theorem mem_orthogonal_span {s : Set (L2 n E)} : w ∈ (Submodule.span ℂ s)ᗮ ↔ ∀ y ∈ s, ⟪y, w⟫_ℂ = 0 := by
  rw [← Submodule.span_singleton_le_iff_mem, ← Submodule.isOrtho_iff_le, Submodule.isOrtho_comm, Submodule.isOrtho_span]; simp

variable (n E) in
def cusp : Submodule ℂ (L2 n E) := (Submodule.span ℂ {y | ∃ j κ, 0 < j ∧ j < n ∧ IsKernel κ ∧ constantTermKernel j κ = y})ᗮ

theorem isClosed_cusp : IsClosed (cusp n E : Set (L2 n E)) := Submodule.isClosed_orthogonal _

instance : CompleteSpace (cusp n E) := isClosed_cusp.completeSpace_coe

theorem Rep.mem_cusp (r : Rep w φ) : w ∈ cusp n E ↔ ∀ j κ, 0 < j → j < n → IsKernel κ → constant j (conv κ φ) 1 = 0 :=
  mem_orthogonal_span.trans ⟨fun h j κ p q k => (inner_constantTermKernel k r).symm.trans (h _ ⟨j, κ, p, q, k, rfl⟩),
    fun h _ ⟨j, κ, p, q, k, e⟩ => e ▸ (inner_constantTermKernel k r).trans (h j κ p q k)⟩

theorem Rep.isCuspidal (r : Rep w φ) (m : w ∈ cusp n E) (c : Continuous φ) (left : ∀ γ g, φ (global γ * g) = φ g) : IsCuspidal φ := by
  refine (isCuspidal_iff c left).2 fun j p q => congrFun (f := constant j φ) (g := 0) ?_
  have d : Continuous (constant j φ) := by
    unfold constant
    obtain ⟨C, cpt, e⟩ := exists_box n E
    exact e ▸ continuous_parametric_integral_of_continuous (by fun_prop) cpt
  refine (d.ae_eq_iff_eq haar continuous_zero).1 ?_
  rw [← Measure.restrict_univ (μ := haar)]
  exact ae_zero_of_forall_integral_smul_eq_zero d.locallyIntegrable isClopen_univ fun κ a b _ => by
    simpa only [constant_conv ⟨a, b⟩ c, Bounded.conv, one_mul] using r.mem_cusp.1 m j κ p q ⟨a, b⟩

structure Stable (U : Set (GA n E)) (M : Submodule ℂ (L2 n E)) : Prop where
  right : ∀ g, g ∈ U ∨ g⁻¹ ∈ U → ∀ w ∈ M, right g w ∈ M
  weight (χ) : ∀ w ∈ M, weight χ w ∈ M

structure Central (U : Set (GA n E)) (A : Op n E) : Prop where
  right : ∀ g ∈ U, Commute A (right g) ∧ Commute A (right g⁻¹)
  weight (χ) : Commute A (weight χ)

theorem Stable.central {M : Submodule ℂ (L2 n E)} [M.HasOrthogonalProjection] (s : Stable U M) : Central U M.starProjection :=
  have (g) (m : g ∈ U ∨ g⁻¹ ∈ U) := (commute_projection (s.1 g m) (unitary_right g ▸ s.1 _ (by simpa using m.symm))).symm
  ⟨fun g m => ⟨this g (.inl m), this _ (by simp [m])⟩, fun χ => (commute_projection (s.2 χ) (by rw [star_weight]; exact s.2 χ)).symm⟩

protected theorem Central.star (c : Central U A) : Central U (star A) :=
  ⟨fun g m => by simpa only [unitary_right _, inv_inv] using And.intro (c.1 g m).2.star_star (c.1 g m).1.star_star,
    fun χ => by simpa only [star_weight] using (c.2 χ).star_star⟩

theorem stable_cusp : Stable U (cusp n E) := by
  refine ⟨fun g _ w m => ((rep w).right g).mem_cusp.2 fun j κ p q k => .trans ?_ ((rep w).mem_cusp.1 m j _ p q (kernel_right k g⁻¹)),
    fun χ w m => ((rep w).weight χ).mem_cusp.2 fun j κ p q k => .trans ?_ ((rep w).mem_cusp.1 m j _ p q (kernel_mul k (χ.continuous.comp continuous_detPos)))⟩
  · refine integral_congr_ae (.of_forall fun x => .trans ?_ (integral_mul_right_eq_self _ g))
    simp [Bounded.conv, mul_assoc]
  · simp [constant, Bounded.conv, mul_assoc, mul_left_comm]

variable (n E) in
theorem exists_exponent : ∃ s, ∀ w : L2 n E, MeanGrows s (fn w) := by
  let Bound (C : Set (GA n E)) (g : GA n E) (c : ℝ≥0) := ∀ w φ, Rep w φ → ∫⁻ h in C, ‖φ (g * h)‖ₑ ∂haar ≤ c * ‖w‖ₑ
  have iso (x : GA n E) (w) : ‖right x w‖ₑ = ‖w‖ₑ := enorm_eq_iff_norm_eq.2 norm_right
  obtain ⟨B, b, nhd⟩ := exists_compact_mem_nhds (1 : GA n E)
  have cover {C} (c : IsCompact C) : ∃ N : ℝ≥0, 1 ≤ N ∧ ∀ g c, Bound B g c → Bound C g (N * c) := by
    obtain ⟨s, -, l⟩ := c.elim_nhds_subcover (fun x => (· * x⁻¹) ⁻¹' B) fun x _ => (continuous_mul_const _).tendsto' _ _ (mul_inv_cancel x) nhd
    refine ⟨s.card + 1, by simp, fun g c h w φ r => ?_⟩
    have (x : GA n E) : ∫⁻ h in (· * x⁻¹) ⁻¹' B, ‖φ (g * h)‖ₑ ∂haar ≤ c * ‖w‖ₑ := by
      simpa [iso, ← (measurePreserving_mul_right haar x⁻¹).setLIntegral_comp_preimage_emb (measurableEmbedding_mulRight _) _ B, mul_assoc] using h _ _ (r.right x)
    grw [lintegral_mono_set l, ← Finset.set_biUnion_coe, Set.biUnion_eq_iUnion, lintegral_iUnion_le, ENNReal.tsum_le_tsum fun x => this _]
    simp [mul_assoc, add_mul]
  obtain ⟨N, one, step⟩ := cover (((isCompact_closedBall 0 1).image continuous_torus).mul b)
  obtain ⟨c, base⟩ := exists_local_bound b
  have pow (u : Fin n → ℝ) (l : ‖u‖ ≤ 1) (k : ℕ) : Bound B (torus E ((k : ℝ) • u)) (N ^ k * c) := by
    induction k with
    | zero => exact fun w φ r => by simpa using (lintegral_congr_ae (ae_restrict_of_ae (r.mono fun _ => congrArg enorm))).ge.trans (base w)
    | succ k ih =>
      intro w φ r
      grw [pow_succ', mul_assoc, ← step _ _ ih w φ r, Nat.cast_succ, add_smul, one_smul, torus_add,
        ← (measurePreserving_mul_left haar (torus E u)).setLIntegral_comp_preimage_emb (measurableEmbedding_mulLeft _) _ (_ * B)]
      simp only [mul_assoc]
      exact lintegral_mono_set fun h => Set.mul_mem_mul ⟨u, by simpa, rfl⟩
  refine ⟨Real.log N, fun w C cpt => ?_⟩
  obtain ⟨M, -, big⟩ := cover cpt
  refine ⟨M * N * c * ‖w‖, by positivity, fun t => ?_⟩
  obtain ⟨z, u, l, e⟩ := exists_shift E t
  have := big _ _ (pow (((⌊spread t⌋₊ + 1 : ℕ) : ℝ)⁻¹ • u) (by
    rw [norm_smul, norm_inv, Real.norm_natCast]; exact inv_mul_le_one_of_le₀ (l.trans (Nat.lt_succ_floor _).le) (Nat.cast_nonneg _)) (⌊spread t⌋₊ + 1))
      _ _ ((rep w).right (.scalar _ z))
  rw [smul_inv_smul₀ (by positivity), iso] at this
  simp only [← Matrix.GeneralLinearGroup.scalar_commute, ← mul_assoc _ (torus E u), ← e] at this
  refine this.trans (ENNReal.ofReal_coe_nnreal.ge.trans (ENNReal.ofReal_le_ofReal (p := M * (N ^ _ * c) * ‖w‖) ?_))
  replace one : (1 : ℝ) ≤ N := one
  rw [← Real.rpow_def_of_pos (by positivity)]
  grw [← Real.rpow_le_rpow_of_exponent_le one (Nat.floor_le spread_nonneg), Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem conv_global (γ g) : conv κ (fn w) (global γ * g) = conv κ (fn w) g := by simp only [Bounded.conv, mul_assoc, fn_global]

variable (n E) in
theorem exists_bounded : ∃ m : ℕ, ∀ κ, IsKernel κ → IsLip κ → ∀ w ∈ cusp n E, ∃ C, ∀ g, ‖conv κ (fn ((smooth κ ^ m) w)) g‖ ≤ C := by
  obtain ⟨s, G⟩ := exists_exponent n E
  obtain ⟨m, l⟩ := exists_nat_ge (s * n)
  refine ⟨m, fun κ k lip w o => ?_⟩
  obtain ⟨s, G, z⟩ : ∃ s, Grows s (conv κ (fn ((smooth κ ^ m) w))) ∧ ∀ t : Fin n → ℝ, s * spread t ≤ 0 := by
    obtain two | two := lt_or_ge n 2
    · exact ⟨s, (G _).conv k, fun t => by rw [← spread_nonneg.antisymm (spread_le le_rfl fun i j => by simp [show i = j by omega]), mul_zero]⟩
    refine ⟨s - m * (n : ℝ)⁻¹, ?_, fun t => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((le_mul_inv_iff₀ (by positivity)).2 l)) spread_nonneg⟩
    clear l
    induction m with
    | zero => simpa using (G w).conv k
    | succ m ih =>
      have r := rep_smooth k (rep ((smooth κ ^ m) w))
      have c := k.continuous_conv (locallyIntegrable_fn ((smooth κ ^ m) w))
      have comm := (commute_smooth k fun h _ => ((stable_cusp (U := .univ)).central.1 h trivial).1).symm
      rw [pow_succ', mul_apply_eq_comp, conv_congr r, Nat.cast_succ, add_one_mul, ← sub_sub]
      exact ih.conv two c conv_global (r.isCuspidal (mem_of_commute comm (mem_of_commute (comm.pow_left m) o)) c conv_global) k lip
  obtain ⟨C, cpt, red⟩ := reduction n E
  obtain ⟨A, a⟩ := G C cpt
  refine ⟨|A|, fun g => ?_⟩
  obtain ⟨γ, t, anti, c, m, rfl⟩ := red g
  rw [mul_assoc, conv_global]
  exact (a t anti c m).trans ((mul_le_mul (le_abs_self A) (Real.exp_le_one_iff.2 (z t)) (Real.exp_nonneg _) (abs_nonneg A)).trans_eq (mul_one _))

theorem exists_weight_ne (ne : y ≠ 0) : ∃ T, weight (tentFunction₈ T) y ≠ 0 := by
  contrapose! ne
  refine Rep.ext ?_ rep_zero
  filter_upwards [ae_all_iff.2 fun T : ℕ => (rep y).weight (tentFunction₈ T), rep_zero] with g a b
  obtain ⟨T, l⟩ := exists_nat_gt |detPos g|
  simpa [ne, b, tent_ne_zero_iff.2 l] using a T

theorem exists_compact (u : U ∈ 𝓝 1) (o : y ∈ cusp n E) (ne : y ≠ 0) : ∃ C : Op n E, IsCompactOperator C ∧ star C y ≠ 0 ∧
    (∀ w, ∃ φ : GA n E →ᵇ ℂ, Rep (C w) φ) ∧ ∀ A, Central U A → Commute A (cusp n E).starProjection → Commute A C := by
  obtain ⟨T, ne⟩ := exists_weight_ne ne
  obtain ⟨m, bounded⟩ := exists_bounded n E
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt (norm_pos_iff.2 ne) (m + 1 : ℕ)
  obtain ⟨V, v, near⟩ := exists_near (weight (tentFunction₈ T) y) p
  obtain ⟨κ, b, lip⟩ := exists_lip (inter_mem u v)
  replace near := (near κ ⟨b.1, b.2, b.3, fun g e => (b.mem g e).2⟩ _).trans_lt l
  obtain ⟨L, cont, e⟩ : ∃ L : GA n E → L2 n E →L[ℂ] ℂ, Continuous L ∧ ∀ g w, L g w = conv κ (fn ((smooth κ ^ m) ((cusp n E).starProjection w))) g :=
    ⟨fun g => innerSL ℂ (probe κ g) ∘L (smooth κ ^ m * (cusp n E).starProjection),
      ((innerSL ℂ).continuous.comp (continuous_testVector b.1)).clm_comp continuous_const, fun g w => inner_probe_eq_conv b.1 (rep _)⟩
  obtain ⟨c, le⟩ := banach_steinhaus (g := L) fun w => by simpa only [e] using bounded κ b.1 lip _ (Submodule.starProjection_apply_mem _ w)
  let C := weight (tentFunction₈ T) * smooth κ ^ (m + 1) * (cusp n E).starProjection
  let k (g) := tentFunction₈ T (detPos g) • L g
  have r (w) : Rep (C w) (k · w) := by simpa [k, C, e, pow_succ'] using (rep_smooth b.1 (rep _)).weight (tentFunction₈ T)
  replace cont : Continuous k := ((tentFunction₈ T).continuous.comp continuous_detPos).smul cont
  replace le (g) : ‖k g‖ ≤ ‖tentFunction₈ T‖ * c := by grw [norm_smul, (tentFunction₈ T).norm_coe_le_norm, le]
  refine ⟨C, compact_of_kernel (H := L2 n E) (A := C) (memLp_two_of_support_subset_slab (T := T) cont.aestronglyMeasurable le fun g z => (tent_ne_zero_iff.1 fun e : tentFunction₈ T (detPos g) = 0 => z (by ext; simp [k, e])).le)
    fun w => (r w).ae, fun z => ?_, fun w => ⟨.ofNormedAddCommGroup _ (cont.clm_apply continuous_const) _ fun g => (k g).le_of_opNorm_le (le g) w, r w⟩,
    fun A a c => ((a.2 _).mul_right ((commute_smooth b.1 fun h z => (a.1 h (b.mem h z).1).1).pow_right _)).mul_right c⟩
  have := inner_star (A := C) (y := y) (w := weight (tentFunction₈ T) y)
  rw [z, inner_zero_left, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.2 ((stable_cusp (U := U)).2 _ y o), mul_apply_eq_comp, ← inner_star,
    star_weight] at this
  have q := norm_sub_sq (𝕜 := ℂ) (weight (tentFunction₈ T) y) ((smooth κ ^ (m + 1)) (weight (tentFunction₈ T) y))
  rw [← this, map_zero, norm_sub_rev] at q
  linarith [pow_lt_pow_left₀ near (norm_nonneg _) two_ne_zero, sq_nonneg ‖(smooth κ ^ (m + 1)) (weight (tentFunction₈ T) y)‖]

theorem exists_finite {M : Submodule ℂ (L2 n E)} (u : U ∈ 𝓝 1) (closed : IsClosed (M : Set (L2 n E))) (s : Stable U M) (l : M ≤ cusp n E) (ne : y ∉ Mᗮ) :
    ∃ V : Submodule ℂ (L2 n E), FiniteDimensional ℂ V ∧ (∃ w ∈ V ⊓ M, ⟪y, w⟫_ℂ ≠ 0) ∧ (∀ w ∈ V, ∃ φ : GA n E →ᵇ ℂ, Rep w φ) ∧
      ∀ A, Central U A → Commute A (cusp n E).starProjection → ∀ w ∈ V, A w ∈ V := by
  have := closed.completeSpace_coe
  obtain ⟨C, c, ne, r, comm⟩ := exists_compact u (l (M.starProjection_apply_mem y)) (mt M.starProjection_apply_eq_zero_iff.1 ne)
  replace c : IsCompactOperator (C * star C) := c.comp_clm (star C)
  have sym := (IsSelfAdjoint.mul_star_self C).isSymmetric
  obtain ⟨μ, w, e, z⟩ : ∃ μ w, (C * star C) w = (μ : ℂ) • w ∧ ⟪M.starProjection y, (C * star C) w⟫_ℂ ≠ 0 := by
    contrapose! ne
    have : (C * star C) (M.starProjection y) = 0 := (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot c sym).le <| by
      simp only [← Submodule.iInf_orthogonal, Submodule.mem_iInf, Submodule.mem_orthogonal', Module.End.mem_eigenspace_iff]
      exact fun μ w e => (sym _ _).trans (ne μ w e)
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_star, ← mul_apply_eq_comp, this, inner_zero_right]
  rw [e, inner_smul_right, mul_ne_zero_iff, M.inner_starProjection_left_eq_right] at z
  have keep (A) (a : Central U A) (b : Commute A (cusp n E).starProjection) (w) (m : w ∈ Module.End.eigenspace (C * star C).1 μ) :
      A w ∈ Module.End.eigenspace (C * star C).1 μ := by
    have := (comm A a b).mul_right (comm _ a.star (by simpa only [(isSelfAdjoint_starProjection _).star_eq] using b.star_star)).star_right
    rw [Module.End.mem_eigenspace_iff] at m ⊢
    exact congr($this w).symm.trans (congr(A $m).trans (map_smul ..))
  exact ⟨_, ContinuousLinearMap.finite_dimensional_eigenspace c μ z.1, ⟨_, ⟨keep _ s.central (commute_projection (fun w _ => l (M.starProjection_apply_mem w))
    fun w _ => by rw [isSelfAdjoint_starProjection M]; exact l (M.starProjection_apply_mem w)) w (Module.End.mem_eigenspace_iff.2 e),
    M.starProjection_apply_mem w⟩, z.2⟩, fun w m => by
      have : C (star C w) = μ • w := Module.End.mem_eigenspace_iff.1 m
      simpa [this, z.1] using r (μ⁻¹ • star C w), keep⟩

end RamanujanBound.Change.Spectral
