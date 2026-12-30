import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.CompleteReducibility

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Set InnerProductSpace ComplexConjugate
variable {Z : Flow}

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (L : Z.ker →* H →ₗ[ℂ] H)
  (u : ∀ g x y, ⟪L g⁻¹ x, y⟫_ℂ = ⟪x, L g y⟫_ℂ) (c : ∀ v, Continuous (L · v))
include u c

private theorem map_eq_one_of_forall_unitaryRep [FiniteDimensional ℂ H] {a : Z.ker} (h : ∀ σ : URep Z, σ.hom a = 1) : L a = 1 := by
  let e := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ H)
  have k : Continuous fun g => e (L g) := continuous_matrix fun i j => by
    simpa only [e, LinearMap.toMatrixOrthonormal_apply_apply] using continuous_const.inner (c _)
  clear_value e
  simpa using h (.ofKer ⟨⟨⟨fun g => e (L g), by simp⟩, by simp⟩, k⟩ fun g => by
    change star (e (L g)) * e (L g) = 1
    rw [← map_star, show star (L g) = L g⁻¹ from ((LinearMap.eq_adjoint_iff ..).2 (u g)).symm, ← map_mul, ← map_mul]; simp)

theorem eq_zero_of_orthogonal [CompleteSpace H] {v : H}
    (h : ∀ W : Submodule ℂ H, FiniteDimensional ℂ W → (∀ g, ∀ w ∈ W, L g w ∈ W) → v ∈ Wᗮ) : v = 0 := by
  have i : Integrable (fun g => rankOne ℂ (L g v) (L g v)) (haar Z) := integrable_haar <|
    Continuous.clm_apply (f := fun g => ContinuousLinearMap.smulRightL ℂ H H (innerSL ℂ (L g v)))
      ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp ((innerSL ℂ).continuous.comp (c v))) (c v)
  let T : H →L[ℂ] H := ∫ g, rankOne ℂ (L g v) (L g v) ∂haar Z
  have eq (x y) : ⟪x, T y⟫_ℂ = ∫ g, ⟪x, L g v⟫_ℂ * ⟪L g v, y⟫_ℂ ∂haar Z := by
    rw [ContinuousLinearMap.integral_apply i, ← integral_inner (i.apply_continuousLinearMap y)]
    simp only [inner_right_rankOne_apply]
  have k : IsCompactOperator T := ((compactOperator (.id ℂ) H H).restrictScalars ℝ).convex.integral_mem isClosed_setOfPred_isCompactOperator
    (.of_forall fun g => (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (L g v))).clm_comp (.toSpanSingleton ℂ (L g v))) i
  clear_value T
  have s (x y) : ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by rw [← inner_conj_symm, eq, eq, ← integral_conj]; simp [mul_comm]
  have comm (g y) : T (L g y) = L g (T y) := ext_inner_left ℂ fun x => by
    rw [← u, eq, eq, ← integral_mul_left_eq_self _ g]
    congr with k
    rw [← u g _ y, u g x]; simp [← Module.End.mul_apply, ← map_mul]
  have : T v ∈ (⨆ μ, Module.End.eigenspace (T : Module.End ℂ H) μ)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro μ y m
    rw [← s, show T y = μ • y by simpa using m, inner_smul_left]
    rcases eq_or_ne μ 0 with rfl | n
    · simp
    rw [h _ (ContinuousLinearMap.finite_dimensional_eigenspace k μ n) (by simp +contextual [comm]) y m, mul_zero]
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot k s, Submodule.mem_bot] at this
  have e := eq v v
  simp only [this, inner_zero_right, ← inner_conj_symm (L _ v) v, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] at e
  by_contra n
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := haar Z) (f := fun g => ‖⟪v, L g v⟫_ℂ‖ ^ 2) (x := 1)
    ((continuous_const.inner (c v)).norm.pow 2) (.of_compactSpace _) (fun _ => sq_nonneg _) (by simpa)).ne (mod_cast e)

end

theorem eq_one_of_forall_unitaryRep {a : Z.ker} (h : ∀ σ : URep Z, σ.hom a = 1) : a = 1 := by
  let l (g : Z.ker) := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (measurePreserving_mul_left (haar Z) g⁻¹)
  have act (g f) : l g f = DomMulAct.mk g⁻¹ • f := rfl
  let L : Z.ker →* Lp ℂ 2 (haar Z) →ₗ[ℂ] Lp ℂ 2 (haar Z) := ⟨⟨fun g => (l g).toLinearMap, LinearMap.ext fun f => by simp [act]⟩,
    fun g h => LinearMap.ext fun f => by simpa [act] using (smul_smul (DomMulAct.mk g)⁻¹ (DomMulAct.mk h)⁻¹ f).symm⟩
  have u (g x y) : ⟪L g⁻¹ x, y⟫_ℂ = ⟪x, L g y⟫_ℂ := by rw [← (l g).inner_map_map]; simp [L, act]
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have c (v) : Continuous (L · v) := (DomMulAct.continuous_mk.comp (continuous_inv (G := Z.ker))).smul (continuous_const (y := v))
  have key (v) : L a⁻¹ v = v := sub_eq_zero.1 <| eq_zero_of_orthogonal L u c fun W _ inv => (W.mem_orthogonal' _).2 fun w m => by
    have := map_eq_one_of_forall_unitaryRep (H := W) (Representation.subrepresentation L W inv) (fun g x y => u g x y) (fun w => (c w).subtype_mk _) h
    rw [inner_sub_left, u, show L a w = w from congr(($this ⟨w, m⟩).1), sub_self]
  let f : C(Z.ker, ℂ) := ⟨fun g => (dist g 1 : ℝ), by fun_prop⟩
  have : f.comp (.mulLeft a⁻¹⁻¹) = f := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (haar Z) (key (f.toLp 2 _ ℂ))
  simpa [f] using congr($this 1)

theorem polys.separates {g h : Z.ker} (n : g ≠ h) : ∃ p ∈ polys Z, p g ≠ p h := by
  contrapose! n
  refine mul_inv_eq_one.1 (eq_one_of_forall_unitaryRep fun σ => ?_)
  simp [show σ.hom g = σ.hom h from Matrix.ext fun i j => n _ (σ.entry_mem i j)]

theorem polys.dense {f : Z.ker → ℂ} (c : Continuous f) {ε : ℝ} (pos : 0 < ε) : ∃ p ∈ polys Z, ∀ g : Z.ker, ‖f g - p g‖ ≤ ε := by
  let F : C(Z.ker, ℂ) →⋆ₐ[ℂ] Z → ℂ := ⟨⟨⟨⟨⟨fun f z => f (toKer Z z), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩
  have := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints ((polys Z).comap F) fun g h n => by
    obtain ⟨p, m, n⟩ := polys.separates n
    refine ⟨_, ⟨⟨fun g => p g, (polys.continuous m).comp continuous_subtype_val⟩, ?_, rfl⟩, n⟩
    change (fun z => p (Z.real _ * z)) ∈ polys Z
    simpa only [polys.real_mul m]
  obtain ⟨p, m, l⟩ := Metric.mem_closure_iff.1 (this.ge (StarSubalgebra.mem_top (x := ⟨f, c⟩))) ε pos
  exact ⟨fun z => p (toKer Z z), m, fun g => by simpa [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist g).trans l.le⟩

theorem polys.mean_conj {p : Z → ℂ} (m : p ∈ polys Z) : (fun z => ∫ g, p (g * z * (g : Z)⁻¹) ∂haar Z) ∈ Submodule.span ℂ (Irr Z) := by
  refine And.right (a := Continuous p) ?_
  replace m := polys.mem_span m
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨σ, h, i, j, rfl⟩ := m
    refine ⟨by fun_prop, ?_⟩
    convert Submodule.smul_mem _ ((1 : Matrix _ _ ℂ) i j / σ.dim) (Submodule.subset_span (s := Irr Z) ⟨σ, h, rfl⟩) using 1
    ext z
    simp only [map_mul]
    exact congr($(h.average (σ.hom z)) i j).trans (by simp [URep.char]; ring)
  | zero => exact ⟨continuous_const, by simp [← Pi.zero_def]⟩
  | add p q _ _ h k =>
    refine ⟨h.1.add k.1, ?_⟩
    convert add_mem h.2 k.2 using 1
    exact funext fun z => integral_add (integrable_haar (h.1.comp (by fun_prop))) (integrable_haar (k.1.comp (by fun_prop)))
  | smul a p _ h => exact ⟨h.1.const_smul a, by simpa [integral_const_mul, Pi.smul_def] using Submodule.smul_mem _ a h.2⟩

theorem Irr.dense {f : Z.ker → ℂ} (c : Continuous f) (comm : ∀ x y, f (x * y) = f (y * x)) {ε : ℝ} (pos : 0 < ε) :
    ∃ p ∈ Submodule.span ℂ (Irr Z), ∀ g : Z.ker, ‖f g - p g‖ ≤ ε := by
  obtain ⟨p, m, h⟩ := polys.dense c pos
  refine ⟨_, polys.mean_conj m, fun x => ?_⟩
  have k := polys.continuous m
  have := norm_integral_le_of_norm_le_const (μ := haar Z) (.of_forall fun g => h (g * x * g⁻¹))
  rw [integral_sub (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop))] at this
  simpa [comm _ _⁻¹] using this

variable (Z) in
theorem Irr.countable : (Irr Z).Countable := by
  let f (χ : Irr Z) : Lp ℂ 2 (haar Z) := ContinuousMap.toLp 2 _ ℂ ⟨fun g => χ.1 g, (Irr.continuous χ.2).comp continuous_subtype_val⟩
  have e (χ ψ) : ⟪f ψ, f χ⟫_ℂ = _ := (ContinuousMap.inner_toLp ..).trans (Irr.orthonormal χ.2 ψ.2)
  clear_value f
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  refine Pairwise.countable_of_isOpen_disjoint (s := fun χ => Metric.ball (f χ) (1 / 2)) (fun χ ψ n => Metric.ball_disjoint_ball ?_)
    (fun _ => Metric.isOpen_ball) (by simp)
  rw [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_sub_self]
  norm_num [e, Subtype.val_inj, n, n.symm, -inner_self_eq_norm_sq_to_K]

end GaussianFoundations.Zeros
