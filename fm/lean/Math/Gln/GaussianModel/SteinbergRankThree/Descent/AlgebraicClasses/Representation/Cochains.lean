import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.InvariantMean
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Modulus
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergFormLemmas

noncomputable section

namespace SteinbergRankThree.Descent.Representation
open Filter Topology MeasureTheory InnerProductSpace Matrix BoundedContinuousFunction
open scoped MatrixGroups

theorem exists_det_eq {p : ℕ} [Fact p.Prime] {a : ℚ_[p]} (n : a ≠ 0) :
    ∃ k : GL (Fin 3) ℚ_[p], k.1.det = a ∧ ∀ {f : _ → ℂ}, IsHarmonic f → ∀ s, f (s * k) = f s := by
  have p0 : (p : ℚ_[p]) ^ a.valuation ≠ 0 := zpow_ne_zero _ (NeZero.ne _)
  obtain ⟨u, one, e⟩ : ∃ u : ℚ_[p], ‖u‖ = 1 ∧ u * p ^ a.valuation = a := ⟨a / _, by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 p0), Padic.norm_eq_zpow_neg_valuation n, Padic.norm_p_zpow], div_mul_cancel₀ _ p0⟩
  have det : (diagonal ![u, 1, 1]).det = u := by simp [Fin.prod_univ_three]
  let k : GL (Fin 3) ℚ_[p] := .mkOfDetNeZero _ (det.trans_ne (norm_ne_zero_iff.1 (by simp [one])))
  refine ⟨k * rotationAt p ^ a.valuation, ?_, fun h s => ?_⟩
  · rw [← GeneralLinearGroup.val_det_apply, map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val]
    exact congr($det * $det_rotationAt ^ _).trans e
  · rw [← mul_assoc, h.rotation_zpow, h.iwahori]
    refine mem_iwahoriAt.2 ⟨mem_maximalAt.2 ⟨fun i j => ?_, (congrArg _ det).trans one⟩, fun i j l => by simp [k, l.ne]⟩
    fin_cases i <;> fin_cases j <;> simp [k, one]

variable [Datum]

theorem integral_aut (θ : AllPlacesGroup₂ ≃ₜ* AllPlacesGroup₂) (e : Γ ≃ Γ) (h : ∀ γ, θ (Γ.diag γ) = Γ.diag (e γ)) {F : AllPlacesGroup₂ → ℝ} (p : Γ.Periodic F) :
    ∫ x, F (θ x) ∂Γ.prob = ∫ x, F x ∂Γ.prob := by
  have := θ.isHaarMeasure_map volume
  obtain ⟨c, map⟩ : ∃ c : NNReal, volume.map θ = c • volume := ⟨_, Measure.isMulLeftInvariant_eq_smul ..⟩
  have d := Γ.isFundamentalDomain_of (s := θ ⁻¹' Γ.domain) (θ.continuous.measurable Γ.exists_domain.choose_spec.1) fun x => by
    simp only [Set.mem_preimage, map_mul, h]; exact e.existsUnique_congr_right.2 (Γ.exists_domain.choose_spec.2.2 (θ x))
  have k {F : AllPlacesGroup₂ → ℝ} (p : Γ.Periodic F) : ∫ x, F (θ x) ∂Γ.prob = c • ∫ x, F x ∂Γ.prob := by
    rw [Γ.prob, integral_smul_measure, integral_smul_measure, Γ.isFundamentalDomain.setIntegral_eq d,
      ← MeasurableEmbedding.setIntegral_map (f := θ) θ.toHomeomorph.measurableEmbedding, map, Measure.restrict_smul, integral_smul_nnreal_measure, smul_comm]
    rintro ⟨_, γ, rfl⟩ x
    exact (congrArg F ((map_mul θ (Γ.diag γ) x).trans (by rw [h]))).trans (p (e γ) _)
  rw [k p, show c = 1 by simpa [NNReal.smul_def] using (k (F := fun _ => 1) fun _ _ => rfl).symm, one_smul]

theorem integral_mul_Gt {F : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℝ} (left : ∀ δ h s, F (unitAddr δ * h) (unitMat δ * s) = F h s)
    (right : ∀ a ≠ 0, ∃ k : GL (Fin 3) ℚ_[ℓ], k.1.det = a ∧ ∀ h s, F h (s * k) = F h s) {g} (m : g ∈ Gt) :
    ∫ x, F (x.1 * g) x.2 ∂Γ.prob = ∫ x, F x.1 x.2 ∂Γ.prob := by
  obtain ⟨δ, g, rfl⟩ := mem_Gt.1 m
  obtain ⟨k, det, right⟩ := right _ (unitMat δ).det_ne_zero
  let c (t : GL (Fin 3) ℚ_[ℓ]) (s : SL(3, ℚ_[ℓ])) : SL(3, ℚ_[ℓ]) := ⟨(t⁻¹ * s.toGL * t).1, (det_units_conj' ..).trans s.2⟩
  have val (t s) : (c t s).toGL = t⁻¹ * s.toGL * t := Units.ext rfl
  have cont (t) : Continuous (c t) := Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have toGL (γ) : (Γ.toSL γ).toGL = unitMat γ := Units.ext rfl
  have inj := SpecialLinearGroup.toGL_injective (n := Fin 3) (R := ℚ_[ℓ])
  obtain ⟨a, e⟩ : ∃ a : SL(3, ℚ_[ℓ]), a.toGL = (unitMat δ)⁻¹ * k :=
    ⟨⟨((unitMat δ)⁻¹ * k).1, by rw [Units.val_mul, det_mul, det, ← det_mul, Units.inv_mul, det_one]⟩, Units.ext rfl⟩
  clear_value c
  let θ : AllPlacesGroup₂ ≃ₜ* AllPlacesGroup₂ := ⟨(G.conj (unitAddr δ)⁻¹).prodCongr ⟨⟨c (unitMat δ), c (unitMat δ)⁻¹, fun _ => inj (by simp [val, mul_assoc]),
    fun _ => inj (by simp [val, mul_assoc])⟩, fun _ _ => inj (by simp [val, mul_assoc])⟩,
    (G.continuous_conj continuous_const continuous_id).prodMap (cont _), (G.continuous_conj (continuous_const (y := unitAddr δ)) continuous_id).prodMap (cont _)⟩
  have p (a : AllPlacesGroup₂) : Γ.Periodic fun x => F (x * a).1 (x * a).2 := fun γ x => by simp [mul_assoc, toGL, left]
  refine Eq.trans (congrArg _ (funext fun x => ?_)) ((integral_aut θ (MulAut.conjNormal δ⁻¹).toEquiv (fun γ => Prod.ext (Subtype.ext ?_) (inj ?_)) (p (g, a))).trans
    (Γ.Periodic.integral_mul_right (f := fun x => F x.1 x.2) (by simpa using p 1) (g, a)))
  · show _ = F ((unitAddr δ)⁻¹ * x.1 * unitAddr δ * g) (c _ x.2 * a).toGL
    rw [← right, ← left δ⁻¹]; simp [val, e, mul_assoc]
  · show (unitAddr δ)⁻¹ * unitAddr γ * unitAddr δ = unitAddr (δ⁻¹ * γ * δ)
    simp
  · exact (val ..).trans (by simp [toGL])

variable (f : SteinbergForm)

def translates : Addrˣ →ᵇ AllPlacesGroup₂ →ᵇ ℂ :=
  let F (h : Addrˣ) : AllPlacesGroup₂ →ᵇ ℂ := .ofNormedAddCommGroup (fun x => f.φ (x.1 * h) x.2) (by fun_prop) 1 fun _ => f.norm_le ..
  .ofNormedAddCommGroup F (Metric.continuous_iff'.2 fun h ε e => by
    filter_upwards [((continuous_const_mul h⁻¹).tendsto' h 1 (by simp)).eventually (f.uniform _ (half_pos e))] with k near
    exact ((dist_le (half_pos e).le).2 fun x => by simpa [F, dist_eq_norm, mul_assoc] using near (x.1 * h) x.2).trans_lt (half_lt_self e))
    1 fun _ => (norm_le zero_le_one).2 fun _ => f.norm_le ..

@[simp] theorem translates_apply (h x) : translates f h x = f.φ (x.1 * h) x.2 := rfl

@[irreducible] def vector : ℂ →ₗ[ℝ] Addrˣ →ᵇ Lp ℝ 2 Γ.prob :=
  ((toLp 2 Γ.prob ℝ ∘L Complex.reCLM.compLeftContinuousBounded AllPlacesGroup₂).compLeftContinuousBounded Addrˣ).toLinearMap ∘ₗ
    (LinearMap.toSpanSingleton ℂ _ (translates f)).restrictScalars ℝ

theorem vector_apply (c h) : vector f c h = (toLp 2 Γ.prob ℝ ∘L Complex.reCLM.compLeftContinuousBounded AllPlacesGroup₂) (c • translates f h) := by rw [vector]; rfl

theorem coeFn_vector (c h) : vector f c h =ᵐ[Γ.prob] fun x => (c * f.φ (x.1 * h) x.2).re := by rw [vector_apply]; exact coeFn_toLp ..

theorem inner_vector {g} (m : g ∈ Gt) (c c' h h') : ⟪vector f c (g * h), vector f c' (g * h')⟫_ℝ = ⟪vector f c h, vector f c' h'⟫_ℝ := by
  have k (h h') : ⟪vector f c h, vector f c' h'⟫_ℝ = ∫ x, (c' * f.φ (x.1 * h') x.2).re * (c * f.φ (x.1 * h) x.2).re ∂Γ.prob :=
    integral_congr_ae ((coeFn_vector f c' h').mul (coeFn_vector f c h))
  simp only [k, ← mul_assoc]
  exact integral_mul_Gt (F := fun x s => (c' * f.φ (x * h') s).re * (c * f.φ (x * h) s).re) (fun δ x s => by simp only [mul_assoc, f.left])
    (fun a n => (exists_det_eq n).imp fun k ⟨d, e⟩ => ⟨d, fun x s => by simp only [e (f.harmonic _)]⟩) m

theorem sum_vector {ι : Type} [Fintype ι] {c : ι → ℂ} {h : ι → Addrˣ} (z : ∀ x s, ∑ i, c i * f.φ (x * h i) s = 0) : ∑ i, vector f (c i) (h i) = 0 := by
  simp only [vector_apply, ← map_sum]
  rw [show ∑ i, c i • translates f (h i) = 0 by ext; simp [z], map_zero]

structure Occurs (v : Gt → Lp ℝ 2 Γ.prob) : Prop where
  inner_mul (a b g) : ⟪v (a * g), v (b * g)⟫_ℝ = ⟪v a, v b⟫_ℝ
  inner_vector (a g : Gt) (c h) : ⟪v (a * g⁻¹), vector f c (g * h)⟫_ℝ = ⟪v a, vector f c h⟫_ℝ
  mem : v 1 ∈ (Submodule.span ℝ {x | ∃ c h, vector f c h = x}).topologicalClosure

theorem occurs_vector (c) : Occurs f fun g => vector f c g.1⁻¹ where
  inner_mul a b g := by simpa using inner_vector f g⁻¹.2 c c a.1⁻¹ b.1⁻¹
  inner_vector a g d h := by simpa using inner_vector f g.2 c d a.1⁻¹ h
  mem := subset_closure (Submodule.subset_span ⟨_, _, rfl⟩)

end SteinbergRankThree.Descent.Representation
