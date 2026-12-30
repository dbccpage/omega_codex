import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Density

noncomputable section
namespace QuaternionForms.Supplement
open Set Function Filter Topology MeasureTheory Quaternion
open scoped ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {Z Z' : Shape D} {σ : D} {a b a' b' : ℍ}

theorem density_pow (n : a ≠ 0) {p : S3} (e : b * (Z.u σ)⁻¹ = a * p.1) (θ : D) (k : ℕ) :
    Z.density a b (θ ^ k * σ) = (‖a‖ₑ ^ 2)⁻¹ * newton Z.H 1 (Real.exp (-pos θ / 2) ^ k • (p * (Z.rot θ)⁻¹ ^ k).1) := by
  rw [← Z.density_move_right, e, ((rep_u Z θ).pow k).density, ← newton_mul_left _ _ _ _ n, ← inv_pow, Z.u_inv]
  simp [smul_pow, mul_assoc]

theorem exists_unit' (h : ‖a‖ = ‖b‖) : ∃ g : S3, b = a * g.1 := by
  obtain ⟨g, e⟩ := exists_unit (a := a⁻¹) (b := b⁻¹) (by simp [h])
  exact ⟨g⁻¹, by simpa using congrArg (·⁻¹) e⟩

theorem density_eq (n : a ≠ 0) (ha : ‖a‖ = ‖a'‖) (hb : ‖b‖ = ‖b'‖)
    (e : (Z.measure a b).restrict (unequal D a b) = (Z'.measure a' b').restrict (unequal D a b)) : Z.density a b = Z'.density a' b' := by
  have o := isOpen_unequal (D := D) a b
  rw [Shape.measure, Shape.measure, restrict_withDensity o.measurableSet, restrict_withDensity o.measurableSet,
    withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)] at e
  replace e := Measure.eqOn_open_of_ae_eq e o (by fun_prop) (by fun_prop)
  ext σ
  by_cases m : σ ∈ unequal D a b
  · exact e m
  have n' : a' ≠ 0 := norm_ne_zero_iff.1 (ha ▸ norm_ne_zero_iff.2 n)
  have ea : ‖a'‖ₑ = ‖a‖ₑ := by simp only [← ofReal_norm, ha]
  obtain ⟨θ, t⟩ := Scaled.exists_pos (D := D)
  obtain ⟨p, f⟩ := exists_unit' (not_not.1 (mt Z.mem_unequal.2 m))
  obtain ⟨p', f'⟩ := exists_unit' (not_not.1 (mt Z'.mem_unequal.2 (unequal_congr (D := D) ha hb ▸ m)))
  rw [← one_mul σ, ← pow_zero θ, density_pow n f, density_pow n' f', ea]
  simp only [pow_zero, mul_one]
  refine congrArg _ (newton_eq_of_spinCoeff_eq (spinCoeff_eq_of_newton_eq (q := (Z.rot θ)⁻¹) (q' := (Z'.rot θ)⁻¹) (Real.exp_pos (-pos θ / 2))
    (Real.exp_lt_one_iff.2 (by linarith)) ?_) 1)
  filter_upwards [eventually_ne_atTop 0] with k z
  have : θ ^ k * σ ∈ unequal D a b := fun h => by
    rw [← not_not.1 m, exponent_mul₂, mul_assoc, mul_eq_right₀ (by simp [n]), discExp_eq_one_iff_pos_eq_zero] at h
    simp [z, t.ne'] at h
  have := e this
  rwa [density_pow n f, density_pow n' f', ea, ENNReal.mul_right_inj (by simp) (by simp [n])] at this

theorem norm_eq_of_enorm (h : (‖a‖ₑ ^ 2)⁻¹ = (‖b‖ₑ ^ 2)⁻¹) : ‖a‖ = ‖b‖ := by simpa using congrArg ENNReal.toReal h

theorem ratio_eq (r : Z.Rigid) (n : a ≠ 0) (ha : ‖a‖ = ‖a'‖) (hb : ‖b‖ = ‖b'‖) (e : Z.density a b = Z.density a' b') : b' = a' * a⁻¹ * b := by
  obtain ⟨g, rfl⟩ := exists_unit ha
  rw [mul_inv_cancel_right₀ n, ← sub_eq_zero]
  let L : ℍ →ₗ[ℝ] ℝ := innerₗ ℍ (b' - g.1 * b) ∘ₗ .mulLeft ℝ (g.1 * a)
  have : L = 0 := LinearMap.ext_on r.span <| by
    rintro _ ⟨q, m, rfl⟩
    obtain ⟨σ, z, m⟩ := Z.mem_image.1 m
    have p : Rep Z σ q.1 := ⟨q, m, by simp [mem_inertia.1 z]⟩
    have h := congrFun e σ
    rw [p.density, p.density, newton_mul_inv (Z.mem_normalizer m), newton_mul_inv (Z.mem_normalizer m), ← newton_rotate _ _ _ g, ← mul_assoc,
      r.bot, newton_bot, newton_bot] at h
    replace h := congrArg (· ^ 2) (norm_eq_of_enorm h)
    simp only [norm_sub_sq_real, norm_mul, norm_eq_of_mem_sphere, one_mul, hb] at h
    change inner ℝ (b' - g.1 * b) (g.1 * a * q.1) = 0
    rw [real_inner_comm, inner_sub_right]; linarith
  have h : inner ℝ (b' - g.1 * b) (g.1 * a * ((g.1 * a)⁻¹ * (b' - g.1 * b))) = 0 := LinearMap.congr_fun this _
  rwa [mul_inv_cancel_left₀ (mul_ne_zero (ne_zero_of_mem_unit_sphere g) n), inner_self_eq_zero] at h

theorem exists_conj {G : Type} [Group G] (f f' : G →* S3) (e : ∀ σ, (f σ).1.re = (f' σ).1.re) : ∃ g, ∀ σ, f' σ = g * f σ * g⁻¹ := by
  let K := (f.prod f').range.topologicalClosure
  have : CompactSpace K := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  have : BorelSpace K := inferInstanceAs (BorelSpace (K : Set (S3 × S3)))
  let μ : Measure K := .haarMeasure ⊤
  have re (k : K) : k.1.1.1.re = k.1.2.1.re := closure_minimal (t := {k : S3 × S3 | k.1.1.re = k.2.1.re}) (by rintro _ ⟨σ, rfl⟩; exact e σ)
    (isClosed_eq (continuous_re.comp (by fun_prop)) (continuous_re.comp (by fun_prop))) k.2
  have int {V : Type} [NormedAddCommGroup V] {φ : K → V} (c : Continuous φ) : Integrable φ μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have c (w : ℍ) : Continuous fun k : K => k.1.2.1 * w * star k.1.1.1 := by fun_prop
  obtain ⟨w, n⟩ : ∃ w, ∫ k, k.1.2.1 * w * star k.1.1.1 ∂μ ≠ 0 := by
    by_contra! z
    let B : Fin 4 → ℍ := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
    have t (p q : ℍ) : ∑ i, inner ℝ (B i) (p * B i * star q) = 4 * (p.re * q.re) := by
      simp only [Quaternion.inner_def, Fin.sum_univ_four, re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]
      simp [B]; ring
    have h : ∫ k, ∑ i, inner ℝ (B i) (k.1.2.1 * B i * star k.1.1.1) ∂μ = 0 := by
      rw [integral_finsetSum _ fun i _ => int (continuous_const.inner (c _))]
      exact Finset.sum_eq_zero fun i _ => by rw [integral_inner (int (c _)), z, inner_zero_right]
    simp only [t, re] at h
    have d : Continuous fun k : K => k.1.2.1.re := continuous_re.comp (by fun_prop)
    exact ((continuous_const.mul (d.mul d)).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1) (.of_compactSpace _)
      (fun _ => mul_nonneg zero_le_four (mul_self_nonneg _)) (by simp)).ne' h
  obtain ⟨g, p⟩ := Spin.exists_polar (∫ k, k.1.2.1 * w * star k.1.1.1 ∂μ)
  refine ⟨g, fun σ => ?_⟩
  have h := integral_mul_left_eq_self (μ := μ) (fun k => k.1.2.1 * w * star k.1.1.1) ⟨(f σ, f' σ), subset_closure ⟨σ, rfl⟩⟩
  have k := (ContinuousLinearMap.mulLeftRight ℝ ℍ (f' σ).1 (star (f σ).1)).integral_comp_comm (int (c w))
  simp only [ContinuousLinearMap.mulLeftRight_apply] at k
  replace h := k.symm.trans (Eq.trans (by simp [mul_assoc]) h)
  rw [p, mul_smul_comm, smul_mul_assoc, smul_right_inj (norm_ne_zero_iff.2 n)] at h
  have s : star (f σ).1 * (f σ).1 = 1 := by simp [Quaternion.star_mul_self, normSq_eq_norm_mul_self]
  exact eq_mul_inv_of_mul_eq (Subtype.ext (by simpa [mul_assoc, s] using congrArg (· * (f σ).1) h))

theorem eq_conj (z : Z.H = ⊥) (e : Z.density 1 1 = Z'.density 1 1) : ∃ g, Z' = Z.conj g := by
  have z' : Z'.H = ⊥ := by
    by_contra n
    obtain ⟨θ, t⟩ := Scaled.exists_pos (D := D)
    have f (Z : Shape D) (k : ℕ) : Z.density 1 1 (θ ^ k) = newton Z.H 1 (Real.exp (-pos θ / 2) ^ k • (1 * (Z.rot θ)⁻¹ ^ k).1) := by
      rw [((rep_u Z θ).pow k).density, ← inv_pow, Z.u_inv]; simp [smul_pow]
    have := spinCoeff_eq_of_newton_eq (Real.exp_pos (-pos θ / 2)) (Real.exp_lt_one_iff.2 (by linarith))
      (.of_forall fun k => (f Z k).symm.trans ((congrFun e _).trans (f Z' k))) 1
    rw [spinCoeff_one n, z] at this
    simp at this
  obtain ⟨g, h⟩ := exists_conj (Z.hom z) (Z'.hom z') fun σ => by
    have h := congrFun e σ
    rw [Z.density_one_one, Z'.density_one_one, z, z', newton_bot, newton_bot] at h
    replace h := congrArg (· ^ 2) (norm_eq_of_enorm h)
    simp only [Spin.norm_one_sub_sq] at h
    simpa using h
  refine ⟨g, Shape.ext (Subgroup.ext fun ⟨σ, q⟩ => ?_)⟩
  rw [Shape.mem_conj, Z.mem_graph_of_bot z, Z'.mem_graph_of_bot z', show Z'.rot σ = g * Z.rot σ * g⁻¹ from h σ]
  exact ⟨fun k => by rw [← k]; group, fun k => by rw [k]; group⟩

theorem density_self_eq_top (n : a ≠ 0) : Z.density a a 1 = ⊤ ↔ Z.H ≠ ⊤ := by
  rw [(rep_one Z).density]
  exact ⟨fun h e => by simp [e, newton_top, n] at h, fun h => (newton_eq_top_iff h).2 ⟨1, one_mem _, by simp⟩⟩

end QuaternionForms.Supplement
