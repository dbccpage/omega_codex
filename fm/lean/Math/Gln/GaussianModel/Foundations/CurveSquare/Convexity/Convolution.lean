import Gln.GaussianModel.Foundations.CurveSquare.Profile

namespace GaussianFoundations.Rules.Convex
open Filter Topology MeasureTheory Function GaussianFoundations.Flow
open scoped Pointwise
variable {Z : Flow} {β φ ψ : Z → ℝ} {ε : ℝ}

theorem tendsto_shift (p : IsProfile ψ) (z : Z) : Tendsto (fun u => Z.dist₁ (Z.shift u ψ) (Z.shift z ψ)) (𝓝 z) (𝓝 0) := by
  have c := (continuous_const (y := p.2.toL1 ψ)).compMeasurePreservingLp (ContinuousMap.curry ⟨fun x : Z × Z => x.2 * x.1⁻¹, by fun_prop⟩).continuous
    (fun u => measurePreserving_mul_right volume u⁻¹) ENNReal.one_ne_top
  replace c : Continuous fun u => (p.shift u).2.toL1 _ := c
  refine (tendsto_iff_norm_sub_tendsto_zero.1 (c.tendsto z)).congr fun u => ?_
  rw [← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl

theorem conv_apply (z : Z) : conv φ ψ z = ∫ y, φ y⁻¹ * ψ (y * z) := by rw [conv, ← integral_mul_right_eq_self _ z]; simp

theorem adj_conv : Z.adj (conv φ ψ) = conv (Z.adj ψ) (Z.adj φ) := by
  ext z
  rw [adj, conv_apply, conv, ← integral_const_mul]
  congr; ext y; have := Z.exp_pos y; simp [adj]; field_simp

theorem conv_smul (t : ℝ) : conv φ (t • ψ) = t • conv φ ψ := by ext; simp [conv, mul_left_comm _ t, integral_const_mul]

theorem support_conv : support (conv φ ψ) ⊆ tsupport φ * support ψ := fun z h =>
  let ⟨y, k⟩ := exists_ne_zero_of_integral_ne_zero h
  ⟨_, subset_tsupport _ (left_ne_zero_of_mul k), y, right_ne_zero_of_mul k, inv_mul_cancel_right z y⟩

theorem integrable_mul (o : IsOpenProfile φ) (p : IsProfile ψ) {f : Z → Z} (m : Measurable f := by fun_prop) : Integrable fun y => φ (f y) * ψ y :=
  o.bdd.elim fun _ h => p.2.bdd_mul (o.lsc.measurable.comp m).aestronglyMeasurable (.of_forall fun _ => (abs_of_nonneg (o.1 _)).trans_le (h ⟨_, rfl⟩))

theorem conv_add (o : IsOpenProfile φ) (p : IsProfile ψ) (q : IsProfile β) : conv φ (ψ + β) = conv φ ψ + conv φ β := by
  ext z; simp only [conv, Pi.add_apply, mul_add]; exact integral_add (integrable_mul o p) (integrable_mul o q)

theorem isOpen_conv (o : IsOpenProfile φ) (p : IsProfile ψ) : IsOpenProfile (conv φ ψ) := by
  suffices c : Continuous (conv φ ψ) from .of_continuous (.of_continuous c (.of_support_subset_isCompact (IsCompact.mul o.4 p.3)
    (support_conv.trans (Set.mul_subset_mul_left (subset_tsupport ψ)))) fun _ => integral_nonneg fun _ => mul_nonneg (o.1 _) (p.1 _)) c
  obtain ⟨c, hc⟩ := o.bdd
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp) (fun u => ?_)
    (mul_zero c ▸ ((tendsto_shift p z⁻¹).comp (tendsto_inv z)).const_mul c))
  have i (z : Z) : Integrable fun y => φ y⁻¹ * ψ (y * z) := by simpa [shift] using integrable_mul (f := (·⁻¹)) o (p.shift z⁻¹)
  rw [conv_apply, conv_apply, ← integral_sub (i u) (i z), comp, dist₁, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((p.shift _).2.sub (p.shift _).2).abs.const_mul c) (.of_forall fun y => ?_)
  simp only [shift, inv_inv, ← mul_sub, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_of_nonneg (o.1 _)).trans_le (hc ⟨_, rfl⟩)) (abs_nonneg _)

theorem conv_near (p : IsProfile ψ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z β, IsProfile β → (∀ σ, β σ ≠ 0 → dist σ z ≤ δ) → Z.dist₁ (conv ψ β) (mass β • Z.shift z ψ) ≤ ε * mass β := by
  obtain ⟨δ, hδ, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_shift p 1).eventually_le_const hε)
  refine ⟨δ, hδ, fun z β q near => ?_⟩
  have i : Integrable (fun x : Z × Z => ψ (x.1 * x.2⁻¹) * β x.2) (volume.prod volume) := by
    simpa [comp_def, div_eq_mul_inv] using (measurePreserving_div_prod (volume : Measure Z) volume).integrable_comp_of_integrable (p.2.mul_prod q.2)
  have j := (i.sub ((p.shift z).2.mul_prod q.2)).abs
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) j.integral_prod_left (i.prod_right_ae.mono fun σ i => ?_)).trans ?_
  · exact le_trans (by simp [integral_sub i (q.2.const_mul _), integral_const_mul, conv, mass, mul_comm (∫ _, _)]) abs_integral_le_integral_abs
  rw [← integral_prod _ j, integral_prod_symm _ j, mass, ← integral_const_mul]
  refine integral_mono j.integral_prod_right (q.2.const_mul _) fun y => ?_
  by_cases e : β y = 0
  · simp [e]
  have := k (x := y * z⁻¹) (by simpa [← dist_mul_right (y * z⁻¹) 1 z] using near y e)
  rw [← dist₁_shift z, shift_shift, shift_one, inv_mul_cancel_right] at this
  simp only [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (q.1 y), integral_mul_const]
  exact mul_le_mul_of_nonneg_right this (q.1 y)

end GaussianFoundations.Rules.Convex
