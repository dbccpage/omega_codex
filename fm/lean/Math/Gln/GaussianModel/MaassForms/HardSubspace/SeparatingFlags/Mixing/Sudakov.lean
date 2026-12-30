import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.SudakovFernique

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open MeasureTheory ProbabilityTheory Finset Function Permutations Real
open scoped Convolution
variable {ν ν' α E G G' : Type*} [Fintype ν] [Fintype ν'] [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {K K' : NNReal}

theorem by_parts {u u' : ℝ → ℝ} (h : ∀ t, HasDerivAt u (u' t) t) {a b : ℝ} (l : ∀ t, ‖u t‖ ≤ a) (l' : ∀ t, ‖u' t‖ ≤ b) :
    ∫ t, t * u t ∂gaussianReal 0 1 = ∫ t, u' t ∂gaussianReal 0 1 := by
  have c : Continuous u := continuous_iff_continuousAt.2 fun t => (h t).continuousAt
  have m : Measurable u' := deriv_eq h ▸ measurable_deriv u
  have d (t) : HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
    rw [gaussianPDFReal_def]
    exact (((((hasDerivAt_id' t).sub_const 0).fun_pow 2).fun_neg.div_const _).exp.const_mul _).congr_deriv (by simp; ring)
  have i : Integrable fun t => -t * gaussianPDFReal 0 1 t := by
    refine ((integrable_mul_exp_neg_mul_sq (b := 2⁻¹) (by simp)).const_mul (-(√(2 * π))⁻¹)).congr (ae_of_all _ fun t => ?_)
    simp [gaussianPDFReal]; ring_nf
  have p := integrable_gaussianPDFReal 0 1
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ => h t) (fun t _ => d t) (i.bdd_mul c.aestronglyMeasurable (ae_of_all _ l))
    (p.bdd_mul m.aestronglyMeasurable (ae_of_all _ l')) (p.bdd_mul c.aestronglyMeasurable (ae_of_all _ l))
  rw [← neg_eq_iff_eq_neg, ← integral_neg] at this
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]; convert this using 3 <;> ring

theorem integral_update [DecidableEq ν] (k : ν) {f : (ν → ℝ) → ℝ} (i : Integrable f (gauss ν)) :
    ∫ x, f x ∂gauss ν = ∫ x, ∫ t, f (update x k t) ∂gaussianReal 0 1 ∂gauss ν := by
  have m : MeasurePreserving (fun p => update p.1 k p.2) ((gauss ν).prod (gaussianReal 0 1)) (gauss ν) := by
    refine ⟨measurable_update', (Measure.pi_eq fun s h => ?_).symm⟩
    rw [Measure.map_apply measurable_update' (.univ_pi h), show _ ⁻¹' Set.univ.pi s = Set.univ.pi (update s k .univ) ×ˢ s k by
      ext; simp [update_apply]; grind, Measure.prod_prod, Measure.pi_pi, ← prod_erase_mul _ (fun i => gaussianReal 0 1 (s i)) (mem_univ k),
      ← prod_erase univ (a := k) (by simp)]
    congr! 3 with j m; exact update_of_ne (ne_of_mem_erase m) ..
  conv_lhs => rw [← m.map_eq, integral_map m.aemeasurable (m.map_eq.symm ▸ i.1)]
  exact integral_prod _ (m.integrable_comp_of_integrable i)

def comb (A : ν → E) (x : ν → ℝ) : E := ∑ k, x k • A k

@[fun_prop] theorem continuous_comb (A : ν → E) : Continuous (comb A) := by unfold comb; fun_prop

theorem integrable_coord (k : ν) : Integrable (· k) (gauss ν) := integrable_eval IsGaussian.integrable_id

theorem integrable_comb {φ : E → ℝ} (l : LipschitzWith K φ) (A : ν → E) : Integrable (fun x => φ (comb A x)) (gauss ν) := by
  have : Integrable (comb A) (gauss ν) := integrable_finsetSum _ fun k _ => (integrable_coord k).smul_const _
  refine ((this.norm.const_mul K).add (integrable_const ‖φ 0‖)).mono' (l.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa using (norm_sub_norm_le ..).trans (l.norm_sub_le (comb A x) 0)

structure Smoothed (ψ : E → ℝ) : Prop where
  diff : ContDiff ℝ 2 ψ
  first : ∃ K, LipschitzWith K ψ
  second : ∃ K, LipschitzWith K (fderiv ℝ ψ)

namespace Smoothed
variable {ψ : E → ℝ} (h : Smoothed ψ)
include h

theorem diff' : ContDiff ℝ 1 (fderiv ℝ ψ) := h.diff.fderiv_right le_rfl
theorem deriv (x) : HasFDerivAt ψ (fderiv ℝ ψ x) x := (h.diff.differentiable (by simp) x).hasFDerivAt
theorem deriv' (x) : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x) x := (h.diff'.differentiable (by simp) x).hasFDerivAt

theorem bound (u v) : ∃ b, ∀ x, ‖fderiv ℝ (fderiv ℝ ψ) x u v‖ ≤ b :=
  let ⟨_, l⟩ := h.second; ⟨_, fun _ => ContinuousLinearMap.le_of_opNorm₂_le_of_le _ (norm_fderiv_le_of_lipschitz ℝ l) le_rfl le_rfl⟩

theorem integrable (A : ν → E) (u v) : Integrable (fun x => fderiv ℝ (fderiv ℝ ψ) (comb A x) u v) (gauss ν) :=
  have := h.diff'.continuous_fderiv (by simp)
  let ⟨b, l⟩ := h.bound u v; .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) b (ae_of_all _ fun _ => l _)

theorem hasDerivAt {A A' : ℝ → ν → E} (d : ∀ t k, HasDerivAt (A · k) (A' t k) t) (b : ν → ℝ) (o : ∀ t k, ‖A' t k‖ ≤ b k) (t) :
    HasDerivAt (fun t => ∫ x, ψ (comb (A t) x) ∂gauss ν) (∫ x, ∑ k, fderiv ℝ (fderiv ℝ ψ) (comb (A t) x) (A t k) (A' t k) ∂gauss ν) t := by
  classical
  obtain ⟨K, l⟩ := h.first
  have c := h.diff'.continuous
  have le (x v) : ‖fderiv ℝ ψ x v‖ ≤ K * ‖v‖ := ContinuousLinearMap.le_of_opNorm_le _ (norm_fderiv_le_of_lipschitz ℝ l) _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun t x => fderiv ℝ ψ (comb (A t) x) (comb (A' t) x))
    (bound := fun x => K * ∑ k, ‖x k‖ * b k) Filter.univ_mem (.of_forall fun _ => (integrable_comb l _).1) (integrable_comb l _)
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x t _ => ?_)
    ((integrable_finsetSum _ fun k _ => (integrable_coord k).norm.mul_const _).const_mul _)
    (ae_of_all _ fun x t _ => (h.deriv _).comp_hasDerivAt t (HasDerivAt.fun_sum fun k _ => (d t k).const_smul (x k)))).2.congr_deriv ?_
  · grw [le, comb, norm_sum_le]; gcongr; grw [norm_smul, o]
  have i (k) : Integrable (fun x => x k * fderiv ℝ ψ (comb (A t) x) (A' t k)) (gauss ν) :=
    (integrable_coord k).mul_bdd (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun _ => le ..)
  simp only [comb.eq_1 (A' t), map_sum, map_smul, smul_eq_mul]
  rw [integral_finsetSum _ fun k _ => i k, integral_finsetSum _ fun _ _ => h.integrable ..]
  congr! 1 with k
  obtain ⟨b, o⟩ := h.bound (A t k) (A' t k)
  rw [integral_update k (i k), integral_update k (h.integrable ..)]; congr! 2 with x
  simp only [update_self]
  refine by_parts (fun s => ?_) (fun _ => le ..) fun _ => o _
  have : HasDerivAt (fun s => comb (A t) (update x k s)) (A t k) s :=
    (HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 (hasDerivAt_update x k s) j).smul_const (A t j)).congr_deriv (by simp [Pi.single_apply])
  simpa using ((h.deriv' _).comp_hasDerivAt s this).clm_apply (hasDerivAt_const s (A' t k))

theorem compare (A : ν → E) (B : ν' → E) (l : ∀ x, ∑ k, fderiv ℝ (fderiv ℝ ψ) x (B k) (B k) ≤ ∑ k, fderiv ℝ (fderiv ℝ ψ) x (A k) (A k)) :
    ∫ x, ψ (comb B x) ∂gauss ν' ≤ ∫ x, ψ (comb A x) ∂gauss ν := by
  have d := h.hasDerivAt (A := fun t => Sum.elim (sin t • A) (cos t • B)) (A' := fun t => Sum.elim (cos t • A) (-sin t • B))
    (by rintro t (k | k); exacts [(hasDerivAt_sin t).smul_const (A k), (hasDerivAt_cos t).smul_const (B k)]) (‖Sum.elim A B ·‖)
    (by rintro t (k | k) <;> simp [norm_smul, mul_le_of_le_one_left, abs_sin_le_one, abs_cos_le_one])
  obtain ⟨t, m, e⟩ := exists_hasDerivAt_eq_slope _ _ pi_div_two_pos (HasDerivAt.continuousOn fun t _ => d t) fun t _ => d t
  have p := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi m.1.le (by linarith [m.2, pi_pos])) (cos_nonneg_of_mem_Icc ⟨by linarith [m.1, pi_pos], m.2.le⟩)
  have := (integral_nonneg fun x => by
    simp [← mul_sum]; linarith [mul_le_mul_of_nonneg_left (l (comb (Sum.elim (sin t • A) (cos t • B)) x)) p]).trans_eq e
  simp only [← (measurePreserving_sumPiEquivProdPi_symm fun _ : ν ⊕ ν' => gaussianReal 0 1).integral_comp'] at this
  rw [le_div_iff₀ (by simp [pi_pos]), zero_mul, sub_nonneg] at this
  have a := integral_fun_fst (μ := gauss ν) (ν := gauss ν') fun x => ψ (comb A x)
  have b := integral_fun_snd (μ := gauss ν) (ν := gauss ν') fun x => ψ (comb B x)
  simp only [probReal_univ, one_smul] at a b
  rw [← a, ← b]; simpa [comb, MeasurableEquiv.coe_sumPiEquivProdPi_symm] using this

theorem mixed_nonpos {u v : E} (l : ∀ x, ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ψ (x + t • v + s • u) + ψ x ≤ ψ (x + s • u) + ψ (x + t • v)) (x) :
    fderiv ℝ (fderiv ℝ ψ) x u v ≤ 0 := by
  have k {f : E → ℝ} {f' : E →L[ℝ] ℝ} (d : HasFDerivAt f f' x) (v) (l : ∀ t ≥ (0 : ℝ), f (x + t • v) ≤ f x) : f' v ≤ 0 :=
    le_of_tendsto (d.hasLineDerivAt v).tendsto_slope_zero_right (eventually_nhdsWithin_of_forall fun t (p : 0 < t) =>
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (l t p.le)))
  simpa using k ((h.deriv' x).clm_apply (hasFDerivAt_const v x)) u fun s p => by
    simpa using k (((hasFDerivAt_comp_add_right (s • u)).2 (h.deriv _)).fun_sub (h.deriv x)) v fun t q => by linarith [l x s p t q]

end Smoothed

structure Submodular (φ : (α → ℝ) → ℝ) : Prop where
  le (f g) : φ (f ⊔ g) + φ (f ⊓ g) ≤ φ f + φ g
  const (f) (c : ℝ) : φ (f + c • 1) = φ f

variable {φ : (α → ℝ) → ℝ}

theorem Submodular.hessian (s : Submodular φ) (h : Smoothed φ) (x) :
    ∃ μ : α → α → ℝ, (∀ a b, a ≠ b → 0 ≤ μ a b) ∧ ∀ v, fderiv ℝ (fderiv ℝ φ) x v v = ∑ a, ∑ b, μ a b * (v a - v b) ^ 2 := by
  classical
  have a (c : ℝ) (v) := h.mixed_nonpos (u := c • 1) (v := v) (fun _ _ _ _ _ => by simp only [smul_smul, s.const]; linarith) x
  have b (c : ℝ) (v) := h.mixed_nonpos (v := c • 1) (u := v) (fun _ _ _ _ _ => by rw [add_right_comm]; simp [smul_smul, s.const]) x
  have c (a b) (n : a ≠ b) := h.mixed_nonpos (u := Pi.single a 1) (v := Pi.single b 1) (fun x _ _ _ _ => by
    convert s.le _ _ using 3 <;> ext <;> simp [Pi.single_apply] <;> grind) x
  generalize fderiv ℝ (fderiv ℝ φ) x = H at *
  have e (u v) : H u v = ∑ a, ∑ b, H (Pi.single a 1) (Pi.single b 1) * u a * v b := by
    conv_lhs => rw [pi_eq_sum_univ' u, pi_eq_sum_univ' v]
    simp [mul_sum]; rw [sum_comm]; congr! 2; ring
  refine ⟨fun a b => -H (Pi.single a 1) (Pi.single b 1) / 2, fun a b n => by linarith [c a b n], fun v => ?_⟩
  have a : H 1 (v ^ 2) = 0 := le_antisymm (by simpa using a 1 _) (by simpa using a (-1) _)
  have b : H (v ^ 2) 1 = 0 := le_antisymm (by simpa using b 1 _) (by simpa using b (-1) _)
  trans H v v - (H 1 (v ^ 2) + H (v ^ 2) 1) / 2; · simp [a, b]
  rw [e, e 1, e (v ^ 2)]; simp only [← sum_add_distrib, sum_div, ← sum_sub_distrib]; congr! 2; simp; ring

theorem lipschitz_convolution (l : LipschitzWith K φ) {ρ : (α → ℝ) → G} (c : Continuous ρ) (s : HasCompactSupport ρ) (T : G →L[ℝ] ℝ →L[ℝ] G') :
    ∃ K, LipschitzWith K (ρ ⋆[T] φ) := by
  have i := s.convolutionExists_left (μ := volume) T c l.continuous.locallyIntegrable
  refine ⟨_, .of_dist_le' (K := ∫ t, ‖T‖ * ‖ρ t‖ * K) fun x y => ?_⟩
  rw [dist_eq_norm, convolution_def, convolution_def, ← integral_sub (i x) (i y), ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((((c.integrable_of_hasCompactSupport s).norm.const_mul _).mul_const _).mul_const _) (ae_of_all _ fun t => ?_)
  grw [← map_sub, T.le_opNorm₂, l.norm_sub_le]; simp [dist_eq_norm, mul_assoc]

theorem Submodular.exists_smoothed (s : Submodular φ) (l : LipschitzWith K φ) {ε : ℝ} (p : 0 < ε) :
    ∃ ψ, Smoothed ψ ∧ Submodular ψ ∧ ∀ x, dist (ψ x) (φ x) ≤ ε := by
  obtain ⟨δ, q, u⟩ := Metric.uniformContinuous_iff.1 l.uniformContinuous ε p
  let ρ : ContDiffBump (0 : α → ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let T := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have c := ρ.hasCompactSupport_normed (μ := volume)
  have j := l.continuous.locallyIntegrable (μ := volume)
  have i := c.convolutionExists_left T ρ.continuous_normed j
  refine ⟨ρ.normed volume ⋆[T] φ, ⟨c.contDiff_convolution_left (n := 2) T ρ.contDiff_normed j, lipschitz_convolution l ρ.continuous_normed c T, ?_⟩,
    ⟨fun f g => ?_, fun f c => by simp only [convolution_def, add_sub_right_comm, s.const]⟩,
    fun x => ρ.dist_normed_convolution_le l.continuous.aestronglyMeasurable fun y m => (u m).le⟩
  · rw [funext fun x => (c.hasFDerivAt_convolution_left T (ρ.contDiff_normed (n := 1)) j x).fderiv]
    exact lipschitz_convolution l ((ρ.contDiff_normed (n := 1)).continuous_fderiv (by simp)) (c.fderiv ℝ) _
  · simp only [convolution_def, ← integral_add (i _) (i _)]
    refine integral_mono (Integrable.add (i _) (i _)) (Integrable.add (i _) (i _)) fun t => ?_
    simp only [← map_add, sup_sub, inf_sub]; exact mul_le_mul_of_nonneg_left (s.le ..) (ρ.nonneg_normed t)

theorem Submodular.compare (s : Submodular φ) (l : LipschitzWith K φ) (A : ν → α → ℝ) (B : ν' → α → ℝ)
    (h : ∀ a b, ∑ k, (B k a - B k b) ^ 2 ≤ ∑ k, (A k a - A k b) ^ 2) : ∫ x, φ (comb B x) ∂gauss ν' ≤ ∫ x, φ (comb A x) ∂gauss ν := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨ψ, m, s, d⟩ := s.exists_smoothed l (half_pos p)
  have := m.compare A B fun x => by
    obtain ⟨μ, p, e⟩ := s.hessian m x
    simp only [e]; rw [sum_comm, sum_comm (γ := ν)]; gcongr 1 with a
    rw [sum_comm, sum_comm (γ := ν)]; gcongr 1 with b
    obtain rfl | n := eq_or_ne a b; · simp
    simpa only [mul_sum] using mul_le_mul_of_nonneg_left (h a b) (p a b n)
  obtain ⟨_, k⟩ := m.first
  have a := norm_integral_le_of_norm_le_const (μ := gauss ν) (ae_of_all _ fun x => (dist_eq_norm ..).ge.trans (d (comb A x)))
  have b := norm_integral_le_of_norm_le_const (μ := gauss ν') (ae_of_all _ fun x => (dist_eq_norm ..).ge.trans (d (comb B x)))
  simp only [integral_sub (integrable_comb k _) (integrable_comb l _), probReal_univ, norm_eq_abs, abs_le] at a b
  linarith [a.2, b.1]

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing
