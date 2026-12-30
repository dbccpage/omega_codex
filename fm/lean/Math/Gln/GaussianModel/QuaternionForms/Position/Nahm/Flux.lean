import Gln.GaussianModel.QuaternionForms.Position.Nahm.Homogeneous
import Gln.GaussianModel.QuaternionForms.Disc.Group.Theorems

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff

variable {D C : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] {κ τ : ℝ} {b : C}

theorem continuous_level_mul {χ : ℝ → ℝ} {f : C → ℝ} (c : Continuous χ) (h : ∀ a, level a ∈ tsupport χ → ContinuousAt f a) :
    Continuous fun a => χ (level a) * f a :=
  continuous_of_tsupport fun a m => .mul (by fun_prop) (h a (continuous_level.closure_preimage_subset (support χ) (tsupport_mul_subset_left m)))

theorem continuousOn_mean {f : C → ℝ} {N : Set ℝ} (o : IsOpen N) (h : ∀ a, level a ∈ N → ContinuousAt f a) : ContinuousOn (mean f) N := by
  intro τ m
  obtain ⟨χ, c, t, e⟩ := exists_cutoff_eq (contDiff_const (c := 1)) (o.mem_nhds m)
  exact ((continuous_mean (continuous_level_mul c.continuous fun a m => h a (t m))).continuousAt.congr
    (e.mono fun x e => by simp [mean_level_mul, e])).continuousWithinAt

variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C] {P : Profile D}

theorem continuousAt_ker_left {a : C} (o : Off P (level a - level b)) : ContinuousAt (ker P · b) a :=
  (Cylinder.continuousAt_ker o).comp (f := (·, b)) (by fun_prop)

theorem far_of_adj {ε y : ℝ} {K : Set ℝ} (h : K ⊆ far ε P.adj {y}) : y ∈ far (-ε) P K := by simpa using far_adj h

variable [Calculus C] [Solves D C] {Y : El C}

theorem mean_ker (r : R Y = 0) (p : 0 < κ) (c : casimir J Y = κ ^ 2 • Y) (m : τ ∈ far (-1) P.adj {level b}) :
    mean (fun a => ker P a b * Y a) τ = ∫ σ, Real.exp (pos σ / 2 + κ * (pos σ + level b - τ)) * Y (σ • b) / (2 * κ) ∂P.measure := by
  set I := ∫ σ, Real.exp (pos σ / 2 + κ * (pos σ + level b)) * Y (σ • b) ∂P.measure
  suffices 2 * κ * (Real.exp (κ * τ) * mean (fun a => ker P a b * Y a) τ) - I = 0 by
    simp only [mul_sub, ← add_sub_assoc, Real.exp_sub, div_mul_eq_mul_div, integral_div]
    change _ = I / _ / _
    rw [← sub_eq_zero.1 this]; field_simp
  have o := isOpen_far (ε := -1) (P := P.adj) (isCompact_singleton (x := level b))
  have ka (a) (m : level a ∈ far (-1) P.adj {level b}) : ContinuousAt (fun a => ker P a b * Y a) a :=
    (continuousAt_ker_left (by simpa using (far_off m rfl).adj)).mul (by fun_prop)
  have km := continuousOn_mean o ka
  refine eq_zero_of_cutoffs (f := fun τ => 2 * κ * (Real.exp (κ * τ) * mean (fun a => ker P a b * Y a) τ) - I) o (by fun_prop) (fun β cb tb => ?_) m
  obtain ⟨α, ca, ta, wa⟩ : ∃ α, Cutoff α ∧ tsupport α ⊆ far 1 P.adj {level b} ∧ ∫ τ, α τ = ∫ τ, β τ := by
    obtain ⟨x, m⟩ := (eventually_far (one_mul 1) (isCompact_singleton (x := level b)) P.adj 0).exists
    obtain ⟨χ, c, t, -, -, o⟩ := exists_cutoff ((isOpen_far isCompact_singleton).mem_nhds m)
    exact ⟨_, c.mul (contDiff_const (c := ∫ τ, β τ)), tsupport_mul_subset_left.trans t, by simp [integral_mul_const, o]⟩
  obtain ⟨χ, cx, -, d, v⟩ := Cutoff.primitive ⟨ca.smooth.sub cb.smooth, ca.compact.sub cb.compact⟩
    (by simp [integral_sub ca.integrable cb.integrable, wa]) ordConnected_univ (subset_univ _)
  have x : ContDiff ℝ ∞ fun τ => Real.exp (κ * τ) := by fun_prop
  let f (χ : ℝ → ℝ) := rad C (fun τ => χ τ * Real.exp (κ * τ)) * Y
  have vf {χ} (c : Cutoff χ) (a) : f χ a = χ (level a) * (Real.exp (κ * level a) * Y a) := by simp [f, rad_apply (c.mul x).smooth, mul_assoc]
  have sf {χ} (c : Cutoff χ) : Supp (tsupport χ) (f χ) := fun a n => by simp [vf c, image_eq_zero_of_notMem_tsupport n]
  have cf (χ) : casimir J (f χ) = κ ^ 2 • f χ := by simp [f, c]
  have rf : R (f χ) = κ • f χ + (f α - f β) := El.ext fun a => by
    simp only [El.add_apply, El.sub_apply, El.smul_apply, vf ca, vf cb, vf cx]
    simp [f, R_mul, r, R_rad (cx.mul x).smooth, ((smooth_hasDerivAt cx.smooth _).fun_mul ((hasDerivAt_id' _).const_mul κ).exp).deriv, d]; ring
  clear_value f
  have eq : R (R (f χ)) - casimir J (f χ) = R (f α) + κ • f α - (R (f β) + κ • f β) := by simp [rf, cf]; module
  have k := ca.compact.isCompact.union cb.compact
  have off : ∀ x ∈ tsupport α ∪ tsupport β, Off P (x - level b) := fun _ m => m.elim (far_off (far_of_adj ta)) (far_off (far_of_adj tb))
  have sa := (sf ca).mono (subset_union_left (t := tsupport β))
  have sb := (sf cb).mono (subset_union_right (s := tsupport α))
  have s : Supp (tsupport α ∪ tsupport β) (R (R (f χ)) - casimir J (f χ) : El C) := fun a n => by simp [eq, sa a n, sb a n, sa.R k a n, sb.R k a n]
  have g := Solves.green ((sf cx).compact cx.compact) k s off
  have ha := homogeneous (by simp) ca.compact (sf ca) p (cf α) (far_of_adj ta)
  have hb := homogeneous (by simp) cb.compact (sf cb) p (cf β) (far_of_adj tb)
  obtain ⟨Λ, l⟩ := exists_linear k off
  rw [l _ sa, l _ (sa.R k)] at ha
  rw [l _ sb, l _ (sb.R k)] at hb
  have right : ∫ σ, P σ * Real.exp (pos σ / 2) * f χ (σ • b) ∂haar D = (∫ τ, β τ) * I := by
    rw [← integral_const_mul, P.integral_measure]; congr with σ
    by_cases z : P σ = 0; · simp [z]
    have m : σ⁻¹ ∈ tsupport P.adj := mem_tsupport_adj.2 (subset_closure (by simpa))
    have : χ (pos σ + level b) = ∫ τ, β τ := by
      rw [v, integral_sub ca.integrable.integrableOn cb.integrable.integrableOn, setIntegral_eq_zero_of_forall_eq_zero (f := β),
        setIntegral_eq_integral_of_forall_compl_eq_zero, wa, sub_zero] <;> refine fun x n => image_eq_zero_of_notMem_tsupport fun t => ?_
      · have := ta t _ rfl _ m; simp at this n; linarith
      · have := tb t _ rfl _ m; simp at this n; linarith
    simp [vf cx, this, Real.exp_add]; ring
  have kc := continuous_level_mul (cb.mul x).continuous fun a m => ka a (tb (tsupport_mul_subset_left m))
  have ks := (hasCompactSupport_level (C := C) (cb.mul x).compact).mul_right (f' := fun a => ker P a b * Y a)
  have mm : mean (fun a => β (level a) * Real.exp (κ * level a) * (ker P a b * Y a)) =
      fun τ => β τ * (Real.exp (κ * τ) * mean (fun a => ker P a b * Y a) τ) :=
    funext fun τ => (mean_level_mul fun τ => β τ * Real.exp (κ * τ)).trans (mul_assoc ..)
  have left : Λ (f β) = ∫ τ, β τ * (Real.exp (κ * τ) * mean (fun a => ker P a b * Y a) τ) := by
    rw [← l _ sb, ← mm, ← integral_vol kc ks, U]; congr with a; rw [vf cb]; ring
  have int := mm ▸ integrable_mean kc ks
  rw [l _ s, eq, right] at g
  simp only [mul_sub, mul_left_comm _ (2 * κ)]
  rw [integral_sub (int.const_mul _) (cb.integrable.mul_const _), integral_const_mul, integral_mul_const, ← left]
  simp [ha, hb] at g; linarith

variable (D) in
include D in
theorem spin_zero (r : R Y = 0) (c : casimir J Y = (2⁻¹ : ℝ) ^ 2 • Y) {m : ℝ} (e : ∀ τ, mean Y τ = m) (b : C) : Y b = m := by
  have key (P : Profile D) : ∫ σ, expo σ * Y (σ • b) ∂P.measure = (∫ σ, expo σ ∂P.measure) * m := by
    have e2 (τ) : mean (fun a => Y a * Y a) τ = mean (fun a => Y a * Y a) 0 := by
      simpa [meanLinearMap_apply] using is_const_of_deriv_eq_zero (fun τ => (hasDerivAt_meanLinearMap (Y * Y) τ).differentiableAt)
        (fun τ => by simp [(hasDerivAt_meanLinearMap (Y * Y) τ).deriv, R_mul, r]) τ 0
    have n : 0 ≤ mean (fun a => Y a * Y a) 0 := integral_nonneg fun _ => mul_self_nonneg _
    generalize mean (fun a => Y a * Y a) 0 = M at e2 n
    refine eq_of_forall_dist_le fun ε p => ?_
    obtain ⟨d, h⟩ := Cylinder.origin (C := C) P (ε := ε / (M + 1)) (by positivity)
    obtain ⟨τ, f, l⟩ := ((eventually_far (ε := -1) (by simp) (isCompact_singleton (x := level b)) P.adj 0).and (eventually_ge_atTop (d + level b))).exists
    simp only [neg_mul, one_mul, sub_neg_eq_add, zero_add] at f
    have : ∫ σ, expo σ * Y (σ • b) ∂P.measure = Real.exp ((τ - level b) / 2) * mean (fun a => ker P a b * Y a) τ := by
      rw [mean_ker r (by simp) c f, ← integral_const_mul]; congr with σ
      rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add, expo]; ring_nf
    have int : Integrable (fun a => ker P a b * Y a) (law τ) :=
      integrable_law_of_on ((continuousOn_ker (by simpa using (far_off f rfl).adj)).mul (by fun_prop))
    rw [this, ← e τ, ← mean_const_mul, ← mean_const_mul, dist_eq_norm, mean, mean, ← integral_sub (int.const_mul _) (integrable_law (by fun_prop))]
    refine (norm_integral_le_of_norm_le (g := fun a => ε / (M + 1) * (Y a * Y a + 1)) (integrable_law (by fun_prop)) ((ae_level τ).mono ?_)).trans_eq ?_
    · rintro a rfl
      rw [← mul_assoc, ← sub_mul, norm_mul, P.integral_measure]
      exact mul_le_mul (h a b (by linarith)) (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (norm_nonneg _) (by positivity)
    · rw [← mean, mean_const_mul, mean_add (by fun_prop) (by fun_prop), e2, mean_const]; field_simp
  have s := Profile.tendsto_integral_thin (σ := (1 : D)) (f := fun σ => expo σ * Y (σ • b)) univ_mem (by fun_prop)
  have t := (Profile.tendsto_integral_thin (σ := (1 : D)) (f := expo) univ_mem (by fun_prop)).mul_const m
  simp only [key, smul_eq_mul, ← mul_assoc] at s t
  simpa using tendsto_nhds_unique s t

end QuaternionForms.Position
