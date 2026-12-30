import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.ChebyshevIdentity
import Gln.GaussianModel.AllRanks.Chain.SmoothedBall

namespace FormsAsCovers.Graph.Base
open Grand Real GraphBandOrders Filter MeasureTheory
open FormsAsCovers.Tube (ι)
open scoped SchwartzMap ContDiff RealInnerProductSpace
noncomputable section

variable {n : ℕ} {b : ℝ → ℝ}

local notation "V" => Euc (Fin n)

structure Fast (b : ℝ → ℝ) : Prop where
  continuous : Continuous b
  le (c) : ∃ C, ∀ t, |b t| ≤ C * exp (c * t)

def mix (b : ℝ → ℝ) (S : V → ℝ) (x : V) : ℝ := ∫ t, b t * S (exp (t / n) • x)

def mixJet (b : ℝ → ℝ) (S : V → ℝ) (m : ℕ) (x : V) (t : ℝ) : V [×m]→L[ℝ] ℝ := (b t * exp (t / n) ^ m) • iteratedFDeriv ℝ m S (exp (t / n) • x)

namespace Fast
variable (h : Fast b)
include h

theorem dual : Fast fun t => exp t * b (-t) := ⟨by have := h.1; fun_prop, fun c => (h.2 (1 - c)).imp fun C l t => by
  grw [abs_mul, abs_exp, l, mul_left_comm, ← exp_add]; exact le_of_eq (by ring_nf)⟩

theorem integrable (c) : Integrable fun t => b t * exp (c * |t|) := by
  obtain ⟨A, x⟩ := h.2 (c + 1); obtain ⟨B, y⟩ := h.2 (-(c + 1)); have := h.1
  refine GaussianFoundations.Zeros.Margins.integrable_of_decay (|A| + |B|) 1 one_pos (by fun_prop) fun t => ?_
  rw [norm_eq_abs, abs_mul, abs_exp]
  obtain s | s := le_total t 0
  · grw [x, abs_of_nonpos s, mul_assoc, ← exp_add]; gcongr ?_ * exp ?_ <;> grind
  · grw [y, abs_of_nonneg s, mul_assoc, ← exp_add]; gcongr ?_ * exp ?_ <;> grind

theorem integrable_exp (c) : Integrable fun t => |b t| * exp (c * t) := by
  have := h.1
  refine (h.integrable |c|).mono (by fun_prop) (.of_forall fun t => ?_)
  simp only [norm_eq_abs, abs_mul, abs_abs, abs_exp]; gcongr _ * exp ?_; exact abs_mul c t ▸ le_abs_self _

theorem exists_bound (S : 𝓢(V, ℝ)) (k m : ℕ) : ∃ g, Integrable g ∧ ∀ x t, ‖x‖ ^ k * ‖mixJet b S m x t‖ ≤ g t := by
  obtain ⟨C, -, l⟩ := S.decay k m
  refine ⟨_, (h.integrable_exp ((m - k) / n)).mul_const C, fun x t => le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (l (exp (t / n) • x)) (by positivity))⟩
  rw [show (m - k) / n * t = m * (t / n) - k * (t / n) by ring]
  simp only [mixJet, norm_smul, norm_mul, norm_pow, norm_eq_abs, abs_exp, exp_sub, exp_nat_mul, mul_pow]; field

theorem integrable_jet (S : 𝓢(V, ℝ)) (m x) : Integrable (mixJet b S m x) := by
  obtain ⟨g, i, l⟩ := h.exists_bound S 0 m
  have := h.1
  have c : Continuous (iteratedFDeriv ℝ m S) := (S.smooth m).continuous_iteratedFDeriv'
  exact i.mono' (Continuous.aestronglyMeasurable (by unfold mixJet; generalize iteratedFDeriv ℝ m S = D at c; fun_prop)) (.of_forall (by simpa using l x))

theorem exists_schwartz (S : 𝓢(V, ℝ)) : ∃ F : 𝓢(V, ℝ), ⇑F = mix b S := by
  have T : HasFTaylorSeriesUpTo ∞ (mix b S) fun x m => ∫ t, mixJet b S m x t := by
    refine (hasFTaylorSeriesUpTo_top_iff' le_rfl).2 ⟨fun x => ?_, fun m x => ?_⟩
    · rw [ContinuousMultilinearMap.curry0_apply, ContinuousMultilinearMap.integral_apply (h.integrable_jet ..)]; simp [mixJet, mix]
    obtain ⟨g, i, l⟩ := h.exists_bound S 0 (m + 1)
    let c := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) ℝ).toLinearIsometry
    have swap := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (F := V →L[ℝ] V [×m]→L[ℝ] ℝ) (μ := volume) c (mixJet b S (m + 1) x)
    refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := mixJet b S m) (F' := fun x t => c (mixJet b S (m + 1) x t)) univ_mem
      (.of_forall fun x => (h.integrable_jet S m x).1) (h.integrable_jet S m x) (c.continuous.comp_aestronglyMeasurable (h.integrable_jet S _ x).1)
      (.of_forall fun t x _ => (c.norm_map _).trans_le (by simpa using l x t)) i (.of_forall fun t x _ => ?_)).congr_fderiv swap
    refine ((((S.smooth ⊤).ftaylorSeries.fderiv m (mod_cast ENat.natCast_lt_top m) _).comp x ((hasFDerivAt_id x).fun_const_smul (exp (t / n)))).fun_const_smul
      (b t * exp (t / n) ^ m)).congr_fderiv ?_
    ext u v; simp [c, mixJet, ftaylorSeries]; ring
  refine ⟨⟨mix b S, T.contDiff, fun k m => ?_⟩, rfl⟩
  obtain ⟨g, i, l⟩ := h.exists_bound S k m
  refine ⟨∫ t, g t, fun x => ?_⟩
  grw [← T.eq_iteratedFDeriv (mod_cast le_top) x, norm_integral_le_integral_norm, ← integral_const_mul]
  exact integral_mono ((h.integrable_jet S m x).norm.const_mul _) i (l x)

variable [NeZero n] {F G : 𝓢(Euc (Fin n), ℝ)}

theorem isPair (p : IsPair F G) : IsPair (mix b F) (mix (fun t => exp t * b (-t)) G) := by
  refine ⟨h.exists_schwartz F, by simp [mix, p.even], fun ξ => ?_⟩
  have := h.1
  have i : Integrable (fun x : ℝ × V => b x.1 * F (exp (x.1 / n) • x.2)) (volume.prod volume) := (integrable_prod_iff (Continuous.aestronglyMeasurable (by fun_prop))).2
    ⟨.of_forall fun t => (F.integrable.comp_smul (exp_ne_zero (t / n))).const_mul (b t), ((h.integrable_exp (-1)).mul_const (∫ x, |F x|)).congr (.of_forall fun t => by
      simp [integral_const_mul, Measure.integral_comp_smul volume (|F ·|), exp_div_pow, exp_neg, mul_assoc])⟩
  simp only [mix, ← integral_const_mul]
  rw [← integral_integral_swap (f := fun t u => cos (2 * π * ⟪ξ, u⟫) * (b t * F (exp (t / n) • u)))
    (i.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => abs_cos_le_one _)), ← integral_neg_eq_self]
  simp only [mul_left_comm _ (b _), integral_const_mul, (p.dilate (exp_pos _)).eq, exp_div_pow]
  simp only [neg_div, exp_neg, inv_inv]; congr 1; ext; ring

omit [NeZero n] in
theorem theta_mix (z : F 0 = 0) (σ O) : theta (mix b F) σ O = ∫ t, b t * theta F (σ - t) O := by
  have e t v : node (σ - t) O v = exp (t / n) • node σ O v := by simp only [node, smul_smul, ← exp_add]; congr 2; ring
  have norm x t : ‖mixJet b F 0 x t‖ = ‖b t * F (exp (t / n) • x)‖ := by simp [mixJet, norm_smul]
  have := h.1
  have i x : Integrable fun t => b t * F (exp (t / n) • x) := (h.integrable_jet F 0 x).congr' (by fun_prop) (.of_forall (norm x))
  simp only [theta, mix, e, ← tsum_mul_left]
  obtain ⟨g, j, l⟩ := h.exists_bound F (n + 1) 0
  refine integral_tsum_of_summable_integral_norm (fun _ => i _)
    (((BlurredBall.summable_int_weight n).div_const ((exp (-σ / n) / 2) ^ (n + 1)) |>.mul_right (∫ t, g t)).of_nonneg_of_le (fun _ => by positivity) fun v => ?_)
  rw [← integral_const_mul]
  refine integral_mono (i _).norm (j.const_mul _) fun t => ?_
  beta_reduce
  grw [← l (node σ O v) t, norm]
  obtain rfl | ne := eq_or_ne v 0; simp [z]
  refine (le_mul_of_one_le_left (norm_nonneg _) ?_).trans_eq (mul_assoc ..)
  have k : ‖fun i => (v i : ℝ)‖ ≤ ‖ι v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le (ι v))
  rw [← inv_pow, ← div_pow, ← mul_pow, norm_node]
  refine one_le_pow₀ ?_; field_simp; linarith [one_le_norm ne]

theorem exists_balanced (k : IsBalanced F G) : ∃ F' G' : 𝓢(V, ℝ), IsBalanced F' G' ∧ ∀ σ O, theta F' σ O = ∫ t, b t * theta F (σ - t) O := by
  obtain ⟨F', e⟩ := h.exists_schwartz F; obtain ⟨G', e'⟩ := h.dual.exists_schwartz G
  have r {S : V → ℝ} (r : IsRadial S) b : IsRadial (mix b S) := fun x y e => integral_congr_ae (.of_forall fun t => congrArg _ (r _ _ (by simp [norm_smul, e])))
  exact ⟨F', G', ⟨by rw [e, e']; exact h.isPair k.pair, e ▸ r k.radial _, e' ▸ r k.radial' _, by simp [e, mix, k.zero], by simp [e', mix, k.zero']⟩, e ▸ h.theta_mix k.zero⟩

end Fast

variable (n) in
theorem exists_seed : ∃ F : 𝓢(V, ℝ), IsBalanced F F ∧ ⇑F = seed := by
  obtain ⟨F, e⟩ := (isPair_seed (d := n)).schwartz
  have r : IsRadial F := fun x y k => by simp [e, seed, gauss, norm_smul, k]
  exact ⟨F, ⟨e ▸ isPair_seed, r, r, by simp [e], by simp [e]⟩, e⟩

end
end FormsAsCovers.Graph.Base
