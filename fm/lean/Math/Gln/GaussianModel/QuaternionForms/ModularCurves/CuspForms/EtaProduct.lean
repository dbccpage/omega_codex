import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.HeckeOnCoefficients
import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.DedekindEta

noncomputable section
namespace QuaternionForms.Modular.Forms
open Filter Function Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real NumberTheorySymbols Topology

variable {p Q : ℕ} {W : Mat}

def etaFour (p : ℕ) (τ : ℍ) : ℂ := etaPair τ * etaPair (p * τ)

theorem im_nat_mul (hp : 0 < p) (τ : ℍ) : 0 < (p * τ : ℂ).im := by simpa using mul_pos (Nat.cast_pos.2 hp) τ.im_pos

theorem etaFour_eq (τ : ℍ) : etaFour p τ = η ((1 : ℕ) * τ) * η ((23 : ℕ) * τ) * η (p * τ) * η ((23 * p : ℕ) * τ) := by simp [etaFour, etaPair, mul_assoc]

theorem etaFour_ne (hp : 0 < p) (τ : ℍ) : etaFour p τ ≠ 0 := by
  rw [etaFour_eq]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;> exact eta_ne_zero (im_nat_mul (by omega) τ)

theorem eta_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 0 < d → ∀ τ : ℍ, τ.im * ‖η (d * τ)‖ ^ 4 ≤ C := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound CuspForm.discriminant
  have h (τ : ℍ) : τ.im * ‖η τ‖ ^ 4 ≤ max 1 C := by
    have := (le_div_iff₀ (Real.rpow_pos_of_pos τ.im_pos _)).1 (hC τ)
    norm_num [ModularForm.discriminant] at this
    exact le_max_iff.2 ((le_total _ 1).imp_right fun h => (le_self_pow₀ h (n := 6) (by simp)).trans (by linarith))
  refine ⟨max 1 C, by simp, fun d hd τ => le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (h ⟨_, im_nat_mul hd τ⟩)⟩
  simpa using le_mul_of_one_le_left τ.im_pos.le (Nat.one_le_cast.2 hd)

theorem etaFour_tame (hp : 0 < p) : etaFour p ∈ tame := by
  obtain ⟨C, h0, hC⟩ := eta_bound
  refine ⟨fun τ => ?_, C, fun τ => le_of_pow_le_pow_left₀ four_ne_zero h0 ?_⟩
  · have h (d : ℕ) (hd : 0 < d) := ((differentiableAt_eta_of_mem_upperHalfPlaneSet (im_nat_mul hd τ)).comp (τ : ℂ)
      (differentiableAt_fun_id.const_mul (d : ℂ))).mdifferentiableAt.comp τ (mdifferentiable_coe τ)
    rw [funext etaFour_eq]
    exact (((h 1 one_pos).mul (h 23 (by simp))).mul (h p hp)).mul (h (23 * p) (by omega))
  · calc _ = (τ.im * ‖η ((1 : ℕ) * τ)‖ ^ 4) * (τ.im * ‖η ((23 : ℕ) * τ)‖ ^ 4) * (τ.im * ‖η (p * τ)‖ ^ 4) * (τ.im * ‖η ((23 * p : ℕ) * τ)‖ ^ 4) := by
          simp only [etaFour_eq, norm_mul]; ring
      _ ≤ C * C * C * C := by gcongr ?_ * ?_ * ?_ * ?_ <;> exact hC _ (by omega) τ
      _ = _ := by ring

theorem IsAtkinLehnerMatrix.sl_etaFour (h : IsAtkinLehnerMatrix (23 * p) Q W) (hp : 0 < p) (hQ : Q ∣ p) (τ : ℍ) :
    sl W (etaFour p) τ = J(Q | 23) * etaPair (Q * τ) * etaPair ((p / Q : ℕ) * τ) := by
  obtain ⟨R, rfl⟩ := hQ
  obtain ⟨hQ, hR⟩ := CanonicallyOrderedAdd.mul_pos.1 hp
  have pos := h.pos hQ
  obtain ⟨hW, ⟨a, ha⟩, ⟨c, hc⟩, d, hd⟩ := h
  have e : a * (Q * d) - W 0 1 * (23 * (R * c)) = 1 := mul_left_cancel₀ (Int.natCast_ne_zero.2 hQ.ne') (by
    rw [Matrix.det_fin_two, ha, hc, hd] at hW; push_cast at hW; linear_combination hW)
  have e' : Q * a * d - R * W 0 1 * (23 * c) = 1 := by linear_combination e
  have sq : (J(d | 23) : ℂ) ^ 2 = 1 := mod_cast jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.1 ⟨Q * a, -R * W 0 1 * c, by push_cast; linarith⟩)
  have n := den_moebius e' (im_nat_mul hR τ)
  have h0 : (Q : ℂ) ≠ 0 := mod_cast hQ.ne'
  have e0 : den W τ = Q * (23 * c * (R * τ) + d) := by simp [den, hc, hd]; ring
  have e1 : ((gl W • τ : ℍ) : ℂ) = (a * (Q * τ) + W 0 1) / (23 * (R * c : ℤ) * (Q * τ) + (Q * d : ℤ)) := by
    rw [coe_act pos, e0, ha]; push_cast; ring
  have e2 : (Q * R : ℕ) * ((gl W • τ : ℍ) : ℂ) = ((Q * a : ℤ) * (R * τ) + (R * W 0 1 : ℤ)) / (23 * c * (R * τ) + d) := by
    rw [coe_act pos, e0, ha]; push_cast; field_simp
  rw [sl_apply, etaFour, e2, e1, pairLaw e _ (im_nat_mul hQ τ), pairLaw e' _ (im_nat_mul hR τ), jacobiSym.mul_left, hW, Nat.mul_div_cancel_left _ hQ,
    ← mul_div_assoc, div_eq_iff (pow_ne_zero _ (den_ne pos τ)), e0]
  conv_rhs => rw [← one_mul (etaPair (Q * τ)), ← sq]
  push_cast; ring

theorem etaFour_mem (hp : 0 < p) : etaFour p ∈ cusp (23 * p) :=
  ⟨etaFour_tame hp, fun _ h => funext fun τ => by simp [h.sl_etaFour hp (one_dvd _), etaFour]⟩

theorem etaFour_fricke (hp : 0 < p) : ∃ κ : ℂ, sl (fricke (23 * p)) (etaFour p) = κ • etaFour p := by
  obtain ⟨κ, -, h⟩ := etaPair_inv
  refine ⟨κ ^ 2 / 23, funext fun τ => ?_⟩
  have h0 : (p : ℂ) ≠ 0 := mod_cast hp.ne'
  have := τ.ne_zero
  have e1 : ((gl (fricke (23 * p)) • τ : ℍ) : ℂ) = -1 / (23 * (p * τ)) := by
    rw [coe_act ((atkinLehner_fricke _).pos (by omega))]; simp [fricke, den, mul_assoc]
  rw [sl_apply, etaFour, e1, show p * (-1 / (23 * (p * τ)) : ℂ) = -1 / (23 * τ) by field_simp, h _ τ.2, h _ (im_nat_mul hp τ)]
  simp [fricke, den, etaFour]
  field_simp

theorem tendsto_nome_atImInfty : Tendsto nome atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos

theorem etaFour_tendsto (hp : 0 < p) : Tendsto (fun τ => etaFour p τ / nome τ ^ (p + 1)) atImInfty (𝓝 1) := by
  have e (h : ℝ) (d : ℕ) (z : ℂ) : Periodic.qParam h (d * z) = Periodic.qParam h z ^ d := by
    simp only [Periodic.qParam, ← exp_nat_mul]; congr 1; ring
  have h (d : ℕ) (hd : 0 < d) : Tendsto (fun τ : ℍ => η (d * τ) / Periodic.qParam 24 τ ^ d) atImInfty (𝓝 1) := by
    have := (differentiableOn_tprod_one_sub_pow.continuousOn.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto.comp
      (zero_pow (M₀ := ℂ) hd.ne' ▸ tendsto_nome_atImInfty.pow d)
    simpa [ModularForm.eta, eta_q, e, comp_def, nome, Periodic.qParam_ne_zero] using this
  convert (((h 1 one_pos).mul (h 23 (by simp))).mul (h p hp)).mul (h (23 * p) (by omega)) using 2 with τ
  · rw [etaFour_eq, show nome τ = Periodic.qParam 24 τ ^ 24 by rw [← e]; exact congrArg exp (by push_cast; ring)]
    ring
  · simp

end QuaternionForms.Modular.Forms
