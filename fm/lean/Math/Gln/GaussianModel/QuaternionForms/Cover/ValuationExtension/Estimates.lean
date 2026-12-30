import Gln.GaussianModel.QuaternionForms.ValuedField.Main
import Gln.GaussianModel.QuaternionForms.Galois.Defs

noncomputable section
namespace QuaternionForms.Extend
open GaussianFoundations.Laurent Set Function Filter Topology

variable {F E : Type} [VField F] [VField E] {r δ ε η : ℝ} {t c x y : E}

theorem exists_fault (b : r ≤ v t) (p : δ < v c) (e : t * x = c * x) (d : y ∣ x) :
    ∃ c', r ≤ v c' ∧ rks δ c' ≤ ‖y‖ - ‖x‖ ∧ t * y = c' * y := by
  obtain ⟨q, i, -, f, -, n⟩ := exists_idem_image y
  have fx : q * x = x := by obtain ⟨z, rfl⟩ := d; rw [← mul_assoc, f]
  have k := rank_frobenius (t - c) q x
  rw [mul_assoc, fx, sub_mul t c x, e, sub_self, norm_zero, sub_mul] at k
  exact ⟨t * q, b.trans (v_le_mul_right i t), (rks_le (p.trans_le (v_le_mul_right i c)) _).trans (by linarith), by rw [mul_assoc, f]⟩

theorem exists_deviations (r : ℝ) (p : 0 < δ) (q : 0 < η) : ∃ ε > 0, ∃ C : ℝ → ℝ, ∀ {E : Type} [VField E] {c b : E} {m},
    r ≤ v c → rks δ c ≤ ε → IsPow c m b → ∀ s, rks s b ≤ C s * η ^ m := by
  obtain ⟨l, k, l0⟩ := (((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const p)).eventually_le_const (half_pos q)).and
    (eventually_ge_atTop 0)).exists
  refine ⟨η / 2 * Real.exp (l * r), by positivity, fun s => Real.exp (l * s), fun {E} _ c b m lo small w => ?_⟩
  induction w with
  | zero => intro s; rw [rks_one]; split_ifs with h; exacts [by simpa using mul_nonneg l0 h, by positivity]
  | @succ m b g _ a ih =>
    intro s
    rw [← v_smul g] at lo; rw [← rks_smul g] at small
    generalize g • c = c at lo small a
    obtain ⟨d, S, a'⟩ := exists_splits_apart δ a.symm
    have h₁ := (rks_mul_le_of_right S.rest s b).trans (ih _)
    have h₂ := rks_mul_le_of_right lo s (c * d * b)
    rw [rks_idem_mul (show c * d ⫫ b by apart) S.idem_left S.left, S.rank_left] at h₂
    replace h₂ := h₂.trans (mul_le_mul small (ih _) (rks_nonneg ..) (by positivity))
    have e : b * c = b * (c - c * d * c) + c * d * b * c := by rw [(show c * d ⫫ b by apart).commute.eq]; noncomm_ring
    rw [e]
    refine (rks_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
    calc _ = Real.exp (l * s) * η ^ m * (Real.exp (-(l * δ)) + η / 2) := by simp only [mul_sub, Real.exp_sub, Real.exp_neg]; field_simp
      _ ≤ Real.exp (l * s) * η ^ m * (η / 2 + η / 2) := by gcongr; exact k
      _ = _ := by ring

theorem exists_copies (a : E) (k : ℕ) : ∃ g : Fin k → 𝔖, k * (rks 0 a - 2 * (k - 1) * ‖a‖ ^ 2) ≤ rks 0 (∑ i, g i • a) := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨g, l⟩ := ih
    obtain ⟨h, p⟩ := exists_apart_copy a (∑ i, g i • a)
    have n : ‖∑ i, g i • a‖ ≤ k * ‖a‖ := (norm_sum_le ..).trans (by simp)
    refine ⟨Fin.cons h g, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    generalize ∑ i, g i • a = b at *
    rw [← rank_smul h a] at l n ⊢; rw [← rks_smul (a := a) h] at l ⊢
    generalize h • a = c at *
    obtain ⟨d, q, -, i, j, p'⟩ := exists_quasi_int_apart p
    have e := rks_add_of_blocks (b := (1 - c * d) * b * (1 - d * c)) i j q (by simp [← mul_assoc, mul_sub (c * d), q]) (by rw [← mul_assoc, q])
      (by rw [mul_assoc, show (1 - d * c) * (d * c) = d * (c - c * d * c) by noncomm_ring, q]; simp) 0
    have t := rks_add_le 0 (c + b) (-(c * d * b + (1 - c * d) * (b * (d * c))))
    have t' := rks_add_le 0 ((1 - c * d) * b * (1 - d * c)) (c * d * b + (1 - c * d) * (b * (d * c)))
    rw [show c + b + -(c * d * b + (1 - c * d) * (b * (d * c))) = c + (1 - c * d) * b * (1 - d * c) by noncomm_ring, rks_neg] at t
    rw [show (1 - c * d) * b * (1 - d * c) + (c * d * b + (1 - c * d) * (b * (d * c))) = b by noncomm_ring] at t'
    have w := (rks_le_rank 0 _).trans (norm_add_le_of_le (le_refl ‖c * d * b‖) (rank_mul_le_right (1 - c * d) (b * (d * c))))
    rw [(show c * d ⫫ b by apart).rank_mul, (show b ⫫ d * c by apart).rank_mul, rank_mul_quasi q, rank_quasi_mul q] at w
    push_cast; nlinarith [mul_le_mul_of_nonneg_left n (norm_nonneg c)]

theorem exists_basis {φ : F →ᵥ E} (s : φ.SameConstants) (b : E) :
    ∃ (q : E) (γ e : F), 0 ≤ v q ∧ 0 ≤ v γ ∧ b ∣ q ∧ φ γ * q = φ e ∧ e * e = e ∧ ‖e‖ = ‖b‖ := by
  obtain ⟨p, ip, pp, -, dv, n⟩ := exists_idem_image b
  obtain ⟨e, i, r⟩ := exists_idempotent (Const F) (norm_nonneg b) (rank_le_one b)
  let j := φ.int.comp (𝒪.ofConst F)
  have serves : ((𝒪.incl E).comp j).Serves := s.comp (φ := Const.incl F) (CField.serves F)
  obtain ⟨γ, g⟩ := serves.exists_generic (A := {(j e : E), p}) (toFinite _).countable
  have i' : (j e : E) * j e = j e := by rw [← 𝒪.coe_mul, ← map_mul, i]
  have k := (g.transport j (.id E) (c' := 𝒪.incl E) (fun _ => rfl) fun x m => ⟨x, m, rfl⟩).rks_idem_mul i' (j e).v_nonneg 0
  obtain ⟨d, S⟩ := exists_splits 0 ((j e : E) * j γ * p)
  obtain ⟨z, h⟩ := mul_dvd_of_rank (a := (j e : E)) (b := j γ * p * d) (by simp only [← mul_assoc, S.rank_left, k, NHom.rank_coe_map]; simp [n, r, rks_idem pp])
  refine ⟨p * (d * j e), ↑(e * γ), e, v_mul_nonneg ip (v_mul_nonneg (by simpa using S.inv) (j e).v_nonneg), v_const_nonneg (Const.mem _),
    dv.mul_right _, ?_, by rw [← Const.coe_mul, i], r⟩
  have := congrArg (· * z) S.idem_left
  simp only [mul_assoc] at this h
  rw [← h] at this
  simpa [mul_assoc, j] using this

end QuaternionForms.Extend
