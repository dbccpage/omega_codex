import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Defs

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F] {Φ Ψ : Adele F → ℂ}

theorem psi_mul_psi (x y : Adele F) : (psi x * psi y : ℂ) = psi (x + y) := by rw [AddChar.map_add_eq_mul, Circle.coe_mul]

theorem psi_conj (x : Adele F) : conj (psi x : ℂ) = psi (-x) := by rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem conj_wigner (y) : conj (wigner Φ Ψ y) = wigner Ψ Φ (-y) := by
  simp [wigner, ← integral_conj, psi_conj, sub_eq_add_neg, mul_comm (Ψ _)]

theorem wigner_chirp (x t y) : wigner (chirp x t Φ) (chirp x t Ψ) y = (inorm t : ℂ)⁻¹ * wigner Φ Ψ (y ᵥ* (borelGL x t).1) := by
  rw [wigner, wigner, ← Complex.ofReal_inv, ← Complex.real_smul, ← integral_idele_mul]
  congr 1 with ξ
  have a : (y ᵥ* (borelGL x t).1) 0 = t.1 * y 0 := by simp [Matrix.vecMul, dotProduct, mul_comm]
  have b : -(4 * (y ᵥ* (borelGL x t).1) 1 * (t.1 * ξ)) = -(x * (ξ + y 0) ^ 2) + x * (ξ - y 0) ^ 2 + -(4 * y 1 * ξ) := by
    rw [show (y ᵥ* (borelGL x t).1) 1 = y 0 * (x * t⁻¹.1) + y 1 * t⁻¹.1 by simp [Matrix.vecMul, dotProduct]]
    linear_combination -4 * (y 0 * x + y 1) * ξ * t.inv_mul
  rw [a, b, ← psi_mul_psi, ← psi_mul_psi, chirp, chirp, map_mul, psi_conj, neg_neg, mul_add, mul_sub]; ring

theorem wigner_add (p q z : Adele F) :
    wigner Φ Ψ ![p + z, q] = psi (4 * q * z) * ∫ x, Φ (x + p) * conj (Ψ (x - p - 2 * z)) * psi (-(4 * q * x)) := by
  rw [wigner, ← integral_sub_right_eq_self _ z, ← integral_const_mul]
  congr 1 with x
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_left_comm (psi (4 * q * z) : ℂ), psi_mul_psi]; ring_nf

theorem hasDerivAt_psi (q : Adele F) (a) : HasDerivAt (fun t : ℝ => (psi (q * withArch (t • a) 0) : ℂ)) (2 * Real.pi * Complex.I * tr (arch q * a)) 0 := by
  have (t : ℝ) : q * withArch (t • a) 0 = withArch (t • (arch q * a)) 0 := by apply Adele.ext <;> simp
  simp only [this, psi_withArch, map_smul, smul_eq_mul]
  convert! (Real.hasDerivAt_fourierChar _).scomp (0 : ℝ) (hasDerivAt_mul_const (tr (arch q * a))) using 1
  simp [mul_comm]

namespace Test
variable (h : Test Φ) (k : Test Ψ)
include h

theorem bounded : ∃ C, ∀ x, ‖Φ x‖ ≤ C := h.continuous.bounded_above_of_compact_support h.compact

include k

theorem hasDerivAt_right (p q a) : HasDerivAt (fun t : ℝ => wigner Φ Ψ ![p + withArch (t • a) 0, q])
    (8 * Real.pi * Complex.I * tr (arch q * a) * wigner Φ Ψ ![p, q] - 2 * wigner Φ (slope a Ψ) ![p, q]) 0 := by
  have c := h.continuous; have d := k.continuous; have d' := (k.slope a).continuous
  obtain ⟨C, l⟩ := (k.slope a).bounded
  have e (x : Adele F) (t : ℝ) : x - 2 * withArch (t • a) 0 = x + withArch ((-2 * t) • a) 0 := by
    apply Adele.ext <;> simp [two_mul, add_smul, sub_eq_add_neg]
  have z : withArch 0 (0 : Adele F) = 0 := by apply Adele.ext <;> simp
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ))
    (F := fun t x => Φ (x + p) * conj (Ψ (x - p + withArch ((-2 * t) • a) 0)) * psi (-(4 * q * x)))
    (F' := fun t x => -2 * (Φ (x + p) * conj (slope a Ψ (x - p + withArch ((-2 * t) • a) 0)) * psi (-(4 * q * x))))
    Filter.univ_mem (.of_forall fun t => Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (h.translate p).compact.mul_right.mul_right)
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x t _ => ?_)
    (((h.translate p).bruhat.integrable.norm.mul_const C).const_mul 2) (.of_forall fun x t _ => ?_)).2
  · simp only [wigner_add, e]
    convert! (hasDerivAt_psi (4 * q) a).mul this using 1
    rw [integral_const_mul, show arch (4 * q) * a = 4 • (arch q * a) by simp [map_ofNat, mul_assoc], map_nsmul]
    simp [wigner, z]; ring
  · simp only [norm_mul, Circle.norm_coe, Complex.norm_conj, norm_neg, Complex.norm_ofNat, mul_one]
    grw [l]
  · convert! (((k.regular.hasDerivAt (x - p) a _).scomp t (hasDerivAt_const_mul (-2))).star.const_mul (Φ (x + p))).mul_const (psi (-(4 * q * x)) : ℂ) using 1
    simp; ring

theorem hasDerivAt_left (p q a) : HasDerivAt (fun t : ℝ => wigner Φ Ψ ![p + withArch (t • a) 0, q])
    (2 * wigner (slope a Φ) Ψ ![p, q] - 8 * Real.pi * Complex.I * tr (arch q * a) * wigner Φ Ψ ![p, q]) 0 := by
  have (u : mixedSpace F) : withArch (-u) (0 : Adele F) = -withArch u 0 := by apply Adele.ext <;> simp
  convert! ((k.hasDerivAt_right h (-p) (-q) a).scomp_of_eq (0 : ℝ) (hasDerivAt_neg 0) neg_zero.symm).star using 1
  · simp [conj_wigner, this, add_comm]
  · simp [conj_wigner]; ring

theorem parts (p q a) : 8 * Real.pi * Complex.I * tr (arch q * a) * wigner Φ Ψ ![p, q] = wigner (slope a Φ) Ψ ![p, q] + wigner Φ (slope a Ψ) ![p, q] := by
  linear_combination (h.hasDerivAt_right k p q a).unique (h.hasDerivAt_left k p q a) / 2

theorem continuous_wigner : Continuous (wigner Φ Ψ) := by
  have c := h.continuous; have d := k.continuous
  obtain ⟨C, l⟩ := k.bounded
  have e (y) : wigner Φ Ψ y = wigner Φ Ψ ![0 + y 0, y 1] := by simp [wigner]
  simp only [funext e, wigner_add]
  refine .fun_mul (by fun_prop) ?_
  apply continuous_of_dominated (bound := fun x => ‖Φ x‖ * C) _ _ (h.bruhat.integrable.norm.mul_const C)
  · filter_upwards with x
    refine .fun_mul ?_ (continuous_coe_psi.comp' (.fun_neg (.fun_mul (.fun_mul continuous_const (continuous_apply 1)) continuous_const)))
    fun_prop
  · intro y; apply Continuous.aestronglyMeasurable; fun_prop
  refine fun y => .of_forall fun x => ?_
  simp only [norm_mul, Circle.norm_coe, Complex.norm_conj, mul_one, add_zero]
  grw [l]

theorem support_wigner : ∃ K, IsCompact K ∧ ∀ y, wigner Φ Ψ y ≠ 0 → y 0 ∈ K := by
  refine ⟨_, (h.compact.isCompact.prod k.compact).image (f := fun z => algebraMap F (Adele F) 2⁻¹ * (z.1 - z.2)) (by fun_prop), fun y n => ?_⟩
  obtain ⟨x, n⟩ := exists_ne_zero_of_integral_ne_zero n
  have : algebraMap F (Adele F) 2⁻¹ * 2 = 1 := by rw [← map_ofNat (algebraMap F (Adele F)), ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  exact ⟨(x + y 0, x - y 0), ⟨subset_closure fun z => n (by simp_all), subset_closure fun z => n (by simp_all)⟩, by linear_combination y 0 * this⟩

theorem decay (n : ℕ) : ∃ C, ∀ y, (1 + ‖fun i => arch (y i)‖) ^ n * ‖wigner Φ Ψ y‖ ≤ C := by
  induction n generalizing Φ Ψ with
  | zero =>
    obtain ⟨C, l⟩ := k.bounded
    refine ⟨∫ x, ‖Φ x‖ * C, fun y => ?_⟩
    rw [pow_zero, one_mul, ← integral_add_right_eq_self _ (y 0)]
    refine norm_integral_le_of_norm_le ((h.translate _).bruhat.integrable.norm.mul_const C) (.of_forall fun x => ?_)
    simp only [norm_mul, Circle.norm_coe, Complex.norm_conj, mul_one]
    grw [l]
  | succ n ih =>
    have (a : mixedSpace F) : ∃ C, ∀ y, |tr (a * arch (y 1))| * ((1 + ‖fun i => arch (y i)‖) ^ n * ‖wigner Φ Ψ y‖) ≤ C := by
      obtain ⟨A, p⟩ := ih (h.slope a) k
      obtain ⟨B, q⟩ := ih h (k.slope a)
      refine ⟨(A + B) / (8 * Real.pi), fun y => (le_div_iff₀ (by positivity)).2 ?_⟩
      have : _ * wigner Φ Ψ y = wigner _ _ y + wigner _ _ y := h.parts k (y 0) (y 1) a
      grw [← p y, ← q y, ← mul_add, ← norm_add_le, ← this]
      apply le_of_eq; simp [abs_of_pos Real.pi_pos, mul_comm a]; ring
    choose B b using this
    obtain ⟨A, l⟩ := ih h k
    obtain ⟨K, c, s⟩ := h.support_wigner k
    obtain ⟨R, p, r⟩ := (c.image continuous_arch).isBounded.exists_pos_norm_le
    set e := fun i => mixedEmbedding F (integralBasis F i)
    set f := fun i => mixedEmbedding F ((integralBasis F).traceDual i)
    refine ⟨(1 + R) * A + ∑ i, ‖f i‖ * B (e i), fun y => ?_⟩
    grw [← l y, ← b _ y]
    by_cases z : wigner Φ Ψ y = 0
    · simp [z]
    have : ‖fun i => arch (y i)‖ ≤ R + ∑ i, ‖f i‖ * |tr (e i * arch (y 1))| := by
      refine (pi_norm_le_iff_of_nonempty _).2 (Fin.forall_fin_two.2 ⟨le_add_of_le_of_nonneg (r _ ⟨_, s y z, rfl⟩) (by positivity), le_add_of_nonneg_of_le p.le ?_⟩)
      conv_lhs => rw [← sum_tr_smul (arch (y 1))]
      exact norm_sum_le_of_le _ fun i _ => by rw [norm_smul, mul_comm]; rfl
    simp only [← mul_assoc ‖f _‖, ← Finset.sum_mul]
    rw [← add_mul, pow_succ', mul_assoc, add_assoc]; gcongr

theorem rapid : Rapid (wigner Φ Ψ) where
  continuous := h.continuous_wigner k
  decay := h.decay k
  support := by
    obtain ⟨K, c, s⟩ := h.support_wigner k
    obtain ⟨L, l, i⟩ := exists_denominator_compact c
    obtain ⟨M, m, -, p⟩ := h.exists_level
    obtain ⟨N, n, -, q⟩ := k.exists_level
    obtain ⟨D, d, j⟩ := exists_conductor F
    refine ⟨L * (D * (4 * (M * N))), by positivity, fun y z => Fin.forall_fin_two.2 ⟨integral_of_dvd (i _ (s y z)) (dvd_mul_right ..), integral_of_dvd ?_ (dvd_mul_left ..)⟩⟩
    rw [Nat.cast_mul, mul_assoc]
    refine j _ fun u o => Circle.ext ((mul_eq_right₀ z).1 ?_)
    have : (M * N : ℕ) * u ∈ small F (M * N) 0 := ⟨by simp [norm_le_zero_iff.1 o.1], fun v => by
      rw [map_mul, norm_mul, map_natCast]; exact mul_le_of_le_one_right (norm_nonneg _) (o.2 v)⟩
    conv_lhs => rw [wigner, ← integral_add_right_eq_self _ ((M * N : ℕ) * u), ← integral_const_mul]
    congr 1 with x
    rw [add_right_comm, add_sub_right_comm, p _ _ (small_mono (dvd_mul_right ..) le_rfl this), q _ _ (small_mono (dvd_mul_left ..) le_rfl this),
      mul_left_comm, psi_mul_psi]
    push_cast; ring_nf

end Test
end Automorphic.Shimura
