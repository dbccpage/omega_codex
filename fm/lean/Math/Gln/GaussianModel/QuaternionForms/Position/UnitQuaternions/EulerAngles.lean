import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Defs

noncomputable section
namespace QuaternionForms.Spin
open Quaternion

def e : Fin 3 → ℍ := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

def turn (s : Fin 3) (θ : ℝ) : S3 := ⟨(θ / 2).cos • 1 + (θ / 2).sin • e s, GaussianFoundations.Lie.S3.mem.2 (by fin_cases s <;> simp <;> simp [e])⟩

theorem e_parts (s : Fin 3) : (e s).re = 0 ∧ (e s).imI = ![1, 0, 0] s ∧ (e s).imJ = ![0, 1, 0] s ∧ (e s).imK = ![0, 0, 1] s := by
  fin_cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem e_mul_self (s : Fin 3) : e s * e s = -1 := by fin_cases s <;> ext <;> simp [e_parts]

theorem coe_turn (s : Fin 3) (θ : ℝ) : (turn s θ).1 = (θ / 2).cos • 1 + (θ / 2).sin • e s := rfl
@[simp] theorem turn_zero (s : Fin 3) : turn s 0 = 1 := Subtype.ext (by simp [coe_turn])

theorem turn_add (s : Fin 3) (θ φ : ℝ) : turn s (θ + φ) = turn s θ * turn s φ := Subtype.ext <| by
  simp [coe_turn, add_div, Real.cos_add, Real.sin_add, add_mul, mul_add, e_mul_self]; module

theorem turn_neg (s : Fin 3) (θ : ℝ) : turn s (-θ) = (turn s θ)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← turn_add])
@[fun_prop] theorem continuous_turn (s : Fin 3) : Continuous (turn s) := .subtype_mk (by fun_prop) _

theorem hasDerivAt_turn (s : Fin 3) (θ : ℝ) : HasDerivAt (fun θ => (turn s θ).1) ((2⁻¹ : ℝ) • (e s * (turn s θ).1)) θ :=
  have d := (hasDerivAt_id' θ).div_const 2
  ((d.cos.smul_const (1 : ℍ)).add (d.sin.smul_const (e s))).congr_deriv (by simp [coe_turn, mul_add, e_mul_self]; module)

theorem exists_angle (x y : ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ |θ| ≤ Real.pi ∧ r ^ 2 = x ^ 2 + y ^ 2 ∧ x = r * θ.cos ∧ y = r * θ.sin :=
  let z : ℂ := ⟨x, y⟩
  ⟨‖z‖, z.arg, norm_nonneg _, z.abs_arg_le_pi, by rw [Complex.sq_norm]; simp [z, sq], z.norm_mul_cos_arg.symm, z.norm_mul_sin_arg.symm⟩

theorem exists_cos_sin {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ∃ θ : ℝ, |θ| ≤ Real.pi ∧ x = θ.cos ∧ y = θ.sin := by
  obtain ⟨r, θ, z, l, k, c⟩ := exists_angle x y
  obtain rfl : r = 1 := by nlinarith only [z, k, h]
  exact ⟨θ, l, by simpa using c⟩

theorem exists_turns (q : S3) : ∃ α β γ, q = turn 0 α * turn 1 β * turn 0 γ := by
  obtain ⟨r, φ, -, -, hr, a, b⟩ := exists_angle q.1.re q.1.imI
  obtain ⟨s, ψ, -, -, hs, c, d⟩ := exists_angle q.1.imJ q.1.imK
  obtain ⟨β, -, rfl, rfl⟩ := exists_cos_sin (x := r) (y := s) (by linarith [GaussianFoundations.Lie.S3.sum_sq q])
  obtain ⟨α, γ, rfl, rfl⟩ : ∃ α γ, φ = α + γ ∧ ψ = α - γ := ⟨(φ + ψ) / 2, (φ - ψ) / 2, by ring, by ring⟩
  refine ⟨2 * α, 2 * β, 2 * γ, ?_⟩
  simp [GaussianFoundations.Lie.S3.ext_iff, a, b, c, d, coe_turn, e_parts, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  and_intros <;> ring

end QuaternionForms.Spin
