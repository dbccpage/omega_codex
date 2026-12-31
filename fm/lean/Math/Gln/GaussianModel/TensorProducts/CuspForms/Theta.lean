import Gln.GaussianModel.TensorProducts.Lattice
import Gln.GaussianModel.AllRanks.TestFunctions.Poisson

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp
open Grand Grand.𝔸 MeasureTheory
open Matrix hiding vec
open scoped SchwartzMap

variable {n : ℕ}

open Classical in
def bump (Ψ : Euc (Fin n) → ℂ) (u : Euc (Fin n)) (r : ℝ) (x : Fin n → 𝔸) : ℂ := if finite x ∈ lattice _ 1 then Ψ (r⁻¹ • (real x - u)) else 0

def theta (Ψ : Euc (Fin n) → ℂ) (Y : ℝ) (h : GL (Fin n) 𝔸) : ℂ := (Y ^ n : ℂ)⁻¹ * ∑' l, bump Ψ 0 Y (rat l ᵥ* h⁻¹.1)

open Classical in
theorem theta_eq (Ψ : 𝓢(Euc (Fin n), ℂ)) {Y : ℝ} (p : 0 < Y) (h γ) :
    theta Ψ Y (h * ratGL γ) = absDet h * ∑' t, Test.transform (Test.cell Ψ 0 1) (vec (Y • real (h.1 *ᵥ rat t)) (finite (h.1 *ᵥ rat t))) := by
  let a := idele (.mk0 Y p.ne') 1
  have key := (Test.cell Ψ 0 1).poisson_affine (dualGL (.scalar _ a * (h * ratGL γ))) 0
  have d : dualGL (.scalar (Fin n) a) = .scalar _ a⁻¹ := Units.ext (diagonal_transpose _)
  rw [dualGL_dualGL, absDet_dualGL, map_mul dualGL, d] at key
  generalize o : h * ratGL γ = g at key
  simp only [Units.val_mul, ← mulVec_mulVec, scalar_mulVec, a, idele_inv, idele_smul, val_dualGL, mulVec_transpose] at key
  rw [theta, inv_mul_eq_iff_eq_mul₀ (by simp [p.ne'])]
  refine (tsum_congr fun l => ?_).trans (key.trans ?_)
  · rw [Test.cell_apply _ _ one_ne_zero, bump]; exact if_congr (by simp) (by simp) rfl
  subst o
  rw [← (MulAction.toPerm γ⁻¹).tsum_eq]
  have this (t : Fin n → ℚ) : (h * ratGL γ).1 *ᵥ rat (γ⁻¹ • t) = h.1 *ᵥ rat t := by
    rw [Units.val_mul, ← mulVec_mulVec, rationalGL_mulVec]; exact congrArg (h.1 *ᵥ rat ·) (smul_inv_smul γ t)
  simp only [MulAction.toPerm_apply, this]
  simp [absDet_scalar, inorm_idele, abs_of_pos p, mul_assoc]

theorem theta_le (Ψ : 𝓢(Euc (Fin n), ℂ)) (one : ∫ x, Ψ x = 1) (K : ℕ) : ∃ C ≥ 0, ∀ Y > 0, ∀ Q ≥ 0, ∀ g k γ, IsSmall Q g →
    ‖theta Ψ Y (Chain.join g k * ratGL γ) - absDet (Chain.join g k)‖ ≤ absDet (Chain.join g k) * (C * (Q / Y) ^ (n * 4 + K)) := by
  let φ := Test.transform (Test.cell Ψ 0 1)
  have zero : φ 0 = 1 := by simp [φ, Test.transform_apply_zero, Test.integral_cell, one]
  have := (norm_nonneg _).trans (φ.norm_le_seminorm (n * 4 + K) 0)
  refine ⟨(∑' t : Fin n → ℚ, (Test.ratHeight t ^ 4)⁻¹) * ((2 * n) ^ (n * 4 + K) * φ.seminorm (n * 4 + K)), by positivity, fun Y p Q q g k γ small => ?_⟩
  let f (t) := φ (vec (Y • real ((Chain.join g k).1 *ᵥ rat t)) (finite ((Chain.join g k).1 *ᵥ rat t)))
  have le (t) : ‖f t - if t = 0 then 1 else 0‖ ≤ (Test.ratHeight t ^ 4)⁻¹ * ((2 * n) ^ (n * 4 + K) * φ.seminorm (n * 4 + K)) * (Q / Y) ^ (n * 4 + K) := by
    have := Test.ratHeight_pos t
    split_ifs with z
    · rw [show f t = 1 by simp [f, z, zero], sub_self, norm_zero]; positivity
    rw [sub_zero]
    by_cases o : f t = 0
    · rw [o, norm_zero]; positivity
    simp only [f, Chain.join, joinGL_mulVec, real_vec, finite_vec] at o ⊢
    have int := (Test.hasLevel_iff.2 ⟨one_ne_zero, (Test.level_transform_dvd _).trans (Test.level_cell_one Ψ).dvd⟩).support o
    rw [finite_vec, integralGL_mem_iff ⟨k, rfl⟩, finite_rat, Test.ratToFinite_mem_lattice_inv_iff_den_dvd one_ne_zero] at int
    simp only [Nat.dvd_one] at int
    generalize e : WithLp.toLp 2 (g.1 *ᵥ (real (rat t)).ofLp) = x
    have b (i) : |(t i : ℝ)| ≤ n * (Q * ‖x‖) := by
      have : (t i : ℝ) = (g⁻¹.1 *ᵥ x.ofLp) i := by rw [← e, mulVec_mulVec, g.inv_mul]; simp
      rw [this, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (Q * ‖x‖) fun j _ => ?_).trans (by simp))
      exact norm_mul_le_of_le (α := ℝ) (small i j).2 (PiLp.norm_apply_le x j)
    obtain ⟨i, z⟩ := Function.ne_iff.1 z
    have a : 1 ≤ n * (Q * ‖x‖) := le_trans (by rw [← Rat.coe_int_num_of_den_eq_one (int i)]; exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.2 z)) (b i)
    have high : Test.ratHeight t ≤ (2 * (n * (Q * ‖x‖))) ^ n :=
      (Finset.prod_le_prod₀ (g := fun _ => 2 * (n * (Q * ‖x‖))) (fun _ _ => by positivity) fun i _ => by rw [int]; push_cast; linarith [b i]).trans (by simp)
    generalize (GeneralLinearGroup.map Zhat.subtype k).1 *ᵥ finite (rat t) = y
    have dec := φ.le_seminorm (n * 4 + K) (vec (Y • x) y)
    grw [real_vec, norm_smul, Real.norm_of_nonneg p.le, ← le_add_of_nonneg_left zero_le_one] at dec
    grw [mul_assoc, le_inv_mul_iff₀ (by positivity), high, ← pow_mul, pow_le_pow_right₀ (a := 2 * (n * (Q * ‖x‖))) (by linarith) ((n * 4).le_add_right K), ← dec]
    exact le_of_eq (by simp only [mul_pow, div_pow]; field_simp)
  have s := ((Test.summable_ratHeight (Fin n)).hasSum.mul_right ((2 * n) ^ (n * 4 + K) * φ.seminorm (n * 4 + K))).mul_right ((Q / Y) ^ (n * 4 + K))
  have e := ((s.summable.of_norm_bounded le).hasSum.add (hasSum_ite_eq 0 1)).tsum_eq
  simp only [sub_add_cancel] at e
  have := absDet_pos (Chain.join g k)
  rw [theta_eq Ψ p, ← mul_sub_one, norm_mul, Complex.norm_of_nonneg this.le]
  exact mul_le_mul_of_nonneg_left ((congrArg norm (sub_eq_of_eq_add e)).trans_le (tsum_of_norm_bounded s le)) this.le

end GaussianTensorProducts.Cusp
