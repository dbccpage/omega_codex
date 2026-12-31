import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements
import Gln.ZilberPink.Siegel.GenusDoubling.QuarticRelation

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelGenusDoubling
open Matrix Complex SiegelZilberPink.SiegelHeightBound SiegelZilberPink.ThetaGaloisAction

theorem riemann_theta_relation {g h : ℕ} (h0 : 0 < h) {τ : Pt g} (hτ : τ ∈ siegel g) (a b c d y : SymplecticIntVec g)
    (e : a + b + c + d + (2 : ℤ) • y = 0) : 2 ^ g * (uC h τ a * uC h τ b * uC h τ c * uC h τ d) =
    ∑ m : SymplecticIndex g → Fin 2, zC h (4 * h ^ 2 * 0 + 2 * h * sp y (hf m)) * (uC h τ (a + y + (h : ℤ) • hf m) *
      uC h τ (b + y + (h : ℤ) • hf m) * uC h τ (c + y + (h : ℤ) • hf m) * uC h τ (d + y + (h : ℤ) • hf m)) := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, uC h τ a = thC τ ((2 * h : ℂ)⁻¹ • cz a) := fun a => (th_div τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : SymplecticIntVec g, (2 * h : ℂ)⁻¹ • cz (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • cz a + (2 : ℂ)⁻¹ • cz m := fun a m => by
    rw [map_add, cz_zsmul, smul_add, smul_smul]; congr 2; push_cast; field_simp
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [riemann_theta_quartic_relation hτ (y := (2 * h : ℂ)⁻¹ • cz y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [bilinearForm_smul_left, om_cz_eq_sp, zC]; congr 1; push_cast; field_simp; ring

theorem exists_zC_eq_zt_pow {h : ℕ} (h0 : 0 < h) (n : ℤ) : ∃ k : ℕ, zC h n = zt (2 * h) ^ k := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n (show (8 * h ^ 2 : ℤ) ≠ 0 by positivity))
  refine ⟨k, ?_⟩
  rw [← Int.emod_add_mul_ediv n (8 * h ^ 2), hk, zC, zt, ex, ex, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
  refine ⟨n / (8 * h ^ 2), ?_⟩
  generalize n / (8 * h ^ 2) = q
  push_cast
  field_simp
  ring

end SiegelZilberPink.SiegelGenusDoubling

namespace SiegelEffective.U.LevelRatioIntegrality
open SiegelZilberPink SiegelZilberPink.SiegelHeightBound SiegelZilberPink.SiegelGenusDoubling

theorem holds : LevelRatioIntegrality := by
  rintro g _ _ h0 ⟨f, rfl⟩ ⟨t, rfl⟩
  have t0 := Nat.pos_of_mul_pos_left h0
  have f0 : 0 < f := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h0)
  refine ⟨fun c => ⟨fun i => ⟨c i * t, Nat.mul_lt_mul_of_pos_right (c i).2 t0⟩, fun τ => congrArg (th τ)
    (funext fun i => by push_cast; field_simp)⟩, ?_⟩
  rw [mul_assoc]
  have h0 := Nat.mul_pos f0 t0
  generalize f * t = h at h0
  intro x
  have p : (0 : ℤ) < 2 * h := by positivity
  have nu : ∀ τ (c : LevelCharacteristic g (2 * h)), thetaNull₂ (2 * h) τ c = uC h τ fun i => (c i : ℕ) := fun τ c =>
    congrArg (th τ) (funext fun i => by push_cast; rfl)
  have dec : ∀ w : SymplecticIntVec g, ∃ (r : LevelCharacteristic g (2 * h)) (n : SymplecticIntVec g), w = (fun i => ((r i : ℕ) : ℤ)) + (2 * h : ℤ) • n := fun w =>
    ⟨fun i => ⟨(w i % (2 * h)).toNat, by have := Int.emod_lt_of_pos (w i) p; omega⟩, fun i => w i / (2 * h),
      funext fun i => by simp [Int.emod_nonneg _ p.ne', Int.emod_add_mul_ediv]⟩
  let a : SymplecticIntVec g := fun i => (x i : ℕ)
  choose r n e using fun m => dec (a + a + (h : ℤ) • hf m)
  choose k hk using exists_zC_eq_zt_pow h0
  refine ⟨fun m => k (4 * h ^ 2 * 0 + 2 * h * sp a (hf m)) + k (4 * h ^ 2 * sg (n m) + 2 * h * sp (n m) fun i =>
    (r m i : ℕ)), r, fun m i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 f0⟩, fun τ hτ => ?_⟩
  have S := (quarticRelationSystem_holds g h h0 τ hτ).1
  have := riemann_theta_relation h0 hτ a (-a) (-a) (-a) a (by rw [two_smul]; abel)
  rw [S.even] at this
  refine (congrArg _ (by rw [nu]; ring)).trans (this.trans (Finset.sum_congr rfl fun m _ => ?_))
  rw [e, S.per, neg_add_cancel, zero_add, pow_add, ← hk, ← hk, nu, show uC h τ ((h : ℤ) • hf m) = thetaNull₂ (2 * f) τ
    fun i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 f0⟩ from congrArg (th τ) (funext fun i => by
      simp only [hf, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp)]
  ring

end SiegelEffective.U.LevelRatioIntegrality
