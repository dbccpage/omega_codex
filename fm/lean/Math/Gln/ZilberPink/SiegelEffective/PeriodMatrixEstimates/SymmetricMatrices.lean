import Gln.ZilberPink.SiegelEffective.ThetaDerivatives.Basic

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.P
open SiegelZilberPink Matrix Complex
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS)
variable {g M : ℕ} {w w' : SymmetricCoordinateSpace g → ℝ} {f f' : SymmetricCoordinateSpace g → ℂ} {n n' a b c : ℤ} {F F' : SymmetricCoordinateSpace g → Pt g} {v : SymmetricCoordinateSpace g}

namespace SymmetricMatrixEstimates

theorem nn_ge (g : ℕ) : 2 * g + 16 ≤ nn g := le_trans (by nlinarith) Nat.lt_two_pow_self.le

theorem nn_real (g : ℕ) : (2 : ℝ) * g ≤ nn g ∧ (16 : ℝ) ≤ nn g := by
  have := nn_ge g
  exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩

theorem half (h : IsLargeLevel g M) : powerTower 2 (g + 8) ≤ M / 2 ∧ nn g ^ 16 ≤ M / 2 := by
  have a : powerTower 2 (g + 8) ≤ M / 2 := (Nat.le_div_iff_mul_le two_pos).2 (le_trans
    (show 2 ^ (powerTower 1 (g + 8) + 1) ≤ _ from Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self) h.1)
  refine ⟨a, le_trans ?_ a⟩
  rw [nn, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (g + 4 + 4) from (Nat.mul_le_mul_right 16 ?_).trans_eq
    (pow_add 2 _ 4).symm)
  clear a h
  induction g with
  | zero => norm_num
  | succ g ih => rw [add_right_comm, pow_succ 2]; exact le_trans (by ring_nf; omega) (Nat.mul_le_mul_right 2 ih)

theorem sym_T (v : SymmetricCoordinateSpace g) (i j : Fin g) : sym v j i = sym v i j := by
  rcases lt_trichotomy i j with h | rfl | h
  exacts [by simp [sym, h.le, h.not_ge], rfl, by simp [sym, h.le, h.not_ge]]

def symLinearMap₂ : SymmetricCoordinateSpace g →ₗ[ℂ] Pt g where
  toFun := sym
  map_add' x y := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' z x := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl

theorem yy_diag_pos_and_lower_bound (hv : v ∈ SiegelReducedSet g) (i : Fin g) : 0 < yy v i i ∧ 1 ≤ (nn g : ℝ) ^ (2 : ℤ) * yy v i i ^ 2 := by
  have h := hv.1 i
  refine ⟨(mul_pos_iff_of_pos_left (by linarith [(nn_real g).2])).1 (zero_lt_one.trans h), ?_⟩
  rw [zpow_ofNat, ← mul_pow]
  exact one_le_pow₀ h.le

end SymmetricMatrixEstimates
end SiegelEffective.P
