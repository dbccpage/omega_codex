import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Taylor

noncomputable section

namespace SteinbergRankThree
open Half

variable [Datum] {P : Type} [Leaf P] {z : P} {ρ s : ℕ}

open Classical in
def nudge (z : P) (s : ℕ) (b : Var P → ℤ_[ℓ]) : P :=
  if h : ∃ y : P, coord y = fun k => coord z k + ℓ ^ s * algebraMap ℚ_[ℓ] Cl (b k) then h.choose else z

theorem nnnorm_ell_pow_mul (s : ℕ) (b : ℤ_[ℓ]) : ‖(ℓ : Cl) ^ s * algebraMap ℚ_[ℓ] Cl b‖₊ = (ℓ : NNReal)⁻¹ ^ s * ‖b‖₊ := by
  rw [nnnorm_mul, nnnorm_pow, nnnorm_ell, nnnorm_algebraMap']; rfl

theorem inv_pow_mul_height_lt (h : z ∈ region P ρ) (l : ρ < s) : (ℓ : NNReal)⁻¹ ^ s * height z < 1 := by
  rw [inv_pow, inv_mul_lt_one₀ (pow_pos ell_pos _)]
  exact (mem_region_iff_height.1 h).trans_lt (pow_lt_pow_right₀ one_lt_ell l)

theorem coord_nudge (h : z ∈ region P ρ) (l : ρ < s) (b k) : coord (nudge z s b) k = coord z k + ℓ ^ s * algebraMap ℚ_[ℓ] Cl (b k) := by
  have e : ∃ y : P, coord y = fun k => coord z k + ℓ ^ s * algebraMap ℚ_[ℓ] Cl (b k) := exists_coord_eq (z := z) fun k => by
    rw [add_sub_cancel_left, nnnorm_ell_pow_mul]
    grw [show ‖b k‖₊ ≤ 1 from (b k).norm_le_one, mul_one]; exact inv_pow_mul_height_lt h l
  rw [nudge, dite_eq_left e, e.choose_spec]

theorem nudge_mem_disc (h : z ∈ region P ρ) (l : ρ < s) (b) : nudge z s b ∈ disc z ((ℓ : NNReal)⁻¹ ^ s) := fun k => by
  rw [coord_nudge h l, add_sub_cancel_left, nnnorm_ell_pow_mul]; exact mul_le_of_le_one_right' (b k).norm_le_one

theorem nudge_mem_region (h : z ∈ region P ρ) (l : ρ < s) (b) : nudge z s b ∈ region P ρ := by
  rwa [mem_region_iff_height, height_eq_of_mem_disc (inv_pow_mul_height_lt h l) (nudge_mem_disc h l b), ← mem_region_iff_height]

theorem has_nudge {𝕜 : Coef} (m : 𝕜.Has z) (h : z ∈ region P ρ) (l : ρ < s) (b) : 𝕜.Has (nudge z s b) := fun k => by
  rw [coord_nudge h l]; exact add_mem (m k) (mul_mem (pow_mem (natCast_mem ..) _) (Coef.algebraMap_mem ..))

def GenericAt (φ : P → ℝ) (r : ℝ) (y : P) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ y' ∈ disc y δ, |φ y' - r| ≤ ε

theorem GenericAt.eq {φ : P → ℝ} {r y} (h : GenericAt φ r y) : φ y = r :=
  eq_of_forall_dist_le fun ε p => let ⟨_, _, k⟩ := h ε p; k y fun _ => by simp

end SteinbergRankThree
