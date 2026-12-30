import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
set_option autoImplicit false
namespace SiegelEffective
variable {j R g : ℕ}
theorem LeR.lit {x : ℝ} (h : |x| ≤ 65536) : LeR j R x := LeR.num h
theorem Le.card2 (h : Le j R g) : Le (j + 2) R (Fintype.card (SiegelZilberPink.SymplecticIndex g × SiegelZilberPink.SymplecticIndex g)) := by
  simpa using (h.add h).mul (h.add h)
theorem Le.card4 (h : Le j R g) : Le (j + 3) R (Fintype.card ((SiegelZilberPink.SymplecticIndex g × SiegelZilberPink.SymplecticIndex g) × (SiegelZilberPink.SymplecticIndex g × SiegelZilberPink.SymplecticIndex g))) := by
  rw [Fintype.card_prod]; exact h.card2.mul h.card2
theorem exists_const_mul_pow_le_pow (C : ℝ) (k : ℕ) : ∃ c : ℕ, c = ⌈C⌉₊ + k ∧ ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  refine ⟨_, rfl, fun B hB => ?_⟩
  have h : C ≤ 2 ^ ⌈C⌉₊ := (Nat.le_ceil C).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (by norm_num) hB _)) (by positivity)
end SiegelEffective
