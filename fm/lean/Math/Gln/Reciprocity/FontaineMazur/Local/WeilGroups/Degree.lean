import Gln.Reciprocity.FontaineMazur.Local.Level

open NumberField

namespace FontaineMazurTheory.Local

variable {Ω : Type} [Field Ω] [CharZero Ω] {𝔔 : Ideal (𝓞 Ω)} {q i j : ℕ} {σ τ : Gal(Ω/ℚ)}

def IsFrobeniusPow (𝔔 : Ideal (𝓞 Ω)) (q j : ℕ) (σ : Gal(Ω/ℚ)) : Prop := ∀ x : 𝓞 Ω, σ⁻¹ • x - x ^ q ^ j ∈ 𝔔

theorem isFrobeniusPow_iff : IsFrobeniusPow 𝔔 q j σ ↔
    ∀ x : 𝓞 Ω, Ideal.Quotient.mk 𝔔 (σ⁻¹ • x) = Ideal.Quotient.mk 𝔔 x ^ q ^ j := by
  simp only [← map_pow, Ideal.Quotient.eq, IsFrobeniusPow]

theorem isFrobeniusPow_zero : IsFrobeniusPow 𝔔 q 0 σ ↔ σ ∈ 𝔔.inertia Gal(Ω/ℚ) := by
  rw [← inv_mem_iff]
  simp only [IsFrobeniusPow, pow_zero, pow_one]
  rfl

namespace IsFrobeniusPow

theorem mul (h : IsFrobeniusPow 𝔔 q i σ) (k : IsFrobeniusPow 𝔔 q j τ) : IsFrobeniusPow 𝔔 q (i + j) (σ * τ) := by
  rw [isFrobeniusPow_iff] at *
  intro x
  rw [mul_inv_rev, mul_smul, k, h, pow_add, pow_mul]

theorem pow (h : IsFrobeniusPow 𝔔 q j σ) (n : ℕ) : IsFrobeniusPow 𝔔 q (j * n) (σ ^ n) := by
  induction n with
  | zero => simp [IsFrobeniusPow]
  | succ n ih => exact pow_succ σ n ▸ ih.mul h

theorem of_mul (h : IsFrobeniusPow 𝔔 q i σ) (k : IsFrobeniusPow 𝔔 q (i + j) (σ * τ)) : IsFrobeniusPow 𝔔 q j τ := by
  rw [isFrobeniusPow_iff] at *
  intro x
  have := k (σ • x)
  rwa [mul_inv_rev, mul_smul, pow_add, pow_mul, ← h, inv_smul_smul] at this

theorem inv_mul_mem_inertia (h : IsFrobeniusPow 𝔔 q j σ) (k : IsFrobeniusPow 𝔔 q j τ) : σ⁻¹ * τ ∈ 𝔔.inertia Gal(Ω/ℚ) :=
  isFrobeniusPow_zero.1 (h.of_mul (by simpa using k))

theorem smul_mem_iff [𝔔.IsPrime] (h : IsFrobeniusPow 𝔔 q j σ) (pos : 0 < q) {x : 𝓞 Ω} : σ • x ∈ 𝔔 ↔ x ∈ 𝔔 := by
  have := isFrobeniusPow_iff.1 h (σ • x)
  rw [inv_smul_smul] at this
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, this, pow_eq_zero_iff (by positivity)]

end IsFrobeniusPow

end FontaineMazurTheory.Local
