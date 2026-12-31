import Mathlib

open NumberField

namespace ReciprocityAllWeights.GaloisAwayFromEll.Twist

theorem sum_pow_eq {p f N w k r : ℕ} {m : ℤ} (hp : 0 < p) (hN : p ^ f = N) {T : ℂ} {α : Fin r → ℂ}
    (h : ((N : ℂ) ^ m) ^ k * T / (√p : ℝ) ^ (f * k * w) =
      ((Finset.univ.val.map fun i => α i * ((N : ℝ) : ℂ) ^ ((m : ℂ) - w / 2)).map (· ^ k)).sum) :
    T = ((Finset.univ.val.map α).map (· ^ k)).sum := by
  have N0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hN ▸ (pow_pos hp f).ne')
  have root : ((√p : ℝ) : ℂ) ≠ 0 := by simp [hp.ne']
  have half : (N : ℂ) ^ ((w : ℂ) / 2) = (√p : ℝ) ^ (f * w) := by
    have : (N : ℝ) ^ ((w : ℝ) / 2) = √p ^ (f * w) := by
      rw [← hN, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _), ← mul_div_assoc, Real.rpow_div_two_eq_sqrt _ (Nat.cast_nonneg _),
        ← Nat.cast_mul, Real.rpow_natCast]
    rw [← Complex.ofReal_pow, ← this, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [Complex.ofReal_natCast, Complex.cpow_sub _ _ N0, half, Complex.cpow_intCast, Multiset.map_map] at h
  simp only [Function.comp_def, mul_pow, Multiset.sum_map_mul_right] at h
  rw [Multiset.map_map]
  refine mul_right_cancel₀ (b := ((N : ℂ) ^ m / (√p : ℝ) ^ (f * w)) ^ k) (pow_ne_zero _ (div_ne_zero (zpow_ne_zero _ N0) (pow_ne_zero _ root))) (.trans ?_ h)
  rw [div_pow, ← pow_mul, mul_right_comm f]
  ring

theorem exists_frobenius {F Ω Ω' : Type} [Field F] [Field Ω] [Field Ω'] [Algebra F Ω] [Algebra F Ω'] (e : Ω ≃ₐ[F] Ω') {𝔭 : Ideal (𝓞 F)} {N : ℕ}
    {𝔓 : Ideal (𝓞 Ω')} [𝔓.IsMaximal] [𝔓.LiesOver 𝔭] {g : Gal(Ω'/F)} (h : ∀ x : 𝓞 Ω', g • x - x ^ N ∈ 𝔓) :
    ∃ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal ∧ 𝔔.LiesOver 𝔭 ∧ ∀ x : 𝓞 Ω, e.autCongr.symm g • x - x ^ N ∈ 𝔔 := by
  let f : 𝓞 Ω ≃ₐ[𝓞 F] 𝓞 Ω' := RingOfIntegers.mapAlgEquiv e
  have smul (x : 𝓞 Ω) : f (e.autCongr.symm g • x) = g • f x := RingOfIntegers.ext (e.apply_symm_apply (g (e x)))
  refine ⟨𝔓.comap f, inferInstance, inferInstance, fun x => Ideal.mem_comap.2 ?_⟩
  rw [map_sub, map_pow, smul]
  exact h (f x)

theorem mem_inertia {Ω : Type} [Field Ω] [CharZero Ω] {𝔔 : Ideal (𝓞 Ω)} {N : ℕ} {a b : Gal(Ω/ℚ)} (ha : ∀ x : 𝓞 Ω, a⁻¹ • x - x ^ N ∈ 𝔔)
    (hb : ∀ x : 𝓞 Ω, b • x - x ^ N ∈ 𝔔) : a⁻¹ * b⁻¹ ∈ 𝔔.inertia Gal(Ω/ℚ) := fun x => by
  have := 𝔔.sub_mem (ha (b⁻¹ • x)) (hb (b⁻¹ • x))
  rwa [sub_sub_sub_cancel_right, smul_inv_smul, ← mul_smul] at this

theorem inv_value {ℓ N : ℕ} [Fact ℓ.Prime] {u : ℤ_[ℓ]ˣ} (h : u.val = N) : (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (u⁻¹).val)⁻¹ = N := by
  rw [map_units_inv, inv_inv, h, map_natCast]

theorem smul_eq {ℓ r : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) (m : ℤ) (M : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) :
    M = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u.val)⁻¹ ^ m • ((u.val : ℚ_[ℓ]) ^ m • M) := by
  have e : algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (u.val : ℚ_[ℓ]) = algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u.val := rfl
  rw [← algebraMap_smul (PadicAlgCl ℓ) ((u.val : ℚ_[ℓ]) ^ m), map_zpow₀, e, smul_smul, ← mul_zpow,
    inv_mul_cancel₀ (u.isUnit.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).ne_zero, _root_.one_zpow, one_smul]

theorem sum_roots_map {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) (Q : Polynomial (PadicAlgCl ℓ)) (k : ℕ) :
    ((Q.map σ).roots.map (· ^ k)).sum = σ (Q.roots.map (· ^ k)).sum := by
  rw [(IsAlgClosed.splits Q).roots_map, map_multiset_sum, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, map_pow]

end ReciprocityAllWeights.GaloisAwayFromEll.Twist
