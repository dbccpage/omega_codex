import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.ChoiceOfFibres

open Real Discrete

namespace FontaineMazurTheory.DeRham.Moving

theorem exists_areFibres : ∃ k : ℕ, 0 < k ∧ ∀ {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} [Registers G]
    {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)}
    {Q} {γ : ℝ} {E B} {t : Tensor E G.toBundle B} {S}, IsGaloisCurve V Q γ t S → ∀ (ρ : Gal(F/ℚ) →* LocalPerm)
    {ε H ω b₀ : ℝ}, 0 < ε → k * ε ≤ 1 → 1 ≤ H → 0 < ω → ω * (γ * H / ε) ^ k ≤ b₀ →
    ∃ Φ, AreFibres V ρ t S ε (ε ^ k) H ω b₀ Φ := by
  obtain ⟨C, fibres⟩ := exists_hasFibres_of_galois
  obtain ⟨k, hk⟩ := exists_nat_ge (1000 + 2 * C + 2 * edgeConstant)
  have C₀ := C.cast_nonneg (α := ℝ)
  have edge := edgeConstant_pos
  have big : 1000 ≤ k := by rify; linarith
  refine ⟨k, by omega, fun {Λ P G _ F _ _ _ V Q γ E B t S} curve ρ {ε H ω b₀} ε₀ kε one ω₀ low => ?_⟩
  have two := curve.two_le
  have ε₁ : ε ≤ 1 / 1000 := by nlinarith
  have εZ : ε⁻¹ ≤ γ * H / ε := by rw [← one_div]; gcongr; nlinarith only [two, one]
  have le : γ * H ≤ γ * H / ε := le_div_self (by positivity) ε₀ (by linarith)
  generalize γ * H / ε = Z at low εZ le
  have γZ : γ ≤ Z := by nlinarith only [two, one, le]
  have HZ : H ≤ Z := by nlinarith only [two, one, le]
  have kZ : k ≤ Z := le_trans (by rwa [← one_div, le_div_iff₀ ε₀]) εZ
  have Z₁ : 1 ≤ Z := by linarith
  have Zε : Z⁻¹ ≤ ε := inv_le_of_inv_le₀ ε₀ εZ
  have ZM : Z ≤ Z ^ 34 := le_self_pow₀ Z₁ (by norm_num)
  have e : exp 1 ≤ Z := by linarith [exp_one_lt_three]
  have anti {i j : ℕ} (h : i ≤ j) : ε ^ j ≤ ε ^ i := pow_le_pow_of_le_one ε₀.le (by linarith) h
  have small (i : ℕ) : ε ^ i ≤ 1 := pow_le_one₀ ε₀.le (by linarith)
  rw [← exp_log ω₀] at low ⊢
  generalize log ω = w at low
  have setup : Setup V Q ρ t S γ (ε ^ 4) (ε ^ 17) w (exp w / Z ^ 35) b₀ ⌈Z ^ 40⌉₊ := by
    refine curve.setup (by positivity) (anti (by norm_num)) (small _) (by positivity) ?_ (le_trans ?_ low)
    · grw [exp_add, small 17, e, ← Nat.le_ceil, ← Zε]
      apply le_of_eq; field_simp
    · have h₁ : (⌈Z ^ 40⌉₊ : ℝ) ≤ Z * Z ^ 40 := by
        grw [Nat.ceil_le_two_mul (by linarith [one_le_pow₀ (n := 40) Z₁])]; gcongr; linarith
      have h₂ : 14 + 2 * γ + 2 * edgeConstant ≤ Z * Z := by nlinarith only [hk, kZ, γZ, edge, C₀]
      grw [exp_add, e, h₁, h₂, ← pow_le_pow_right₀ Z₁ (show 44 ≤ k by omega)]
      linarith only
  refine setup.exists_areFibres (M := Z ^ 34) (fibres curve.hasCurve two curve.ramified_le curve.discr_le) one (by linarith)
    (γZ.trans ZM) (HZ.trans ZM) (by grw [← Zε]; apply le_of_eq; ring) (by positivity) ?_ ?_ ?_ ε₀ (by linarith) (by positivity)
    ((anti (show 84 ≤ k by omega)).trans_eq (by ring))
  · grw [log_le_self (by positivity), γZ.trans ZM, show (C : ℝ) ≤ Z / 2 by linarith]
    apply le_of_eq; field_simp; ring
  · nlinarith only [ε₁, pow_pos ε₀ 16]
  · nlinarith only [ε₁, pow_pos ε₀ 2, pow_pos ε₀ 3]

end FontaineMazurTheory.DeRham.Moving
