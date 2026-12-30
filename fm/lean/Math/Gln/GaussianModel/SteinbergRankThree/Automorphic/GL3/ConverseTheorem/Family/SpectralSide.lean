import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Weights
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.TestFunction

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField Filter MvPolynomial Real

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)}

theorem Spectral.eventually_le_exp (A : ℝ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ D in atTop, A ≤ exp (ε * D) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h)).eventually_ge_atTop A

open Spectral Expansion in
theorem spectral_side (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) (hψ : IsChar p₀ ψ) {p₁ N : ℕ} (h₀ : Splits k p₀)
    (h₁ : Splits k p₁) (ne : p₀ ≠ p₁) (odd : Odd N) (hN : 3 ≤ N) (d : ℕ) (a : ℝ) {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ D : ℝ in atTop, ∃ (f : G k N → ℂ) (q : ℕ) (w : F.Form →₀ ℝ) (ζ : ℂ),
      exp (D / 2) ≤ q ∧ IsTest p₀ ψ 0 f ∧ flickerIntegral₂ f = 1 ∧ Tame d (exp D) f ∧ (∀ σ, 0 ≤ w σ) ∧
      (∀ σ ∈ w.support, F.IsRegular σ ∧ F.rank σ = N ∧ (Ideal.absNorm (F.cond σ)).primeFactors ⊆ {p₀, p₁} ∧
        Ideal.absNorm (F.cond σ) ≤ exp (2 * D) ∧ F.archConductor σ ≤ exp (D / c)) ∧
      ∀ B : Poly k, (∀ x ∈ B.vars, below x.1 ≠ p₀ ∧ below x.1 ≠ p₁) → HasDegreeLE (a * D) B →
        ‖period (poincare (cut q (act B f))) - ζ * mean F w B‖ ≤ mass B * exp (-c * D) := by
  obtain ⟨d₀, m, C, C0, weights⟩ := exists_weights hF hV hψ h₀ h₁ ne odd hN
  obtain ⟨C', test⟩ := exists_test hψ h₀ h₁ ne hN
  obtain ⟨m', ground⟩ := exists_ground hψ N (max d d₀)
  have prime₀ := prime_of_splits h₀
  have prime₁ := prime_of_splits h₁
  have c0 : 0 < c := by linarith
  obtain ⟨ε, ε0, ε1, ε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (2 * m' + 1) ≤ 1 ∧ ε * (6 * N) ≤ 1 / c :=
    ⟨min (1 / (2 * m' + 1)) (1 / c / (6 * N)), by positivity, (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  obtain ⟨l, hl⟩ := exists_nat_ge ((c + 1 + C' + m + (2 * N + 1) * a) / ε)
  rw [div_le_iff₀ ε0] at hl
  obtain ⟨J, ground⟩ := ground l
  obtain ⟨H₀, ground⟩ := eventually_atTop.1 ground
  filter_upwards [eventually_ge_atTop 0, eventually_le_exp H₀ ε0, eventually_le_exp (3 * N) ε0,
    eventually_le_exp (p₀ ^ (N * 2) * p₁) one_half_pos, eventually_le_exp (C' * C * 3 ^ J) one_pos,
    eventually_le_exp C' ε0] with D D0 D1 D2 D3 D4 D5
  have N3 : (3 : ℝ) ≤ N := mod_cast hN
  obtain ⟨h, low, up⟩ : ∃ h : ℕ, exp (ε * D) ≤ h ∧ 2 * h ≤ exp (ε * D) * exp (ε * D) :=
    ⟨_, Nat.le_ceil _, by nlinarith [Nat.ceil_lt_add_one (exp_pos (ε * D)).le]⟩
  obtain ⟨j, low', up'⟩ : ∃ j : ℕ, exp (D / 2) ≤ p₁ ^ j ∧ p₀ ^ (N * 2) * p₁ ^ j ≤ exp D := by
    obtain ⟨j, le, lt⟩ := exists_nat_pow_near (x := exp (D / 2)) (y := p₁) (one_le_exp (by positivity)) (mod_cast prime₁.one_lt)
    refine ⟨j + 1, lt.le, ?_⟩
    rw [pow_succ' _ j, ← mul_assoc]
    grw [le, D3, ← exp_add]
    exact exp_le_exp.2 (by linarith)
  have hq : (p₁ : ℝ) ^ j ≤ exp D := (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (mod_cast prime₀.one_le))).trans up'
  obtain ⟨φ, hφ, tame, small⟩ := ground (2 * h) (by have : H₀ ≤ h := mod_cast D1.trans low; omega) (even_two_mul h)
  obtain ⟨f, hf, one, tame', eq⟩ := test φ (isArch_of_isGround hφ) hφ.real hφ.integral
  obtain ⟨t, ht, eq⟩ := eq j
  obtain ⟨w, ζ, w0, hw, err⟩ := weights h J j _ φ (mod_cast D2.trans low) hφ (small.mono (le_max_right _ _) le_rfl)
  refine ⟨f, p₁ ^ j, w, t * ζ, mod_cast low', hf, one, (tame' _ _ tame).mono (le_max_left _ _) ?_, w0, fun σ hσ => ?_,
    fun B hB hy => ?_⟩
  · push_cast
    calc _ ≤ exp (ε * D) * (exp (ε * D) * exp (ε * D)) ^ m' := by gcongr
      _ ≤ _ := by simp only [← exp_add, ← exp_nat_mul]; exact exp_le_exp.2 (by nlinarith)
  · obtain ⟨reg, rank, dvd, arch⟩ := hw σ hσ
    have := prime₀.pos
    have := prime₁.pos
    refine ⟨reg, rank, fun p hp => ?_, ?_, arch.trans ?_⟩
    · obtain ⟨hp, d, -⟩ := Nat.mem_primeFactors.1 hp
      simpa using (hp.dvd_mul.1 (hp.dvd_of_dvd_pow (d.trans dvd))).imp (Nat.prime_eq_prime_of_dvd_pow hp prime₀)
        (Nat.prime_eq_prime_of_dvd_pow hp prime₁)
    · calc _ ≤ ((p₀ : ℝ) ^ (N * 2) * p₁ ^ j) ^ 2 := mod_cast Nat.le_of_dvd (by positivity) dvd
        _ ≤ exp D ^ 2 := by gcongr
        _ = _ := (exp_nat_mul D 2).symm
    · calc _ ≤ (exp (ε * D) * (exp (ε * D) * exp (ε * D))) ^ (2 * N) := by
            gcongr
            exact le_trans (by nlinarith) (mul_le_mul D2 up (by positivity) (by positivity))
        _ ≤ _ := by
            simp only [← exp_add, ← exp_nat_mul]
            exact exp_le_exp.2 (by push_cast; linear_combination D * ε2)
  · have := mass_nonneg B
    rw [eq B hB, mul_assoc, ← mul_sub]
    calc _ ≤ _ := norm_mul_le_of_le ht (err B _ hB hy)
      _ ≤ C' * exp D ^ C' * (C * 3 ^ J * exp D ^ m * (mass B * exp ((2 * N + 1) * (a * D)) * (exp (ε * D) ^ l)⁻¹)) := by
          gcongr; push_cast; linarith
      _ = mass B * (C' * C * 3 ^ J * (exp D ^ C' * exp D ^ m * exp ((2 * N + 1) * (a * D)) * (exp (ε * D) ^ l)⁻¹)) := by ring
      _ ≤ _ := by
          grw [D4]
          simp only [← exp_add, ← exp_nat_mul, ← exp_neg]
          gcongr
          linear_combination D * hl

end AutomorphicGLn.Family
