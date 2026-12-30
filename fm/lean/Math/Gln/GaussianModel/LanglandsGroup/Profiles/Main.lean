import Gln.GaussianModel.LanglandsGroup.Profiles.LetterProfiles
import Gln.GaussianModel.Foundations.Motives.Crossings.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Rules MeasureTheory Set Profiles
open Zeros (Energy Spectrum)

variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z}

theorem Profiles.Gauge.exists_margins (Q : Gauge Z) (G : S.Gives 𝓔) : ∃ k : ℕ, ∀ {A : Type} {Ψ : A → Z → ℝ} {δ : ℝ} (j : ℕ), 3 ≤ j → (2 ^ j)⁻¹ ≤ δ →
    (∀ y, mass (Ψ y) = 1) → (∀ y, Q.Gentle (2 ^ j) (Ψ y) ∧ 𝓔.Fin (Ψ y) ∧ 𝓔.E (Ψ y) ≤ 2 ^ j) → ∃ M : Margins 𝓔 Ψ δ, M.e = k * j := by
  obtain ⟨k, z, thin⟩ := Q.exists_thin G
  refine ⟨3 * (k + 1) * (k + 1), fun {A Ψ δ} j big d one h => ?_⟩
  obtain ⟨x, e⟩ : ∃ x : ℝ, 2 ^ j = x⁻¹ := ⟨_, (inv_inv _).symm⟩
  have p : 0 < x := inv_pos.1 (by rw [← e]; positivity)
  have eight : 8 ≤ x⁻¹ := e ▸ le_trans (by norm_num) (pow_le_pow_right₀ one_le_two big)
  have l : x ≤ 8⁻¹ := le_inv_of_le_inv₀ (by norm_num) eight
  simp only [e, inv_inv] at d h
  have cube : x ^ 3 ≤ x * 8⁻¹ ^ 2 := by rw [pow_succ']; gcongr
  have five : 5 * x ^ 3 * x⁻¹ ≤ δ := le_trans (by field_simp; linarith) d
  have r : x ^ 3 ∈ Ioc 0 (1 / 2) := ⟨by positivity, by linarith⟩
  have b : (x ^ 3) ^ k ≤ x ^ 3 := pow_le_of_le_one r.1.le (by linarith) z.ne'
  have r' : x ^ 3 * (x ^ 3) ^ k ∈ Ioc 0 (1 / 2) := ⟨by positivity, (mul_le_of_le_one_right r.1.le (by linarith)).trans r.2⟩
  obtain ⟨β, t, m, f, E⟩ := thin _ r _ ⟨by positivity, le_rfl⟩
  obtain ⟨α, t', m', f', -⟩ := thin _ r' _ ⟨by positivity, le_rfl⟩
  choose χ c₁ c₂ c₃ c₄ _ using fun y => (h y).1.exists_margin t (by linarith) r.2 five
  choose φ p₁ p₂ p₃ _ p₄ using fun y => (h y).1.exists_margin (η := δ * mass β) t' (by linarith) r'.2 (by grw [m, ← five]; linarith)
  refine ⟨⟨fun y => (h y).2.1, β, t.bump, f, (t.pos · |>.trans_le r.2), ((2 ^ j) ^ 3) ^ k, by positivity, by simp [m, e], by linarith, ?_,
    χ, c₁, c₂, fun y => one y ▸ c₃ y, c₄, φ, p₁, p₂, fun y => one y ▸ p₃ y, α, t'.bump, f', (t'.pos · |>.trans_le r'.2), p₄,
    ((2 ^ j) ^ 3) ^ (k + 1), j * 3 * (k + 1) * (k + 1), by positivity, ?_, m' ▸ pow_lt_one₀ r'.1.le (by linarith [r'.2]) z.ne', fun y => ?_⟩, by ring⟩
  · have := t.bump.comass_le fun z h => exp_le_of_abs (t.pos h) r.2
    linarith [mul_le_mul_of_nonneg_right (show 3 * x ^ 3 ≤ δ by linarith) (mass_nonneg t.bump.profile), m ▸ E]
  · simp only [m', pow_mul, Nat.cast_pow, Nat.cast_ofNat, e, ← pow_succ', inv_pow]
    rw [pow_succ _ k (M := ℝ)]; field_simp
  · have := (h y).1.bump.comass_le (c := 3) fun z k => (Real.exp_le_exp.2 ((h y).1.pos k).2.le).trans Real.exp_one_lt_three.le
    calc _ ≤ x ^ 3 * 3 + x⁻¹ := by grw [m, this, one, (h y).2.2, b, mul_one]
      _ ≤ x⁻¹ ^ 2 := by nlinarith only [eight, r.2]
      _ = x * (x ^ 3) ^ k * (x⁻¹ ^ 3) ^ (k + 1) := by simp only [inv_pow, pow_succ _ k]; field_simp
      _ ≤ _ := by push_cast [m, e]; gcongr

theorem moderate_of_gives (G : S.Gives 𝓔) (lie : Z.Lie) : Moderate 𝓔 := by
  obtain ⟨Q⟩ := nonempty_gauge lie
  obtain ⟨k, H⟩ := Q.exists_margins G
  obtain ⟨K, W⟩ := Q.exists_word_le G
  obtain ⟨a, big⟩ := pow_unbounded_of_one_lt K one_lt_two
  refine ⟨Q.letters, k * (a + 12), fun n p δ ⟨q, l⟩ => ?_⟩
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 p
  have le : (n : ℝ) ≤ n / δ := le_div_self n.cast_nonneg q l
  obtain ⟨i, lo, hi⟩ := exists_nat_pow_near (one.trans le) one_lt_two
  obtain ⟨M, e⟩ := H (δ := δ) (a + (i + 1) * 6) (by omega)
    (inv_le_of_inv_le₀ q (le_trans (by grw [← hi, ← one, one_div]) (pow_le_pow_right₀ (m := i + 1) one_le_two (by omega))))
    (Q.letters.mass_word · p) fun y => W n p y _ (by grw [big, le, hi, ← pow_mul, ← pow_add])
  refine ⟨M, ?_⟩
  have h := Real.log_le_log (by positivity) lo
  rw [Real.log_pow] at h
  push_cast [e, mul_assoc]; gcongr
  nlinarith [Real.log_two_gt_d9, i.cast_nonneg (α := ℝ), mul_nonneg a.cast_nonneg (Real.log_nonneg (one.trans le))]

variable {L D : Lin} [World L] [World D] [Sheaves D] [Places D]

theorem _root_.GaussianFoundations.Curve.Arithmetic.moderate {c : Curve D Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] (h : c.Arithmetic) (lie : Z.Lie) :
    Moderate c.square.energy :=
  have := Zeros.riemann GaussianFoundations.Main.riemann
  (Crossings.arith h).solved.elim fun _ s => moderate_of_gives s.gives lie

theorem _root_.GaussianFoundations.Integers.Realisation.moderate [HasCopies L] {Θ : Integers.Theta L} {N : Integers.Cover Θ Z} (R : Integers.Realisation N D)
    [MovingDivisors R.curve] [Graphs R.curve] [GraphBoxes R.curve] (lie : Z.Lie) : Moderate R.curve.square.energy :=
  (R.arithmetic lie).moderate lie

end LanglandsGroupTheory
