import Gln.Reciprocity.FontaineMazur.Primes.Sums
import Gln.Reciprocity.FontaineMazur.Primes.Frobenius
import Gln.Reciprocity.FontaineMazur.Primes.Chebotarev

open Real Filter Topology
open scoped BigOperators

namespace FontaineMazurTheory.Primes

theorem hasDensity_one : HasDensity (fun _ => 1) 1 (1 / 20) := by
  obtain ⟨L, _, _, _, _, -⟩ := NumberField.exists_isGalois_isSquare ℚ
  have := hasDensity_sum_mul (hasDensity_law_of_isSquare L) (sum_law_le_one L ·) (f := fun _ => 1)
    (by simp) (by simp)
  rw [Fintype.expect_const] at this
  exact this.congr (by simp) (by simp) ∅ fun p hp _ => by simp [sum_law L hp]

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]

theorem hasDensity_law (g : Gal(F/ℚ)) :
    HasDensity (law F · g) (Fintype.card Gal(F/ℚ))⁻¹ (1 / 20) := by
  classical
  obtain ⟨L, _, _, _, _, ⟨i⟩⟩ := NumberField.exists_isGalois_isSquare F
  let := i.toAlgebra
  let f (k : Gal(F/ℚ)) : ℝ := if k = g then 1 else 0
  have mean : 𝔼 σ : Gal(L/ℚ), f (AlgEquiv.restrictNormalHom F σ) = (Fintype.card Gal(F/ℚ) : ℝ)⁻¹ := by
    rw [expect_comp_of_surjective _ (AlgEquiv.restrictNormalHom_surjective L), Fintype.expect_eq_sum_div_card]
    simp [f]
  have := hasDensity_sum_mul (hasDensity_law_of_isSquare L) (sum_law_le_one L ·)
    (f := fun σ => f (AlgEquiv.restrictNormalHom F σ)) (by grind) (by rw [mean]; positivity)
  rw [mean] at this
  refine this.congr (law_nonneg F · g) (law_le_one F · g) (ramified F) fun p _ good => ?_
  rw [sum_law_mul_restrictNormalHom L good]
  simp [f]

theorem abs_sum_law_mul_sub_le : ∃ C > 0, ∀ (f : Gal(F/ℚ) → ℝ) (B X Y : ℝ), (∀ g, |f g| ≤ B) → 0 < X →
    X ≤ Y → |∑ p ∈ between X Y, log p / p * ∑ g, law F p g * f g - (𝔼 g, f g) * log (Y / X)| ≤
      C * B * X ^ (-(1 / 20) : ℝ) := abs_sum_mul_sub_le (hasDensity_law F)

theorem hasDensity_sum_law_mul {f : Gal(F/ℚ) → ℝ} (hf : ∀ g, f g ∈ Set.Icc 0 1) (pos : 0 < 𝔼 g, f g) :
    HasDensity (fun p => ∑ g, law F p g * f g) (𝔼 g, f g) (1 / 20) :=
  hasDensity_sum_mul (hasDensity_law F) (sum_law_le_one F ·) hf pos

theorem tendsto_tsum_law_mul (bad : Finset ℕ) {D : Gal(F/ℚ) → ℝ → ℝ} (hD : ∀ g, Continuous (D g))
    (hs : ∀ g, HasCompactSupport (D g)) :
    Tendsto (fun x => ∑' p : ℕ, if p ∈ bad then 0 else log p / p * ∑ g, law F p g * D g (x - log p))
      atTop (𝓝 (𝔼 g, ∫ u, D g u)) := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
  refine (tendsto_finsetSum _ fun g _ =>
    ((hasDensity_law F g).outside bad).tendsto_primeSum (hD g) (hs g)).congr fun x => ?_
  rw [← (hasSum_sum fun g _ => hasSum_of_hasCompactSupport _ (hs g) x).tsum_eq]
  congr with p
  by_cases hp : p.Prime <;> simp [hp, outside, law_of_not_prime, Finset.mul_sum, mul_assoc]

end FontaineMazurTheory.Primes
