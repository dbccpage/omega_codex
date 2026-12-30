import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.IntegralCharacteristics

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open IntegralThetaCharacteristics

theorem kSum_of (hC : CitedThetaStatements) (hP : KProduct) : TranslateProductsGenerateLevelSum := by
  obtain ⟨-, -, hS, hB, -⟩ := hC
  intro g a b τ w f ha hb hτ hf
  refine mem_of_dual hB (Nat.add_pos_left ha b) hτ (fun ξ hξ c => ?_) hf
  have h := th_indep hB (d := 1 * a * b * (a + b)) (by positivity) hτ
    (fun (μ : Fin g → Fin (a + b)) i => b * c i - a * (0 : Fin g → ℤ) i + (1 : ℕ) * a * b * (μ i : ℕ)) ?_
    (fun μ => ξ fun z => th (1 * (a + b)) (fun i => c i + (0 : Fin g → ℤ) i + (1 : ℕ) * a * (μ i : ℕ)) τ (z + w)) ?_
    fun _ => ⟨0, Nat.add_pos_left ha b⟩
  · simpa using h
  · intro μ μ' h
    funext i
    apply fin_eq_of_dvd
    have hab : (a : ℤ) * b ≠ 0 := by positivity
    rw [← mul_dvd_mul_iff_left hab]
    convert h i using 1
    · push_cast
      ring
    · push_cast
      ring
  · intro t
    rw [← dual_product hP one_pos ha hb hτ ξ c 0 w t]
    refine hξ _ ⟨w + b • t, w - a • t, _, _, ?_, ?_, ?_, rfl⟩
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast
      ring
    · rw [one_mul]
      exact cl_th hS ha hτ _ _
    · rw [one_mul]
      exact cl_th hS hb hτ _ _

end AbelianMotives.ClassicalResults₂.Cv
