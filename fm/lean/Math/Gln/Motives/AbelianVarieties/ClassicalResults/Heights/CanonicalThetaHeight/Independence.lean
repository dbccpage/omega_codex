import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.HeisenbergStoneVonNeumann

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Complex LatticeAveraging
open AppellHumbert₂ (E Period lat Theta Principal)
open scoped Real

theorem hAny (H : LHt) : ThetaHeightWellDefinedNonneg := by
  rintro g Ω b hΩ ⟨χ₀, φ₀, hχ₀, h₀, hφ₀, hb⟩
  refine ⟨(H (Fin 0) (Fin 0) _ b (hb 0 Fin.elim0 Fin.elim0)).1, fun χ φ hχ hφ m i s => ?_⟩
  obtain ⟨-, h2, -, h4, -⟩ := lShift g 1 Ω hΩ
  obtain ⟨c, a, rfl⟩ : ∃ (c : ℂ) (a : HomologyBasisIndex g → ℚ), φ = c • shift 1 (rat Ω a) φ₀ := by
    by_cases h : φ = 0
    · exact ⟨0, 0, by rw [h, zero_smul]⟩
    obtain ⟨a, ha⟩ := h4 χ₀ χ φ₀ φ one_pos hχ₀ hχ h₀ h (theta_one.1 hφ₀) (theta_one.1 hφ)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (lHeis g 1 Ω χ _ φ hΩ one_pos (tors_ne hχ) (sh_ne 1 _ h₀) ha (theta_one.1 hφ))
    refine ⟨c default, a, ?_⟩
    have h5 : (rat Ω fun i => (((default : HomologyBasisIndex g → Fin 1) i : ℕ) : ℚ) / (1 : ℕ)) = 0 := by
      rw [rat, ← map_zero Ω]; congr 1; funext i; simp
    rw [← hc, Fintype.sum_unique, h5]
    exact congrArg _ (sh_zero _ _)
  refine (H (Fin m) (Fin m) _ b (hb m i fun j => a + s j)).2.2.1 c _ fun j => ?_
  obtain ⟨ζ, -, hζ, h⟩ := h2 φ₀ a (s j)
  refine ⟨ζ, j, hζ, ?_⟩
  rw [mul_assoc, ← h]
  exact mul_assoc _ _ _

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
