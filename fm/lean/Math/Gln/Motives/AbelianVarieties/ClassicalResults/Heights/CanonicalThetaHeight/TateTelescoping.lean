import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.WeilHeights
import Mathlib.RingTheory.Valuation.LocalSubring

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open NumberField

theorem mem_algebraicComplexNumbers_of_system {ι α : Type} [Finite ι] [Fintype α] {M r : ℕ} (hr : 0 < r) (z : ι → ℂ) (γ : ι → α → AlgebraicComplexNumbers)
    (s : ι → α → Fin M → ι) (h : ∀ i, z i ^ (M + r) = ∑ a, γ i a * ∏ j, z (s i a j)) (i : ι) : z i ∈ AlgebraicComplexNumbers := by
  by_contra hi
  have hi' : z i ∉ (integralClosure ℚ ℂ).toSubring := fun h => hi (mem_algebraicClosure_iff'.2 h)
  obtain ⟨V, hV, hz⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hi'
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => V.valuation (z i)
  have one : 1 < V.valuation (z m) := (not_le.1 fun h => hz ((V.valuation_le_one_iff _).1 h)).trans_le (hm i)
  have le : V.valuation (z m) ^ (M + r) ≤ V.valuation (z m) ^ M := by
    rw [← map_pow, h]
    refine V.valuation.map_sum_le fun a _ => ?_
    have g : V.valuation (γ m a) ≤ 1 := (V.valuation_le_one_iff _).2 (hV (isIntegral_algebraicComplexNumbers _))
    rw [map_mul, map_prod]
    refine (mul_le_of_le_one_left' g).trans ((Finset.prod_le_prod' fun j _ => hm (s m a j)).trans ?_)
    simp
  exact absurd (pow_lt_pow_right₀ one (show M < M + r by omega)) (not_lt.2 le)

theorem lTele : TateTelescoping := by
  intro ι κ α _ _ _ x c M r b hr hc h
  obtain ⟨c₀, γ, e, hγ⟩ := (ht_iff c b).1 hc
  choose ζ k s hζ h using h
  choose η hη eη using fun i a => (hζ i a).exists_algebraicComplexNumbers_of_root
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rcases eq_or_ne c₀ 0 with rfl | h₀
  · refine (ht_iff _ _).2 ⟨0, 0, fun i => ?_, ?_⟩
    · have := h i
      simp only [e, zero_mul, mul_zero, Finset.sum_const_zero] at this
      rw [zero_mul]
      exact pow_eq_zero_iff (by omega) |>.1 this
    · rw [absLogHeight_zero]
      exact div_nonneg (add_nonneg ((absLogHeight_nonneg γ).trans hγ) (Real.log_natCast_nonneg _)) hr'.le
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq c₀ hr
  have l₀ : l ≠ 0 := by
    rintro rfl
    exact h₀ (by rw [← hl, zero_pow hr.ne'])
  have sys : ∀ i, (x i / l) ^ (M + r) = ∑ a, (η i a * γ (k i a) : AlgebraicComplexNumbers) * ∏ j, x (s i a j) / l := fun i => by
    rw [div_pow, h, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, e, ← hl, ← eη]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
    ring
  let z : ι → AlgebraicComplexNumbers := fun i => ⟨x i / l, mem_algebraicComplexNumbers_of_system hr _ _ s sys i⟩
  have sys' : (fun i => z i ^ (M + r)) = fun i => ∑ a, η i a * γ (k i a) * ∏ j, z (s i a j) := by
    funext i
    apply Subtype.ext
    push_cast
    simpa [z] using sys i
  refine (ht_iff _ _).2 ⟨l, z, fun i => (mul_div_cancel₀ _ l₀).symm, ?_⟩
  have h₁ := absLogHeight_pow z (M + r)
  have h₂ := absLogHeight_sum_le fun p : ι × α => η p.1 p.2 * γ (k p.1 p.2) * ∏ j, z (s p.1 p.2 j)
  have h₃ := absLogHeight_mul_le (fun p : ι × α => η p.1 p.2 * γ (k p.1 p.2)) fun p => ∏ j, z (s p.1 p.2 j)
  have h₄ := absLogHeight_root_mul_le (fun p : ι × α => η p.1 p.2) (fun p => γ (k p.1 p.2)) fun p => hη _ _
  have h₅ := absLogHeight_comp_le (fun p : ι × α => k p.1 p.2) γ
  have h₆ := absLogHeight_prod_comp_le z fun p : ι × α => s p.1 p.2
  rw [sys'] at h₁
  rw [h₁] at h₂
  rw [le_div_iff₀ hr']
  push_cast at h₂
  linarith

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
