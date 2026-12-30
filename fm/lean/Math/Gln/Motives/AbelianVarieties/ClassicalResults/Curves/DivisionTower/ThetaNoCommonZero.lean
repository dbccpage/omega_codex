import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Matrix Polynomial Filter Topology Real

variable (ℓ : ℕ) [Fact ℓ.Prime] (g r : ℕ)

theorem lNoZero : LNoZero ℓ g r := by
  intro C δ e period betti T M h z
  by_contra! hz
  have half (n : ℕ) : ∀ i, T.θ i ((2⁻¹ : ℝ) ^ n • z) = 0 := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      intro i
      obtain ⟨c, hc⟩ := h i ((2⁻¹ : ℝ) ^ (n + 1) • z)
      have two : 2 • ((2⁻¹ : ℝ) ^ (n + 1) • z) = (2⁻¹ : ℝ) ^ n • z := by
        rw [two_smul, ← add_smul]; congr 1; ring
      rw [two] at hc
      simp only [ih, mul_zero, Finset.sum_const_zero] at hc
      exact (pow_eq_zero_iff (by omega)).1 hc
  have lim : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n • z) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).smul_const z
    rwa [zero_smul] at this
  have lim' := ((T.isTheta none).differentiable.continuous.tendsto 0).comp lim
  rw [T.θ_zero, show T.θ none ∘ (fun n : ℕ => (2⁻¹ : ℝ) ^ n • z) = fun _ => 0 from funext fun n => half n none] at lim'
  exact one_ne_zero (tendsto_nhds_unique lim' tendsto_const_nhds)

end AbelianMotives.ClassicalResults₂.Curves
