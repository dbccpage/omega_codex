import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Parabolic
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Iwasawa

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n n' r s : ℕ} {H H' H'' S : Set (G k n)} {μ μ' ν : Measure (G k n)}
  {E : Type*} [NormedAddCommGroup E] {a : G k n}
  [IsImaginaryQuadratic k]

variable (k) in
theorem exists_lintegral_block (e : r + s = n) : ∃ c : ℝ≥0, 0 < c ∧
    (∀ F : G k n → ℝ≥0∞, Measurable F → (∀ κ ∈ real k n ⊓ Kmax k n, ∀ g, F (g * κ) = F g) →
      ∫⁻ g, F g ∂haarOn (real k n) = c * ∫⁻ h, ∫⁻ g, .ofReal (absDet g ^ (-(r / 2) : ℝ)) *
        (∫⁻ x : Fin s → Fin r → realAdeles k, F (block e h (.of fun i j => (x i j).1) g)) ∂haarOn (real k s) ∂haarOn (real k r)) ∧
    ∀ F : G k n → ℂ, Measurable F → Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) F → Integrable F (haarOn (real k n)) →
      letI Φ (p : G k r × G k s × (Fin s → Fin r → realAdeles k)) : ℂ :=
        (absDet p.2.1 ^ (-(r / 2) : ℝ) : ℝ) * F (block e p.1 (.of fun i j => (p.2.2 i j).1) p.2.1)
      Integrable Φ ((haarOn (real k r)).prod ((haarOn (real k s)).prod volume)) ∧
        ∫ g, F g ∂haarOn (real k n) = c * ∫ p, Φ p ∂(haarOn (real k r)).prod ((haarOn (real k s)).prod volume) := by
  obtain ⟨c, hc, h⟩ := Haar.exists_lintegral_parabolic e (unimodular_real k ·)
  refine ⟨c, hc, fun F hF inv => by rw [h F hF inv, Haar.lintegral_parabolic e hF]; rfl, fun F hF inv int => ?_⟩
  have same : ProbabilityTheory.IdentDistrib F F (haarOn (real k n)) (c • Haar.parabolic k e) := by
    refine ⟨hF.aemeasurable, hF.aemeasurable, Measure.ext_of_lintegral _ fun f hf => ?_⟩
    rw [lintegral_map hf hF, lintegral_map hf hF, lintegral_smul_measure]
    exact h _ (hf.comp hF) fun κ hκ g => congrArg f (inv κ hκ g)
  have m := (Haar.continuous_blockMap (k := k) e).measurable
  have int : Integrable F (Haar.parabolic k e) :=
    (integrable_smul_measure (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top).1 (same.integrable_iff.1 int)
  have w (g : G k s) (z : ℂ) : (Haar.blockWeight r g).toReal • z = (absDet g ^ (-(r / 2) : ℝ) : ℝ) * z := by
    rw [Haar.blockWeight, ENNReal.toReal_ofReal (Real.rpow_nonneg (absDet_pos g).le _), Complex.real_smul]
  have lt (g : G k s) : Haar.blockWeight r g < ∞ := ENNReal.ofReal_lt_top
  rw [Haar.parabolic, integrable_map_measure hF.aestronglyMeasurable m.aemeasurable,
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (.of_forall fun _ => lt _)] at int
  rw [same.integral_eq, integral_smul_nnreal_measure, Haar.parabolic, integral_map m.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => lt _)]
  simp only [w] at int ⊢
  exact ⟨int, Complex.real_smul⟩

end AutomorphicGLn.Family
