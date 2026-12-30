import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.FiniteTestFunction
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.PoincareSeries.JacquetCuspidality
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.PoincareSeries.Unfolding

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {q : ℕ} {f f' φ : G k n → ℂ}

theorem poincare_add (_ : IsChar p₀ ψ) (hn : 3 ≤ n) (h : IsSeed ψ f) (h' : IsSeed ψ f') :
    poincare (f + f') = poincare f + poincare f' := by
  ext g
  refine Eq.trans ?_ (integral_add (Poincare.integrable (by omega) h g) (Poincare.integrable (by omega) h' g))
  exact integral_congr_ae (.of_forall fun x => (summable_cosets ⊤ h.compact _).tsum_add (summable_cosets ⊤ h'.compact _))

theorem derivs_poincare (_ : IsChar p₀ ψ) (hn : 3 ≤ n) (h : IsSeed ψ f) (L : List (Lie n)) :
    derivs L (poincare f) = poincare (derivs L f) := (Poincare.isSmooth (by omega) h).2 L

theorem IsArch.poincare_mem_cusp (hf : IsArch ψ f) (hψ : IsChar p₀ ψ) (h₀ : Splits k p₀) (hn : 3 ≤ n) (hq : ¬p₀ ∣ q) :
    poincare (f * simple ψ p₀ q) ∈ cusp k n := by
  have h := hf.isSeed (q := q) hψ hn fun e => hq (e ▸ dvd_zero _)
  obtain ⟨sm, der⟩ := Poincare.isSmooth (by omega) h
  have aut := Poincare.automorphic hψ h
  refine ⟨⟨sm, aut, fun L => ?_, fun r => Poincare.integral_radical_eq_zero hψ h₀ hq sm.cont aut fun a ha => ?_⟩,
    Poincare.fixed_scalars _⟩
  · obtain ⟨C, hC, s⟩ := (h.derivs L).compact
    obtain ⟨A, hA⟩ := (h.derivs L).bounded
    obtain ⟨M, -, le⟩ := Poincare.exists_norm_le (by omega) hC
    exact ⟨_, der L ▸ le _ s A hA⟩
  · rw [← poincare_right, hf.right_mul_simple hψ hn ha, poincare_smul]

theorem petersson_poincare_eq_zero (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (h : IsSeed ψ f) (hφ : φ ∈ cusp k n)
    (zero : ∀ g, f g ≠ 0 → whittaker ψ φ g = 0) : petersson (poincare f) φ = 0 :=
  Poincare.petersson_eq_zero hψ (by omega) h hφ zero

end AutomorphicGLn.Family.Spectral
