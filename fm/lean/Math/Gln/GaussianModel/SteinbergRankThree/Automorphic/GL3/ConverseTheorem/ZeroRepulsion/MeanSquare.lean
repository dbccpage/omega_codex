import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.IntervalsDualSums
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.LandauLemma

namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement Filter Real Zeros

theorem hasMeanSquares {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses) :
    HasMeanSquares F := fun K => by
  obtain ⟨r, hr, C, C0, H⟩ := exists_naive P K
  refine ⟨C + 1, ?_⟩
  filter_upwards [H, eventually_ge_atTop 1] with Y H Y1 τ hτ ε ⟨ε0, ε1⟩ T
  obtain ⟨conv, H⟩ := H τ hτ τ hτ
  obtain ⟨Z, _, h, E, H⟩ := H 0 (by rw [abs_zero]; linarith)
  obtain ⟨-, le, e⟩ := H (1 + ε : ℝ) (by
    rw [show (2 + (0 : ℝ) * Complex.I) = (2 : ℝ) by simp, Metric.mem_closedBall, Complex.isometry_ofReal.dist_eq, dist_eq, abs_le]
    constructor <;> linarith [hr.1])
  have s1 : 1 < ((1 + ε : ℝ) : ℂ).re := by simpa
  have S := Complex.hasSum_re (conv.summable s1).hasSum
  have term (n) : (shift (naive F τ τ) (1 + ε : ℝ) n).re = log (ResidueFieldSize n.1) * ‖F.seq τ n‖ ^ 2 * exp (-(1 + ε) * deg n) := by
    simp only [shift, naive, mangoldt, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  simp only [term] at S
  refine (sum_le_hasSum T (fun _ _ => by positivity) S).trans ?_
  have pos : 0 ≤ (Z.map fun ρ : ℂ => ((1 + ε : ℝ) - ρ)⁻¹).sum.re :=
    Multiset.sum_induction (fun z : ℂ => 0 ≤ z.re) _ (fun _ _ => add_nonneg) le_rfl <| Multiset.forall_mem_map_iff.2 fun ρ m => by
      rw [Complex.inv_re, Complex.sub_re]
      exact div_nonneg (by linarith [(E.mem ρ m).2.1]) (Complex.normSq_nonneg _)
  have one : (pole τ τ * (((1 + ε : ℝ) : ℂ) - 1)⁻¹).re = 1 / ε := by simp
  rw [← dir, e s1, Complex.add_re, Complex.sub_re, one]
  linarith [(Complex.re_le_norm _).trans le, log_nonneg Y1, show 0 ≤ C * (1 / ε) by positivity]

end AutomorphicGLn.Converse
