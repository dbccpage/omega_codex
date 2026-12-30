import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems

namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {θ Λ : ℝ} (Y Z : Samp K P) (w : Weight P)

theorem mul_hullAt_le (y : ℝ) (t : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) (p : 0 ≤ y := by positivity) :
    y * Z.hullAt w θ Λ ≤ (Y * Z).hullAt w θ Λ + Λ * w fun z => (y - Y.rank z)⁺ * Z.rank z := by
  obtain ⟨N, A, M, B, _, _, S, -, n, a, m, b, rfl, rfl⟩ := exists_pair Z Y
  have e : lat M • lat N = _ := lat_smul_lat
  simpa only [mul_comm (sampledSystem₂ M B), sampledSystem_mul n a m b, hullAt_sampled, rank_sampledSystem, e, pow_unit, span_lat] using w.mul_hullAt_le_smul a b y θ Λ (lat M) (lat N)

theorem hullAt_spectator_mul (M : K.Sub Unit) (l : 0 ≤ Λ := by positivity) : (sampledSystem₂ M (fun _ => ⊥) * Z).hullAt w θ Λ = rk M * Z.hullAt w θ Λ := by
  obtain ⟨S, c, m⟩ := exists_on M
  obtain ⟨N, A, T, t, d, n, a, -, rfl⟩ := Z.exists_off c
  have := HasLim.of_on t a
  have e : lat M • lat N = _ := lat_smul_lat
  simpa only [sampled_mul_of_disjoint d m (fun _ => Class.bot _) n a, hullAt_sampled, e, pow_unit, span_lat, bot_sup_eq, inf_comm] using w.hullAt_smul a θ Λ (lat M) (lat N)

end RankTwoForms.Samp
