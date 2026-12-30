import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.AlmostEverywhere
import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.ModerateGrowth
import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.SquareIntegrable

namespace RamanujanBound.Cusp
open MeasureTheory Measure RamanujanBound.Statement Bounded

theorem moderateGrowthSuffices (n : ℕ) : ModerateGrowthSuffices n := fun _ _ _ _ _ _ ne c m left z ω s =>
  have ⟨_, G⟩ := grows_of_moderate m left ω
  exists_cuspForm G ne c left z s

theorem squareIntegrableSuffices (n : ℕ) : SquareIntegrableSuffices n := by
  rintro E _ _ _ ⟨rfl⟩ (μ : Measure (GA n E)) (_ : μ.IsHaarMeasure) _ _ ν _ _ _ v φ α ⟨ne, m, ⟨F, mF, sq, norm⟩, left, z, u, hecke⟩
  have e : ae μ = ae haar := (absolutelyContinuous_isHaarMeasure μ haar).ae_le.antisymm (absolutelyContinuous_isHaarMeasure haar μ).ae_le
  rw [e] at ne norm left z u hecke
  obtain ⟨s, G⟩ := exists_meanGrows mF sq norm
  have i := G.locallyIntegrable m
  obtain ⟨f, k, away, ne⟩ := exists_conv_ne_zero v i ne
  have c := k.continuous_conv i
  have inv (γ g) : conv f φ (global γ * g) = conv f φ g := (conv_left (by simpa only [one_mul] using left γ) g).trans (one_mul _)
  refine exists_cuspForm (G.conv k) ne c inv ((isCuspidal_iff c inv).2 fun j p q => k.constant_term i ?_) ?_
  · let := borel (AdeleClass E)
    have : BorelSpace (AdeleClass E) := ⟨rfl⟩
    obtain ⟨κ, _, e⟩ := exists_haar n E
    filter_upwards [z κ j p q, ae_constant_term m left j] with g a b
    rwa [e, b] at a
  · obtain ⟨ψ, e, u⟩ := exists_unramified m u
    rw [conv_congr e]
    refine ⟨isUnramified_conv away u, fun ϖ h j p q g => (k.cosetOp_conv (i.congr e) away u _ g).trans ?_⟩
    rw [← conv_congr (cosetOp_congr e _), conv_congr (φ := cosetOp _ φ) (hecke ϖ h j p q), ← conv_congr e]
    simp only [Bounded.conv, ← integral_const_mul, mul_smul_comm]

end RamanujanBound.Cusp
