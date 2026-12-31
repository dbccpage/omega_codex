import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.PeriodSheafCohomology
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.Injectivity
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.LatticeTensorWeights
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.StableFreeLattice
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.SchemeTheoreticClosure
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.LatticeWeightsOfInjective

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem exists_hasWeights {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ_[p])} {d : ℕ} (h : IsVariety d f) (i : ℕ) :
    ∃ (r : ℕ) (ρ : PadicHodge.Γ p →* Matrix (Fin r) (Fin r) ℤ_[p])
      (b : Module.Basis (Fin r) ℚ_[p] ((EtaleCohomologyTheory.W p).H (bc f (algebraMap ℚ_[p] (PadicAlgCl p))) i)), Continuous ρ ∧
      (∀ g : PadicHodge.Γ p, LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull (galMap f (algebraMap ℚ_[p] (PadicAlgCl p)) (g : PadicAlgCl p →+* PadicAlgCl p)) i) =
        (ρ g).map (algebraMap ℤ_[p] ℚ_[p])) ∧
      ∀ k : ℕ, HasWeights (Finset.Ico (-i : ℤ) k) ((AinfSetting p).lat ρ k) :=
  SimpleWeightsOverQp.of_alpha IsModel.hasWeights IsModel.alpha_inj h i

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
