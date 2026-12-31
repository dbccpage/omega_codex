import Gln.Reciprocity.AllWeights.PadicHodgeTheory.ToricChart.ExponentSplitting
import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.EdgeMap
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.ToricChart.TensorComparison
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.TopClass
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.ToricChart.SpanningClasses

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {d : ℕ} {R : Type} [CommRing R] [Algebra ℤ_[p] R] {T : Fin d → R}

theorem hasTwist_of_chart (h : Chart ℤ_[p] T) (q : ℕ) : HasTwist (-q : ℤ) (PointsCohomology p R q) := by
  refine ⟨2, fun n => ?_⟩
  obtain ⟨b, hb, ht⟩ := exists_torus_bridge (p := p) R q n
  obtain ⟨e, he, he₁⟩ := exists_torus_tensor (p := p) R (Sub d q) n
  obtain ⟨Ψ, hΨ, hx⟩ := Torus.exists_span (ι := io p) h n q
  refine Torus.tw_of (PointsCohomology p R q n) _ 2 (algebraMap (Ainf p) (IntegralBaseChange (io p) R)) _ (Torus.kill_pi (Sub d q) n) e he Ψ hΨ.1 hΨ.2 b hb
    (fun g x => pull ((padicAlgebraPoints p R).tw g) (twistReductionIdentity R g n) q x) ht fun g v => ?_
  choose r hr using fun J => Ideal.Quotient.mk_surjective (v J)
  obtain rfl : (fun J => Ideal.Quotient.mk _ (r J)) = v := funext hr
  obtain ⟨x, h0, h1, h2⟩ := hx r
  exact ⟨_, (congrArg Ψ (funext (he₁ r))).trans h2, Torus.pull_cmp (toricTowerModPowData (io p) T n) ((padicAlgebraPoints p R).tw g) (twistReductionIdentity R g n) (twistRoots T g) q ⟨x, h0⟩ _
    (ev_twist h.1 (Torus.cmp_spec h n q).1 x (fun γ => ∑ J, kappa J.e γ • r J) h1 (Torus.sum_kappa_smul r) g)⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
