import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Defs

namespace SteinbergRankThree.Hodge.Polarised

open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {Ω : Lin} [Tensor Ω] (V : Polarised Ω) (X : Sys Ω) (d : ℝ)

def GrowthLe : Prop :=
  ∀ ε > 0, ∃ K > 1, ∀ᶠ w in atTop, ∀ᶠ p in V.pads w, (p.1 * X).hull V.const (p.2 * (K * w ^ 2)) ≤ p.2 * (w ^ 2 + 2 * w * (d + ε))

def OftenGrowthLe : Prop :=
  ∀ ε > 0, ∃ K > 1, ∀ᶠ w in atTop, ∃ᶠ p in V.pads w, (p.1 * X).hull V.const (p.2 * (K * w ^ 2)) ≤ p.2 * (w ^ 2 + 2 * w * (d + ε))

variable {V X d} in
theorem GrowthLe.often (h : V.GrowthLe X d) : V.OftenGrowthLe X d := fun ε e => (h ε e).imp fun _ h => ⟨h.1, by
  filter_upwards [h.2, eventually_gt_atTop 0] with w h p
  have := V.pads_neBot p
  exact h.frequently⟩

end SteinbergRankThree.Hodge.Polarised
