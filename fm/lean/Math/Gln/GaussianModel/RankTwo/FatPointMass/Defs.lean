import Gln.GaussianModel.RankTwo.FatPointMass.Hamming
import Gln.GaussianModel.RankTwo.GenericSurface.OverGroundField
import Gln.GaussianModel.RankTwo.GenericSurface.Basic

noncomputable section
namespace RankTwoForms.GenericSurface
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] (S : GenericSurface Ω)

def moving (z : SitedFieldEmbedding Ω k) : SitedFieldEmbedding Ω (Fun k) := (Fun.map (z.comp S.const.incl)).comp S.toFun

def HasMass : Prop := ∃ (C : ℕ) (v : Multiset Member), ∀ (k : Lin) [Tensor k] [Complete k] (T : Surf k) (z : SitedFieldEmbedding Ω k),
  S.surf.IsChange T (z.comp S.const.incl) → ∀ (K β : ℝ) (s : Multiset Member) (A), 2 ≤ K → K⁻¹ ≤ β → s.card ≤ K →
  (∀ m ∈ s, Lattices.size m.g ≤ K ∧ ∀ i, m.scale i ∈ Set.Icc K⁻¹ K) → sys ⊤ A = S.prod s →
  β * (1 - rk A) < exc (Fun.const k (z A)) (S.moving z A) → ∀ᶠ a in 𝓝[>] 0, ∀ᶠ n : ℕ in hyperfilter ℕ,
    letI H (r) := T.V.hull ((S.moving z).sysMap (S.prod v) ^ n * hamming ⊤ (Fun.const k (z A)) (S.moving z A) n r) (fun _ => a * n) (K ^ C * n ^ 2)
    H ⌈β * n⌉₊ + n ^ 2 / K ^ C ≤ H 0

end RankTwoForms.GenericSurface
