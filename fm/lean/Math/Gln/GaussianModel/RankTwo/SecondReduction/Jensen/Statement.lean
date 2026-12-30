import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Defs
import Gln.GaussianModel.RankTwo.Leaf.Tube.DiscIntegralPolynomials

noncomputable section
namespace RankTwoForms.Leaf.Place
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Lattices

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (V : Place 𝓛.toFunctions K) (X : Marked 𝓛)

def factors (l : ℝ) (R : Fld → K.Sub Unit) : Prop := l = 1 ∧ ∃ ε ∈ Set.Ioo (0 : ℝ) 1, R = fun a : Fld => V.polys.kernel Unit 1 (datum.emb a) ε

def meanJets (m : ℕ) (t : ℚ) (g : G) (M M' : K.Mod Unit) : ℝ := len (M • V.polyLat m t) (M' • V.polyLat m t ⊔ sub (V.emb (X.jet g m))) / m

def Algebraic (r : ℝ) (D : ℕ → ℝ) : Prop := ∀ m > 0, ∀ t ≥ 0, ∀ 𝒰 : Ultrafilter ℝ, (𝒰 : Filter ℝ) ≤ atTop →
  Integers.Jensen.Bezout V.p 𝒰 V.factors X.sites (V.meanJets X m t) r (D m)

end RankTwoForms.Leaf.Place
