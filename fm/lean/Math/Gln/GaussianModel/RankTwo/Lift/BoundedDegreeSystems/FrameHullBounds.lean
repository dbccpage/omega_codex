import Gln.GaussianModel.RankTwo.Lift.Defs
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type}

def diagonal (a b k : ℝ) : ℝ := (a + b) * k ^ 2 / 2 - k ^ 3 / 3

namespace Amb
variable (N V : Amb K P) (w γ : Weight P) (𝒰 : Set (Set P)) (κ a b A H ε : ℝ)

def colen (X : K.Mod Unit) : ℝ := len N.source X / (κ * N.rank)

structure Hulls : Prop where
  lower {k θ X} : k ∈ Icc 0 H → k ≤ min a b → θ ∈ Icc 0 H → X ≤ N.source → N.source ≲ X →
    diagonal a b k + (a - k) * (b - k) * (θ - N.share w θ X) ≤ N.colen κ X + (a + b) * k * N.share γ k X + ε
  upper {U m k} : U ∈ 𝒰 → k ∈ Icc 0 H → k ≤ min a b → m ∈ Icc 0 k → ∃ I ≤ N.source, N.source ≲ I ∧ N.share (w.restrict U) m I ≤ ε ∧
    N.share γ k I ≤ ε ∧ N.colen κ I ≤ diagonal a b k + w.prob U * (a * b * m + diagonal a b (k - m) - diagonal a b k) + ε

structure Counts : Prop extends N.Hulls w γ 𝒰 κ a b H ε where
  generic : ∃ R, exc (span N.source) R ≤ (a * b + ε) * (κ * N.rank) ∧ w.share N.kernel R + γ.share N.kernel R ≤ ε * N.rank

def Maximum : Prop := ∀ U ∈ 𝒰, ∀ t ∈ Icc 0 H, ∀ X ≤ N.source, N.share γ (w.prob U * t) X ≤ N.share (w.restrict U) t X + ε

def Matches : Prop := ∀ ⦃k X J⦄, k ∈ Icc 0 H → k ≤ min a b → X ≤ N.source → N.source ≲ X → Lies V.sitesᶜ X → J ≤ (N * V).source →
  (N * V).source ≲ J → A * (diagonal a b k - N.colen κ X) ≤
    (a + b) * (len (X * V.source) J / (κ * (N * V).rank) + (a + b + A) * k * (N * V).share γ k J) + ε

end Amb
end RankTwoForms.Lift
