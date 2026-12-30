import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.ClassSpace
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Defs

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω]

def Spans (k : SubField Ω) (ε : ℝ) (B W X : Sys Ω) : Prop :=
  ∃ (S : Set Site) (C N A M D J : Ω.Sub Unit), S.Countable ∧ On S C ∧ On S N ∧ On S A ∧ On Sᶜ M ∧ On Sᶜ D ∧
    sys C A = W ∧ sys N A = X ∧ sys M D = B ∧ C ≤ N ∧ k J ∧ M ⊓ C ⊔ J = M ⊓ N ∧ exc J (D ⊔ A) ≤ ε * (exc M D * exc N A)

namespace Family
variable {V : Variety Ω} (𝓕 : Family V)

structure IsPencil (W N : ℕ → Sys Ω) : Prop where
  right : 𝓕.Rational N
  sub : ∀ᶠ n in 𝓕.𝒰, (W n).IsSub V.const (N n)
  rank : ∀ᶠ n in 𝓕.𝒰, (W n).rank = (N n).rank
  size : ∀ᶠ n in 𝓕.𝒰, (W n).size = 2 * (W n).rank
  spans : ∃ (O B : ℕ → Sys Ω) (σ : ℝ), (∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, V.Width (O n) (ε * 𝓕.unit n)) ∧ 0 < σ ∧ 𝓕.HasShare B (O * N ^ 5) σ ∧
    𝓕.Rational B ∧ ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Spans V.const ε (B n) (W n) (N n)

structure IsCut (m : ℕ) (W X S : ℕ → Sys Ω) (σ : ℝ) : Prop where
  cut : ∀ δ > 0, ∀ᶠ n in 𝓕.𝒰, Hodge.IsCut V.const δ m (W n) (X n) (S n)
  share : Tendsto (fun n => (S n).rank / ((X n).rank * (W n).rank ^ m)) 𝓕.𝒰 (𝓝 σ)

end Family
end SteinbergRankThree.Hodge
