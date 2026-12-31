import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SharpLowerBound
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoFactors

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Maass Filter Topology Numbers

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}

noncomputable def Test.count (X : Test v 0) (β : Profile G) (r : Root Ω G P) : ℝ := exc (X.space 0 ⊓ r.source) (X.rel 0 ⊔ r.rootRelations (X.frame 0) β) / r.unit

structure Counts (𝓛 : LeafFamily v) (u : ℕ → ℝ) (β : Profile G) (T : ℕ → Frame Ω G P) (Q : ℕ → Set Site) (d : ℕ) (q : ℝ) (r : ℕ → ℕ → ℕ → Root Ω G P) : Prop where
  hung (a b) : IsBoundedRootSequence v u Q (r a b)
  flat {a b} : Deep d a b → IsFlat 𝓛 𝓛.h u β (fun n _ => T n) (r a b)
  count {X κ} : NetsExactOnTests u 𝓛 β T X κ → (∀ n, Disjoint (Q n) (X n).sites) → ∃ F, IsCount d q F ∧
    ∀ a b, Deep d a b → Tendsto (fun n => (X n).count (u n • β) (r a b n) / κ n) (hyperfilter ℕ) (𝓝 (F a b))
  branch (k : ℕ) : ∃ B : ThinBranchSequence 𝓛 u, (∀ n, (B.b n).sites ⊆ Q n) ∧
    (∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∑ j, (((B.b n).leaf j).frame (B.k j)).width ≤ (k + ε) * u n) ∧
    ∀ X κ, NetsExactOnTests u 𝓛 β T X κ → (∀ n, Disjoint (Q n) (X n).sites) →
      Tendsto (fun n => (X n).count (u n • β) (r k k n) / κ n - (X n).count (u n • β) ((B.b n).toRoot B.k) / κ n) (hyperfilter ℕ) (𝓝 0)

end SteinbergRankThree.Picard.Modules
