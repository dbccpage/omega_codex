import Gln.GaussianModel.MaassForms.Variety.Cut.Defs
import Gln.GaussianModel.MaassForms.Variety.StableHull.Defs
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Defs

namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Filter

def Rigid {Ω : Lin} [Tensor Ω] (k : SubField Ω) (S : Set Site) (M : Ω.Sub Unit) (value : Ω.Sub Unit → Ω.Sub Unit → Ω.Sub Unit) (μ η : ℝ)
    (Z G H : Sys Ω) : Prop :=
  ∃ (T : Set Site) (N A W K K' R : Ω.Sub Unit), (sys N A = Z ∧ sys W K = G ∧ sys W K' = H) ∧
    (On Sᶜ R ∧ Disjoint S T ∧ On T N ∧ On T A ∧ On (S ∪ T)ᶜ W ∧ On (S ∪ T)ᶜ K ∧ On (S ∪ T)ᶜ K') ∧
    (W ⊓ K ≤ K' ∧ k R ∧ R ≤ N ⊓ W) ∧ exc (N ⊓ (W ⊓ K)) (A ⊔ R) ≤ η * (Z.rank * H.size) ∧
    exc (M ⊓ R) (value N A ⊔ K') ≤ η * μ * (Z.rank * H.size)

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2))

structure IsBlock (a : Fin 2) (ε M : ℝ) (w t : ℕ) (G H : ∀ n, Sys (Ω n)) : Prop where
  pos : 0 < w
  width : w ≤ M
  thin : t ≤ ε * w
  «over» : 𝓕.Over G
  rational : 𝓕.Rational H
  upper (i) (m : ℕ) : 𝓕.upper (H ^ m) i (m * (((Pi.single a 1 : Fin 2 → ℝ) i + ε) * w)) ≤ M * √m
  size : ∃ C : ℝ, ∀ᶠ n in 𝓕.𝒰, (H n).size ≤ C * (H n).rank
  rank : ∀ᶠ n in 𝓕.𝒰, (G n).rank ≤ (1 + ε) * (H n).rank
  cut {D V j F} : M ≤ D → 𝓕.Box V (Pi.single a D) → 𝓕.Timed V j (w / D) → 𝓕.Box F (fun _ => t) →
    ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, 𝓕.HasCut V j (1 - ε) (T.sys * F * G)

end RankTwoForms.Tails
