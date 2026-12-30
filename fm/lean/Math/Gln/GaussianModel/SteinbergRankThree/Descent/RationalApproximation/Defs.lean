import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.RankTwo.TameSystems.Defs
import Gln.GaussianModel.MaassForms.Variety.Main

noncomputable section

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

section
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] (𝓕 : Varieties Ω (Fin 2))

structure Full (X : ∀ n, Sys (Ω n)) : Prop where
  rational : 𝓕.Rational X
  pos : 0 < 𝓕.vol (𝓕.cls X)
  hull {Λ : ℝ} : 0 ≤ Λ → 𝓕.hull X Λ = min (𝓕.vol (𝓕.cls X)) Λ

structure BoxLike (Z : ∀ n, Sys (Ω n)) : Prop extends Full 𝓕 Z where
  vol : 𝓕.vol (𝓕.cls Z) = 𝓕.deg Z 0 * 𝓕.deg Z 1

structure Inverse (X Y Z : ∀ n, Sys (Ω n)) : Prop where
  left : 𝓕.Rational X
  right : 𝓕.Rational Y
  box : BoxLike 𝓕 Z
  sub : ∀ᶠ n in 𝓕.𝒰, (X n * Y n).IsSub (𝓕.const n) (Z n)
  share : Tendsto (fun n => (X n * Y n).rank / (Z n).rank) 𝓕.𝒰 (𝓝 1)
  le : 𝓕.cls Z ≼ 𝓕.cls X + 𝓕.cls Y

end

variable {Ω : Lin} [Tensor Ω]

def Sparse (E : SubField Ω) (N A : Ω.Sub Unit) (s ε : ℝ) : Prop := ∀ Y, E Y → A ≤ Y → exc N A - exc N Y ≤ s * exc Y A + ε

end SteinbergRankThree.Descent
