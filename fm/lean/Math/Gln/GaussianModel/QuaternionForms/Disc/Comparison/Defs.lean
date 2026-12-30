import Gln.GaussianModel.QuaternionForms.Statement.Discs
import Gln.GaussianModel.QuaternionForms.Disc.Defs

namespace QuaternionForms

variable {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}

def DiscComparison.Disc.Agrees (Δ : DiscComparison.Disc S) (Δ' : QuaternionForms.Disc S) : Prop := ∀ ⦃E : Type⦄ [VField E] [VComplete E] ⦃e : Const F →ᵣ 𝒪 E⦄ (x y : Point e),
  x.depth ≠ 0 → y.depth ≠ 0 → Δ.green x y = Δ'.green x y

end QuaternionForms
