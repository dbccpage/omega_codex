import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Defs

namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Planes Leaf
open GaussianFoundations.Motives (Qbar)

variable {τ : Maass.Scale} {F : Lin} [Tensor F] {𝒜 : Polys τ F} {𝔸 : Type} [Zero 𝔸]

structure Cover.IsAt (Z : Cover 𝒜 𝔸) (a : 𝔸) (α : Qbar) {v : ℕ} (D : F.Map (Fin v) (Fin v)) : Prop where
  on_graph : On 𝒜.sites D.graph
  bijective : Function.Bijective D
  inf_le {d : ℕ} {m : ℝ} {x} : 0 < d → 0 ≤ m → m ≤ v → (∀ r < d, x ∈ Z.arc v a d r m) → D x ∈ 𝒜.kernel (Fin v) v α m
  quo {a' : 𝔸} {d r : ℕ} {m s : ℝ} {x y} : a' ≠ a → r < d → 0 ≤ m → 0 ≤ s → s + m ≤ v → D x ∈ 𝒜.kernel (Fin v) v α s →
    𝒜.quo (Fin v) ((Width.N τ).root α s) (D x) = D y → x ∈ Z.arc v a' d r m → y ∈ Z.arc v a' d r m

end RankTwoForms.Integers.Orbits
