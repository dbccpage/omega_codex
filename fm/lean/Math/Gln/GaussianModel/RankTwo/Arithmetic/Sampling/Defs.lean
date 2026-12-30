import Gln.GaussianModel.RankTwo.Arithmetic.Defs
import Gln.GaussianModel.RankTwo.BaseField.OverIntegers

namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Integers Filter Topology

class Values : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} [Nonempty Θ.Over] (C : Closure Θ) (Q : Square Θ) [Q.Crossings]
    [Q.Kernels] [Q.Functions] [Q.Taylor] [Q.Reciprocity] (s : Finset C.Test) {ε : ℝ} {V : Set C.G} :
    0 < ε → V ∈ 𝓝 1 → ∃ (Z : Flow) (N : Cover Θ Z) (π : C.G →ₜ* Z) (τ : Cls → Z), Z.Lie ∧ Set.range π = {z | N.posn z = 0} ∧ (∀ g, π g = 1 → g ∈ V) ∧
      (∀ t, N.leg (t, 0) = Z.real t) ∧ (∀ x, N.leg x = N.leg (x.1, x.2.1, 0)) ∧ (∀ c, N.posn (τ c) = (0, 0, rayClass c)) ∧
      ∀ z : Z, ∃ r > 0, ∀ T ∈ s, ∃ c, ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, N.posn u = x.1.frob →
        ∀ t g k, dist (N.leg t * π g * τ t.2.2) (z * (π k * u * (π k)⁻¹)) < r → |T.value Q x t g k - c| ≤ ε

end RankTwoForms.Arithmetic
