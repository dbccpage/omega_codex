import Gln.GaussianModel.RankTwo.TameSystems.Basic

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y : ∀ n, Sys (Ω n)}

theorem Order.IsCoveredByLineBundle.numLe (h : Order.IsCoveredByLineBundle 𝓕 X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓕.cls X ≼ 𝓕.cls Y := fun α a => by
  refine (eventually_const (f := 𝓕.slow)).1 ?_
  filter_upwards [h.slow, up_cls x, up_cls y, a.up, inter_up (α * 𝓕.cls X : 𝓕.Chow), inter_up (α * 𝓕.cls Y : 𝓕.Chow), x.slow, y.slow]
    with k ⟨Z, z, c⟩ ex ey a p q x y
  have := a.dot_mono (Covers.cls_le (𝓕 := 𝓕.scale k) c (y.rational.mul z.rational) x.rational)
  rw [cls_mul y.rational z.rational, cls_eq_zero (congrFun z.deg_eq), add_zero, ← ex, ← ey] at this
  simpa only [dot_apply, ← p, ← q, map_mul, upChow_coe] using this

end
end Maass.Varieties
