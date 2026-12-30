import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.DenseOrbit
import Gln.GaussianModel.SteinbergForms.Model.FaithfulCoordinates

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable [Datum] {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction 𝔾 P] {S : Variety Ω 𝔾 P} (v : S.Var)

theorem proj_eq_one {k : Gd} (h : ∀ X : Ω.Sub Unit, v.field X → v.act k X = X) : Gd.proj k = 1 := by
  have c : Continuous Gd.real := LeafGroup.continuous_groupInclusion.comp (map_continuous realFactor.incl)
  refine Gd.real_eq_one <| ((Continuous.tendsto' (f := fun t => k * (Gd.real t * k⁻¹ * (Gd.real t)⁻¹)) (by fun_prop) 1 1 (by simp)).eventually
    v.eventually_eq_one).mono fun t e => mul_inv_eq_one.1 ?_
  simpa [mul_assoc] using congrArg Gd.proj <| e fun X x => by
    have y := v.act.mem (Gd.real t) x
    rw [v.act.mul_apply _ _ x, h X x, v.act.mul_apply _ _ x, v.act.mul_apply _ _ x, (v.functionStabiliser fun _ : Unit => y).inv_mem (fun _ => h _ y) (),
      ← v.act.mul_apply _ _ x, mul_inv_cancel, v.act.one_apply x]

theorem dense_orbit [IsRich Ω] {H : Set 𝔾} (h : v.toGround.HasForms H) : ∃ᶠ x in S.generic, ∃ u ∈ H, u • v.pt = x := h.frequently_orbit fun V c => by
  by_contra! all
  have le : ⊤ ≤ realFactor.U := le_realFactor_U le_top (c.image Gd.continuous_proj) fun r _ => (all (Gd.real r)).imp fun g => .imp_right fun e => by
    simpa [mul_inv_eq_one, eq_comm (a := r)] using v.proj_eq_one (k := Gd.real r * g⁻¹) fun X x => by
      rw [v.act.mul_apply _ _ x, e X x, ← v.act.mul_apply _ _ x, mul_inv_cancel, v.act.one_apply x]
  obtain ⟨r, -, e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1
    ((ArchimedeanGroup.toReal_eq_one (g := fun _ => .transvection zero_ne_one 1)).1 (realFactor_eq_one fun _ => le trivial) (Classical.arbitrary _))
  simpa [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, NeZero.ne m] using congr($e 0 1)

end SteinbergForms.Variety.Var
