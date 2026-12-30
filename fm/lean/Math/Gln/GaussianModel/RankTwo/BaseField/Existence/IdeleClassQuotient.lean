import Gln.GaussianModel.RankTwo.BaseField.Existence.Defs
import Gln.GaussianModel.RankTwo.Lattices.RayClasses

noncomputable section
namespace RankTwoForms.Datum.Chart
open GaussianFoundations Topology
variable {Y : Flow} {q : Ideles.Onto datum.F Y} (c : datum.Chart q)

def j (t : Posn) : Y := c.main (t.1, t.2.1) * c.ray (RayClass.equiv t.2.2)

theorem j_add (s t) : c.j (s + t) = c.j s * c.j t := by
  have := q.isMulCommutative
  rw [j, j, j, Commute.mul_mul_mul_comm (mul_comm' ..), ← c.main.map_add_eq_mul, ← c.ray.map_add_eq_mul]; rfl

@[simps! apply] def hom : Multiplicative Posn →* Y := .mk' (c.j ·.toAdd) fun _ _ => c.j_add ..

theorem j_zero : c.j 0 = 1 := c.hom.map_one
theorem j_nsmul (n : ℕ) (t) : c.j (n • t) = c.j t ^ n := c.hom.map_pow (.ofAdd t) n
theorem j_real (t) : c.j (t, 0) = Y.real t := by simp [j, c.main_real]

theorem pos_j (t) : Y.pos (c.j t) = t.1 := by rw [j, Y.pos_mul, c.pos_ray, c.pos_main, add_zero]

theorem j_frob (p : RayPrime) : c.j p.frob = q.map (Ideles.primeClass p.ideal) := by
  refine .trans ?_ (c.frob p.out)
  rw [p.norm_eq]
  exact congrArg (_ * c.ray ·) (funext fun _ => Int.cast_natCast _)

theorem surjective : Function.Surjective c.j := fun y => by
  have := q.isMulCommutative
  obtain ⟨r, e⟩ := c.bijective.2 y
  obtain ⟨t, e⟩ := QuotientGroup.eq.1 e
  exact ⟨(t.1, t.2, RayClass.equiv.symm r), (mul_comm' ..).trans (by simp [e])⟩

theorem isOpenEmbedding : IsOpenEmbedding c.j := by
  let e := (Homeomorph.prodAssoc ℝ (Fin datum.d → UnitAddCircle) RayClass).symm
  let f (x : _ × RayClass) := c.main x.1 * c.ray (RayClass.equiv x.2)
  have o r : IsOpenEmbedding (f ⟨·, r⟩) := (Homeomorph.mulRight (c.ray (RayClass.equiv r))).isOpenEmbedding.comp c.isOpenEmbedding_main
  refine .of_continuous_injective_isOpenMap (f := f ∘ e) ((continuous_prod_of_discrete_right.2 (o · |>.continuous)).comp e.continuous)
    ((injective_iff_map_eq_one c.hom).2 (Multiplicative.ofAdd.surjective.forall.2 fun ⟨t, u, r⟩ h => ?_))
    ((isOpenMap_prod_of_discrete_right.2 (o · |>.isOpenMap)).comp e.isOpenMap)
  change c.main (t, u) * c.ray (RayClass.equiv r) = 1 at h
  obtain rfl : r = 0 := RayClass.equiv.map_eq_zero_iff.1 (c.bijective.1 (QuotientGroup.eq.2 ⟨(t, u), by simpa using eq_inv_of_mul_eq_one_left h⟩))
  cases c.isOpenEmbedding_main.injective (a₁ := (t, u)) (a₂ := 0) (by simpa using h)
  rfl

end RankTwoForms.Datum.Chart
