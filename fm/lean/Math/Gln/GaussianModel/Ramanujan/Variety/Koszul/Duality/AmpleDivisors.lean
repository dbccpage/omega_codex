import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.LongExactSequence
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample
import Gln.GaussianModel.Ramanujan.Variety.Points.AssociatedPoints

namespace RamanujanBound.Variety

variable {k : Type} [CommRing k] {X : Variety k} [X.Projective] {M : X.Mod} {h : X.G}

theorem Coherent.eventually_shortExact_mul (hM : X.Coherent M) (hh : X.Ample h) : ∀ᶠ n : ℕ in Filter.atTop, ∃ t : X.Form, t.deg = n • h ∧
    X.ShortExact (M.mul t).hom ((M.twist t.deg).toQuot (M.mul t).hom.range).hom := by
  filter_upwards [hh.avoid (I := ⊤) hM.finite_associatedPoints_of_coherent (by simp) 0] with n ⟨a, ha, _, H⟩
  exact ⟨⟨_, a, ha⟩, zero_add _, .coker <| null_submodule.2 fun m (z : a • m = 0) => M.mem_torsion_of_regular H (z ▸ zero_mem _)⟩

end RamanujanBound.Variety
