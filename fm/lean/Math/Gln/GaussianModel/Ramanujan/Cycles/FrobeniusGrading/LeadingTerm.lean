import Gln.GaussianModel.Ramanujan.Cycles.Degree.Multiplicity
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Pullback
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties
import Gln.GaussianModel.Ramanujan.Variety.Smooth.AbsoluteFrobenius
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.FrobeniusPowers

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test
variable {k : Type} [Field k] {X Y : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ}
  {ρ : Representation ℂ Γ M} {p : ℕ} [CharP k p] [Fact p.Prime] {j : ℕ} {x : X.Point} {y : Y.Point}

namespace Map
variable (f : Map Y X)

def index (y : Y.Point) : ℕ := y.mult (Y.A ⧸ (f.pt y).ideal.map f.ring)

theorem mult_pull_quot (I : Ideal X.A) : y.mult (f.Pull (X.A ⧸ I)) = y.mult (Y.A ⧸ I.map f.ring) :=
  Point.mult_congr (letI := f.ring.toAlgebra; (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Y.A I).symm.toLinearEquiv)

theorem index_eq_one (h : (f.pt y).ideal.map f.ring = y.ideal) : f.index y = 1 := by rw [index, h, Point.mult_sheaf]

end Map

variable (C) in
def Covering.frobenius : C.Hom C := ⟨X.frobenius p 1, by simp, by simp⟩

variable [X.Projective] [Y.Projective]

theorem index_frobenius [X.Integral] [IsRegularLocalRing x.Ring] : (X.frobenius p 1).index x = p ^ (X.dim - x.dim) := by
  have e : (x.ideal.map (X.frobenius p 1).ring).map (algebraMap X.A x.Ring) = (IsLocalRing.maximalIdeal x.Ring).map (frob x.Ring p 1) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map]
    congr 1; ext; simp
  rw [Map.index, frobenius_pt, Point.mult, Point.length_quot, e, RegularLocal.length_frob x.Ring p 1 (d := X.dim - x.dim)
    (by rw [IsLocalization.AtPrime.ringKrullDim_eq_height x.ideal, x.height_eq]; rfl), pow_one]; rfl

namespace Covering
variable [C.Smooth]

theorem Smooth.regularAlong : X.RegularAlong C.I := (Smooth.out (C := C)).regular

theorem Hom.pull_gen_sub (f : D.Hom C) (s : Finset Y.Point) (flat : f.FlatOn (s ∩ D.Z)) (hs : ∀ y ∈ s, f.pt y = x ∧ y.dim = j)
    (d : ∀ y, x ≤ f.pt y → y ∉ s → y.dim < j) (m : M) : f.pull (C.gen ρ x m) - ∑ y ∈ s, f.index y • D.gen ρ y m ∈ D.below ρ j := by
  by_cases z : x ∈ C.Z; swap
  · rw [gen_of_notMem z, Finset.sum_eq_zero fun y hy => by rw [gen_of_notMem (by rwa [f.mem_Z, (hs y hy).1]), smul_zero]]
    simp
  have o := x.over.on_dom (mem_dom_spread (ρ := ρ) z m)
  have a := f.pull_sub_mem_below (j := j) o <| f.rightExact.acyclic_of_injOn
    (flat.mono (T := {y | f.pt y ∈ X.supp x.sheaf ∧ j ≤ y.dim})
      fun y h => ⟨by_contra fun n => (d y (x.over.on.supp h.1) n).not_ge h.2, f.mem_Z.2 (o.supp h.1).1⟩) _
  have b := of_sub_sum (V := f.toMap.pull x.sheaf) ((f.finOn_tor o).each 0) s (fun y hy => (hs y hy).2)
    fun y hy => d y (x.over.on.supp (f.supp_pull_subset _ hy))
  convert add_mem a b using 1
  rw [sub_add_sub_cancel, gen_eq_of z]
  refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
  obtain rfl := (hs y hy).1
  rw [Function.comp_apply, spread_self z, Map.index, ← f.mult_pull_quot]

theorem frobenius_gen_sub [X.Integral] (x : X.Point) (m : M) :
    C.frobenius.pull (C.gen ρ x m) - (p ^ (X.dim - x.dim) : ℂ) • C.gen ρ x m ∈ C.below ρ x.dim := by
  by_cases z : x ∈ C.Z; swap
  · simp [gen_of_notMem z]
  have R := Smooth.regularAlong (C := C)
  have := R x z
  have flat : (X.frobenius p 1).FlatOn C.Z := Map.flatOn_of_height _ R (fun y h => R _ (by rwa [frobenius_pt])) (by simp)
  have e := C.frobenius.pull_gen_sub (ρ := ρ) (x := x) (j := x.dim) {x} (flat.mono Set.inter_subset_right) (by simp [frobenius])
    (fun y l n => Point.dim_lt (lt_of_le_of_ne (by simpa [frobenius] using l) (Ne.symm (by simpa using n)))) m
  rwa [Finset.sum_singleton, show C.frobenius.index x = _ from index_frobenius, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow] at e

end Covering
end RamanujanBound.Variety
