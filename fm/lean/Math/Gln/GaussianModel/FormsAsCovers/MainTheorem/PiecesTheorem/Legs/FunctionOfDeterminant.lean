import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.FarCycles
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.Points
import Gln.GaussianModel.FormsAsCovers.FibrePowers.JointVariety.Pair

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.LegFunctions
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points Powers.Shtuka Powers.Joint Powers.Canonical
open Blur.Dense (legFunctions)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι] {B : Base} {x : B.Point L n} {ε : ℝ}
  {X : (Sht (matrices L) n).Sub ι}

theorem eventually_dist_le (h : IsExact x) (s : Stretches x) (m : legFunctions _ n X) (p : 0 < ε) :
    ∀ᶠ ω in s.𝒲, dist (x.emb X) (ulim B.𝒰 fun i => val X (s.pt ω i)) ≤ ε := by
  obtain ⟨S, mem, near⟩ := Blur.Dense.dist_values_le m (hasValues_val X) p
  filter_upwards [s.lattice, eventually_curry_iff.1 (s.generic.eventually_mem mem)] with ω ⟨j, α, T, fit, eq⟩ good
  rw [x.emb_eq]
  refine dist_ultralimit_le ?_
  filter_upwards [good, x.tendsto.eventually_mem mem] with i b a
  obtain ⟨A, res, det⟩ := exists_stretch (h := (standard n B j)⁻¹ * standard n B i) fit (h.lattice j ▸ restrictScalarsGL_mem ..) (mul_mem (inv_mem (shrink_mem _)) (shrink_mem _))
  have same : detGL n (Canonical.lattice n B i) = detGL n (Canonical.lattice n B j * A) := by rw [map_mul, det, detGL_lattice, detGL_lattice, mul_inv_cancel_left]
  rw [detGL_eq, detGL_eq] at same
  replace same : (Canonical.lattice n B i).det = (Canonical.lattice n B j * A).det :=
    Units.ext ((val_detOne _ default default).symm.trans ((congr($(restrictScalarsGL_injective _ same).1 default default)).trans (val_detOne ..)))
  have := near _ a _ b (δ := 1) (δ' := 1) (A := Canonical.lattice n B i) (A' := Canonical.lattice n B j * A) (by simp [h.lattice]) (by simp [eq, res, h.lattice])
  rwa [(Kbar L).incl.isometry.dist_eq, (Blur.Dense.adelic _ n).eq_of_det (Blur.Dense.continuous_adelic X) m (g' := (Canonical.lattice n B j * A)⁻¹) 1
    (by simp only [map_inv, same, map_one, mul_one]), dist_self, zero_add] at this

theorem mem_rankOne (h : IsExact x) (m : legFunctions _ n X) : (rankOne L n B).emb.range (x.emb X) := by
  obtain ⟨s⟩ := nonempty_stretches x
  refine ((rankOne L n B).emb.range.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  have d : 0 < ε / 3 := by positivity
  obtain ⟨ω, a, Y, b⟩ := ((eventually_dist_le h s m d).and (s.eventually_near X d)).exists
  exact ⟨_, SitedFieldEmbedding.range_self _ Y, (dist_triangle ..).trans_lt ((add_le_add a b).trans_lt (by linarith))⟩

end FormsAsCovers.Summit.LegFunctions
