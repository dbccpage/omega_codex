import Gln.Reciprocity.FontaineMazur.Ground.Product.Projection
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Embedding

noncomputable section

open Filter Topology Set MetricLattice CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E : Bundle Λ} {h : ℝ}

variable (E h) in
theorem isClosed_setOf_htLE : IsClosed {x : RealFiltration E.Sub | HtLE x h} :=
  IsSeqClosed.isClosed fun _ _ mem lim => .of_tendsto lim tendsto_const_nhds (.of_forall mem)

variable (E h) in
theorem isConvex_setOf_htLE [E.IsNeutral] : IsConvex {x : RealFiltration E.Sub | HtLE x h} :=
  fun _ hx _ hy a b sum => by
    simpa [← add_mul, ← NNReal.coe_add, sum] using (HtLE.smul hx a).coneAdd (HtLE.smul hy b)

theorem htLE_runningMean [E.IsNeutral] {ξ : ℕ → RealFiltration E.Sub} {n : ℕ} (pos : 0 < n)
    (le : ∀ k < n, HtLE (ξ k) h) : HtLE (runningMean ξ n) h := runningMean_mem (isConvex_setOf_htLE E h) pos le

protected theorem HtLE.proj {G : Ground Λ} {ι : Type*} [Countable ι] {x : RealFiltration G.Sub} (hx : HtLE x h)
    (s : Set ι) : HtLE (G.proj s x) h :=
  Ground.proj_mem (isClosed_setOf_htLE _ h) (isConvex_setOf_htLE _ h) fun _ _ => hx.filt _

end FontaineMazurTheory
