import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Basic
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Sober
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

namespace RamanujanBound.Formal.Space.Model
open TopologicalSpace Filter Topology Variety
variable {k : Type} [Field k] {p : ℕ} {𝔛 : Space k p} (M : 𝔛.Model) {ξ : M.X.Point} {x : 𝔛.Z}

theorem pt_mem (x : 𝔛.Z) : M.pt x ∈ M.X.zeros M.I := (M.range_pt.le ⟨x, rfl⟩).1

theorem exists_pt_mem (h : ξ ∈ M.X.zeros M.I) {U : Set M.X.Point} (o : IsOpen U) (u : ξ ∈ U) : ∃ x, ξ ≤ M.pt x ∧ M.pt x ∈ U := by
  obtain ⟨y, l, m, u⟩ := Point.exists_isMax_mem o u
  obtain ⟨x, rfl⟩ := M.range_pt.ge ⟨mem_zeros_of_le h l, m⟩
  exact ⟨x, l, u⟩

theorem exists_le_pt (h : ξ ∈ M.X.zeros M.I) : ∃ x, ξ ≤ M.pt x := (M.exists_pt_mem h isOpen_univ trivial).imp fun _ => And.left

theorem veryDense : VeryDense fun x => (⟨M.pt x, M.pt_mem x⟩ : M.X.zeros M.I) := by
  refine ⟨M.isEmbedding.isInducing.codRestrict _, fun {_ _} c' d' H ξ m => by_contra fun n => ?_⟩
  obtain ⟨C, c, rfl⟩ := isClosed_induced_iff.1 c'
  obtain ⟨D, d, rfl⟩ := isClosed_induced_iff.1 d'
  obtain ⟨x, l, u⟩ := M.exists_pt_mem ξ.2 d.isOpen_compl n
  exact u (@H x (Point.mem_of_isClosed c m l))

theorem exists_homeomorph {Y : Type*} [TopologicalSpace Y] [QuasiSober Y] [T0Space Y] [JacobsonSpace Y] {j : 𝔛.Z → Y} (h : IsEmbedding j)
    (r : Set.range j = closedPoints Y) : ∃ e : Y ≃ₜ M.X.zeros M.I, ∀ x, e (j x) = M.pt x :=
  have := (isClosed_zeros M.I).isClosedEmbedding_subtypeVal.quasiSober
  ((VeryDense.of_closedPoints h.isInducing r).exists_homeomorph M.veryDense).imp fun _ e x => congrArg Subtype.val (e x)

end RamanujanBound.Formal.Space.Model
