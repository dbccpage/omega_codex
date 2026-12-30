import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Defs
import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.Points

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Topology

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

theorem hasUniformTests_lamination (A : Set Point) : Frame.HasUniformTests (frames K) (Set.range G.toGt) A := fun W => by
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨R, h⟩ := IsLamination.cocompact (P := Hs) (Γ := Γ) isOpen_interior ⟨_, mem_interior_iff_mem_nhds.2 n⟩
  obtain ⟨m, t, E, a, -, k⟩ := CoordinateGeneration.exists_isolates K R W
  obtain ⟨w, k⟩ := k 0
  refine ⟨m, t, E, w, _, a, c.image G.isOpenEmbedding_toGt.continuous, fun x _ => ?_⟩
  obtain ⟨g, z, rfl⟩ := exists_place x
  obtain ⟨γ, a, b⟩ := h g z
  exact ⟨_, ⟨_, interior_subset a, rfl⟩, by rw [← place_smul γ, place, smul_inv_smul]; exact k _ b⟩

end SteinbergRankThree.Lam
