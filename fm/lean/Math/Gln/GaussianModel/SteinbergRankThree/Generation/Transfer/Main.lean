import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.Points
import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.GenericPoints.TestTransfer

namespace SteinbergRankThree.CoordinateGeneration
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Filter Topology

variable [Datum]

theorem exists_frequently_point {Ω : Lin} [Tensor Ω] [Complete Ω] (S : Surface Ω 𝔾 Point) :
    ∃ R, ∃ᶠ x in S.generic, ∃ z ∈ region Hs R, point z = x := by
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨R, h⟩ := IsLamination.cocompact (P := Hs) (Γ := Γ) isOpen_interior ⟨_, mem_interior_iff_mem_nhds.2 n⟩
  have k (x : Point) : ∃ g ∈ C, ∃ z ∈ region Hs R, point z = G.toGt g • x := by
    obtain ⟨g, z, rfl⟩ := exists_place x
    obtain ⟨γ, a, b⟩ := h g z
    exact ⟨_, interior_subset a, _, b, by rw [← place_smul γ, place, smul_inv_smul]⟩
  choose g m k using k
  obtain ⟨g₀, -, t⟩ := c.ultrafilter_le_nhds' ((Ultrafilter.of S.generic).map g) (univ_mem' (f := Ultrafilter.of S.generic) m)
  replace t : Tendsto g (Ultrafilter.of S.generic) (𝓝 g₀) := t
  exact ⟨R, (S.tendsto_smul_of_tendsto ((G.isOpenEmbedding_toGt.continuous.tendsto _).comp t)
    (tendsto_id'.2 (Ultrafilter.of_le _))).frequently (.of_forall k)⟩

variable {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] {P : Type} [MulAction 𝔾 P]
  {S : Surface K 𝔾 Point} {S' : Surface Ω 𝔾 P}

theorem hasTests_generic_point (h : ∀ U ∈ S.frames, ∃ T ∈ frames K, T.IsCopy U) (e : S.Ext S') (v : S'.Var) (c : e.emb.range ≤ v.const)
    (l : v.frames ⊆ e.frame '' S.frames) : HasTests v.frames (Set.range G.toGt) v.pt := fun W => by
  obtain ⟨R, r⟩ := exists_frequently_point S
  obtain ⟨m, t, E, a, b, k⟩ := exists_isolates K R W
  exact ⟨m, t, E, a, b, fun j => (k j).imp fun w k =>
    .generic e v c l (r.mono fun x ⟨z, m, e⟩ => e ▸ (k z m).copies (fun _ => move_mem_frames) h)⟩

end SteinbergRankThree.CoordinateGeneration
