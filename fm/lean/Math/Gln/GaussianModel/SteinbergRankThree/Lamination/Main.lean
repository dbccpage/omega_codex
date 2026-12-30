import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Grids
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.FrameBoxes
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Frames
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ideals.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.TilingJets
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.StarBound

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (L : Label K Hs Γ G)

include L

theorem Label.eventually_surface : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, V ∈ 𝓝 1 → IsCompact V →
    ∃ S : Surface K 𝔾 Point, S.toFrames = ⟨frames K, b, V⟩ := by
  filter_upwards [eventually_excess_kernel K, eventually_grids K, eventually_mul_le_of_cover K, eventually_star_le (K := K), eventually_lists (K := K)]
    with V jets grids mul star lists
  filter_upwards [jets, mul, star, lists, eventually_ge_atTop 1] with b jets mul star lists one n c
  refine ⟨{
    toFrames := ⟨frames K, b, V⟩
    one_le_bound := one
    nhd_mem := n
    compact_nhd := c
    exists_frame := L.exists_frame
    translate_mem := translate_mem_frames
    move_mem := move_mem_frames
    exc_K := fun f => jets _ f.mem _ f.small f.wide
    le_layer := fun f f' d x => le_layer f.mem f'.mem d x
    mul_le_of_cover := mul
    grids := fun s => ?_
    connected := L.connected
    star_le := star _ _ _ _
    lists := lists n }, rfl⟩
  obtain ⟨δ, p, w, h⟩ := grids _ s
  refine ⟨δ, p, w, fun t q T m l => ?_⟩
  obtain ⟨n, u, k, h⟩ := h t q _ l (point exists_vertex.choose)
  exact ⟨n, _, k, h T m le_rfl⟩

theorem Label.exists_surface {Q : Frames K 𝔾 Point → Prop} (h : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, Q ⟨frames K, b, V⟩) :
    ∃ S : Surface K 𝔾 Point, S.frames = frames K ∧ S.Boxed ∧ S.Ideals ∧ S.Triangles ∧ S.Monomials ∧ Q S.toFrames := by
  obtain ⟨V, ⟨n, c⟩, k⟩ := (compact_basis_nhds (1 : 𝔾)).smallSets.eventually_iff.1
    (L.eventually_surface.and <| (eventually_triangles K).and <| (eventually_monomials K).and h)
  obtain ⟨s, t, m, q⟩ := k (Set.mem_powerset subset_rfl)
  obtain ⟨b, s, r⟩ := (s.and <| t.and <| m.and q).exists
  obtain ⟨S, e⟩ := s n c
  have f : S.frames = frames K := congrArg Frames.frames e
  exact ⟨S, f, boxed S f, by rw [Surface.Ideals, f]; exact exists_ideals (K := K), e ▸ r⟩

end SteinbergRankThree.Lam
