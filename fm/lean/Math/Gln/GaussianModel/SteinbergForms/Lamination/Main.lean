import Gln.GaussianModel.SteinbergForms.Lamination.Cells.Connectedness
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.BoxedFrames
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.KernelProductsGenerate
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.EventualInequalities
import Gln.GaussianModel.SteinbergForms.Lamination.Labels
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

theorem eventually_excess_kernel : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ {T ψ}, (Frames.mk (frames K) b V).Fits T ψ →
    ∀ x, exc T.space (T.K x ψ) = T.unit * ψ.area := by
  filter_upwards [eventually_sparse graphSpread] with V sp
  filter_upwards [eventually_bound K, eventually_ge_atTop (rate * peakDeg m * 4)] with b wide l T ψ ⟨mem, small, w⟩ x
  refine excess_K_eq_unit_mul_area_of_modular mem (le_trans (fun j => mul_le_mul_of_nonneg_right l (ψ.peak_nonneg j)) w) fun A a B b => ?_
  obtain ⟨T, g, rfl⟩ := mem
  have le := sup_le (Cell.translate_mono a g) (Cell.translate_mono b g)
  exact (T.K_inf ((sp.translate g⁻¹ 1).mono le_rfl fun u h => by simpa using small ((Cell.supp_translate_eq g ψ).le (Cell.supp_subset le h)))
    (fun j => (mul_le_mul_of_nonneg_left ((Cell.peak_mono le).trans_eq (Cell.peak_translate g ψ) j) (by simp)).trans_lt
      ((wide T (w j)).trans (half_lt_self (T.pos j)))) x).symm

variable {K}

theorem eventually_variety (L : Label K Hs₂ Γ LeafGroup) : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, V ∈ 𝓝 1 → IsCompact V →
    ∃ S : Variety K 𝔾 Point, S.toFrames = ⟨frames K, b, V⟩ := by
  filter_upwards [eventually_excess_kernel K, eventually_grids (K := K), eventually_le_D_sup K, eventually_star_le (K := K), eventually_lists (K := K)]
    with V jets grids mul star lists
  filter_upwards [jets, mul, star, lists, eventually_ge_atTop 1] with b jets mul star lists one nhd c
  exact ⟨{
    toFrames := ⟨frames K, b, V⟩
    one_le_bound := one
    nhd_mem := nhd
    compact_nhd := c
    exists_frame := exists_frame L
    translate_mem := translate_mem_frames
    move_mem := move_mem_frames
    exc_K := jets
    le_layer := fun f f' d x => le_layer f.mem f'.mem d x
    le_D_sup_of_cover := mul
    grids := by intro ψ; apply grids
    connected := connected
    star_le := by intros; apply star; assumption
    lists := by intro ι _; apply lists; try assumption
    boxed := boxed _ rfl one nhd (fun f f' d x => le_layer f.mem f'.mem d x) mul }, rfl⟩

variable (K) in
theorem exists_variety [HasLabels K] {Q : Frames K 𝔾 Point → Prop} (h : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, Q ⟨frames K, b, V⟩) :
    ∃ S : Variety K 𝔾 Point, S.frames = frames K ∧ S.nhd ⊆ Set.range LeafGroup.toTranslationGroup ∧ S.Generates ∧ Q S.toFrames := by
  obtain ⟨Z, o, z, c⟩ := exists_isOpen_mem_isCompact_closure (1 : LeafGroup)
  obtain ⟨L, -⟩ := exists_label K o c ⟨1, z⟩
  obtain ⟨V, ⟨nhd, c⟩, k⟩ := (compact_basis_nhds (1 : 𝔾)).smallSets.eventually_iff.1 ((eventually_variety L).and <|
    (eventually_smallSets_subset.2 (LeafGroup.isOpenEmbedding_groupInclusion.isOpen_range.mem_nhds ⟨1, map_one _⟩)).and <| (eventually_generates K).and h)
  obtain ⟨s, sub, g, q⟩ := k (Set.mem_powerset subset_rfl)
  obtain ⟨b, s, r⟩ := (s.and (g.and q)).exists
  obtain ⟨S, e⟩ := s nhd c
  exact ⟨S, by rw [e]; exact ⟨rfl, sub, r⟩⟩

end SteinbergForms.Lam
