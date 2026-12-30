import Gln.GaussianModel.SteinbergForms.Variety.Vanishing
import Gln.GaussianModel.SteinbergForms.Variety.Sections
import Gln.GaussianModel.SteinbergForms.Variety.Extension
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.JetRankInequalities

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub Stars Finset

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P ι : Type} [Fintype ι] {G : DimGroup} [MulAction G P] {S : Variety K G P} {N M T : Frame K G P}
  {L : ι → Frame K G P} {β : ι → Cell G} {α ψ : Cell G} {X : K.Sub Unit} {ε : ℝ}

theorem tendsto_excess_diagonalSum (s : S.IsStar N L β) (f : S.Fits N α) (o : On N.sitesᶜ X) {y} (z : X ⊓ kernels L β y = ⊥) :
    Tendsto (fun x => exc (N.space ⊓ X ⊓ (starRelations N L β ⊔ N.K x α)) (N.K x α)) S.generic (𝓝 0) := by
  obtain ⟨Ω, _, _, _, _, _, S', e, v, const, fr, -⟩ := S.exists_var
  have c (X : K.Sub Unit) : v.const (e.emb X) := const ▸ ⟨X, trivial, rfl⟩
  have m {T} (m : T ∈ S.frames) : e.frame T ∈ v.frames := fr ▸ e.mem m
  have k := v.values_K (m f.mem) α
  have t := (v.tendsto_excess₂ ((v.values_const (c (N.space ⊓ X))).inf ((v.values_const (c (starRelations N L β))).sup k)) k).comp e.tendsto_generic
  rw [excess_eq_zero₂.2] at t
  · exact t.congr fun x => by rw [← e.emb.excess_hom_eq]; simp [e.K_eq f.mem]
  have l i := (s.fits i).mem
  have d i := (e.disjoint f.mem (l i)).2 (s.root i)
  have a i : v.dom (e.frame N) ((e.frame (L i)).K v.pt (β i)) := ⟨v.field_K (m (l i)) _, On.compl (Frame.on_K ..) (d i)⟩
  have b : v.dom (e.frame N) (kernels (e.frame <| L ·) β v.pt) := Class.finsetSup _ fun i _ => a i
  have x : v.dom (e.frame N) (e.emb X) := ⟨v.const_le (c X), e.sites_eq f.mem ▸ e.emb.on o⟩
  have g := v.excess_kernels_le_generic (fun i => m (l i)) (fun i => e.fits (s.fits i)) (fun i j n => (e.disjoint (l i) (l j)).2 (s.leaves n)) (c X) (e.pt y)
  rw [show kernels _ β (e.pt y) = e.emb (kernels L β y) by simp [kernels, e.K_eq (l _)], excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← Hom.map_inf, z] at g
  rw [← Generation.pow_unit (Frame.K ..), ← v.jets_bot (m f.mem) (e.fits f)]
  nth_rw 2 [← rk_eq_zero.1 (le_antisymm (a := rk (e.emb X ⊓ kernels (e.frame <| L ·) β v.pt)) (by simpa using g) (rk_nonneg _))]
  rw [v.jets_inf (m f.mem) (e.fits f) x b, v.jets_const (m f.mem) (e.fits f) (c X) x.2]
  refine inf_le_inf (le_sup_of_le_right (by simp [e.space_eq f.mem])) (sup_le ?_ (v.jets_mono (m f.mem) (e.fits f) (Class.bot _) b bot_le))
  simp only [starRelations, Hom.map_finsetSup]
  refine Finset.sup_le fun i _ => le_trans ?_ (v.jets_mono (m f.mem) (e.fits f) (a i) b (le_sup (f := fun i => (e.frame (L i)).K v.pt (β i)) (mem_univ i)))
  rw [v.jets_K (m f.mem) (e.fits f) (m (l i)) (d i) (e.fits (Twigs.fits_root s i)) (e.fits (s.fits i)), e.D_eq f.mem (l i) (s.root i)]
  exact le_sup_left

theorem exists_thin_bound (f : S.Fits M ψ) (f' : S.Fits T ψ) (d : Disjoint M.sites T.sites) (p : 0 < ε) : ∃ C, ∀ᶠ β : Cell G in G.thin, ∀ Z ≤ M.space, ∀ c,
    (∀ x, exc Z (M.K x β ⊔ T.K x ψ) ≤ c * β.area) → exc Z (M.D T ψ) ≤ C * c + ε := by
  obtain ⟨Ω, _, _, _, _, _, S', e, v, const, fr, -⟩ := S.exists_var
  have c (X : K.Sub Unit) : v.const (e.emb X) := const ▸ ⟨X, trivial, rfl⟩
  have m : e.frame M ∈ v.frames := fr ▸ e.mem f.mem
  have m' : e.frame T ∈ v.frames := fr ▸ e.mem f'.mem
  have d' := (e.disjoint f.mem f'.mem).2 d
  have a : v.dom (e.frame M) ((e.frame T).K v.pt ψ) := ⟨v.field_K m' _, On.compl (Frame.on_K ..) d'⟩
  obtain ⟨E, fit, z⟩ := ((S.thin_fits f.mem).and Cell.thin_ne_zero).exists
  have j := v.jets_K m (e.fits fit) m' d' (e.fits f) (e.fits f')
  have le {Z} (l : Z ≤ M.space) : e.emb Z ≤ (e.frame M).space.pow Unit := by simpa [e.space_eq f.mem]
  have inf : ⨅ x, M.D T ψ ⊔ M.K x E ≤ M.D T ψ := by
    generalize h : (⨅ x, M.D T ψ ⊔ M.K x E) = I
    have t := (v.tendsto_excess₂ (v.values_const (c I)) ((v.values_const (c (M.D T ψ))).sup (v.values_K m E))).comp e.tendsto_generic
    have k := v.le_Γ_iff m (e.fits fit) z a (c I)
    rw [j, v.Γ_K m m' d' (e.fits f) (e.fits f'), e.D_eq f.mem f'.mem d] at k
    simpa using k.2 (excess_eq_zero₂.1 (tendsto_nhds_unique t (tendsto_const_nhds.congr fun x => .symm (excess_eq_zero₂.2 (by
      simpa [e.K_eq f.mem] using e.emb.mono (h ▸ iInf_le _ x : I ≤ M.D T ψ ⊔ M.K x E))))))
  obtain ⟨s, near⟩ := exists_finsetInf_near (fun x => M.D T ψ ⊔ M.K x E) (half_pos p)
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (half_pos p) #s
  use #s * E.area
  filter_upwards [v.excess_jets_le_area_mul_excess_mark m (e.fits fit) a q, Cell.thin_ne_zero] with β thin z Z l r h
  have t := (v.tendsto_excess₂ (v.values_const (c Z)) ((v.values_K m β).sup (v.values_K m' ψ))).comp e.tendsto_generic
  replace t := le_of_tendsto' t fun x => le_of_eq_of_le (by rw [← e.emb.excess_hom_eq]; simp [e.K_eq f.mem, e.K_eq f'.mem]) (h x)
  rw [← Twigs.excess_inf_eq_of_le₂ (le l), sup_inf_assoc_of_le _ (by simp), ← div_le_iff₀ (Cell.area_pos.2 z), ← Generation.pow_unit (Frame.K _ _ β)] at t
  have k x : exc Z (M.D T ψ ⊔ M.K x E) ≤ E.area * r + δ := by
    have := Twigs.excess_diagonal_sup_kernel_le v m m' d' (e.fits f) (e.fits f') (e.fits fit) (e.pt x) (c Z)
    have z := E.area_nonneg
    grw [← j, thin v (.refl _) rfl _ (c Z) (le l), Frame.mark, t] at this
    rwa [e.D_eq f.mem f'.mem d, e.K_eq f.mem, ← Hom.map_sup, e.emb.excess_hom_eq] at this
  have b := (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans ((exc_finsetInf_le_sum₂ s (fun _ => Z) _).trans (sum_le_sum fun x _ => k x))
  rw [sum_const, nsmul_eq_mul] at b
  linarith [excess_mono₃ (le_refl Z) inf, excess_triangle₄ Z (s.inf fun x => M.D T ψ ⊔ M.K x E) (⨅ x, M.D T ψ ⊔ M.K x E), (excess_le_dist₂ ..).trans_lt near]

end SteinbergForms.Cover.Lengths
