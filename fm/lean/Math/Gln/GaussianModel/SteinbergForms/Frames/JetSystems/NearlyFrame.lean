import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.Main
import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.ThickKernels
import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.ApproximateIsomorphisms
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree.Multiplicities

namespace SteinbergForms.Functions.Atlas
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell Variety.Var

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {I J : Type} [Finite I] [Finite J] [IsRich E] (𝒜 : 𝓕.Atlas I) {ε : ℝ} {T : ∀ i, Frame (𝒜.ρ i).Ω G (𝒜.ρ i).P}
  (m : ∀ i, T i ∈ (𝒜.ρ i).v.frames ∧ (T i).width = (𝒜.τ i).scale)
include m

theorem thin_fills {δ : ℝ} (p : 0 < δ) (l : δ ≤ 1) : ∀ᶠ β : Cell G in G.thin, β.IsBlock → ∃ N A, (sys N A).Over 𝓕.const.range ⊤ ∧ A ≤ N ∧
    rk N ≤ (1 + δ) * (1 / β.area) * exc N A ∧ ∀ i, Into (𝒜.ρ i).v.const δ ((𝒜.ρ i).v.pad (T i) ((𝒜.τ i).app β)) (push (𝒜.ρ i).emb (sys N A)) := by
  obtain ⟨ε, e, rfl⟩ : ∃ ε > 0, 7 * ε = δ := ⟨δ / 7, by positivity, by ring⟩
  obtain ⟨w, one, h⟩ := 𝒜.thin_sharp e
  filter_upwards [h, Cell.thin_ne_zero, thin_full (m 𝒜.base).1 e, 𝒜.thin_all fun i => (𝒜.ρ i).S.thin_fits ((𝒜.ρ i).v.subset (m i).1)]
    with β h z full fits block
  obtain ⟨Y, y, has, hi⟩ := h block
  have into i := (has i).into_of_lt (δ := 2 * ε) (𝒜.corrects i) (m i).1 (fits i)
    (fun j => (congrFun (m i).2 j).trans_lt (lt_mul_of_one_lt_left ((𝒜.τ i).scale_pos j) one)) (by linarith)
  have b := area_pos.2 z
  have lo := ((into 𝒜.base).covers (𝒜.ρ _).v.rich ((𝒜.ρ _).v.over_pad (m _).1 (fits _) (has _).ne_zero) ((𝒜.ρ _).over_push y)).hull_le
    (Λ := 1 / β.area) (by positivity)
  rw [𝒜.app_base, (𝒜.ρ _).hull_push y (by positivity)] at lo
  rw [(m _).2, 𝒜.scale_base, G.vol_one] at full
  obtain ⟨N, A, o, le, k, size⟩ := y.exists_small (L := 1 / β.area) (ε := 5 * ε) 𝓕.const.rich_range le_top (by positivity) (by positivity) (by linarith)
    (by linarith [show 0 < ε * (1 / β.area) by positivity]) ((hi _ (by positivity)).trans_eq (by ring))
  exact ⟨N, A, o, le, size.trans (by have := exc_nonneg N A; gcongr; norm_num), fun i => ((into i).trans ((𝒜.ρ i).into_push k y o)).mono (by linarith)⟩

theorem exists_nearIso_blocks {χ : J → Cell G} (block : ∀ j, (χ j).IsBlock) (z : ∀ j, χ j ≠ 0) (fits : ∀ i j, (𝒜.ρ i).S.Fits (T i) ((𝒜.τ i).app (χ j)))
    (e : 0 < ε) : ∃ (N : _) (A : J → Fn.Sub Unit), 𝓕.const.range N ∧ ∀ i,
      NearIso (𝒜.ρ i).v.const ε (T i).space (fun j => (T i).K (𝒜.ρ i).v.pt ((𝒜.τ i).app (χ j))) ((𝒜.ρ i).emb N) fun j => (𝒜.ρ i).emb (A j) := by
  have : Nonempty I := ⟨𝒜.base⟩
  have p : 0 < min (ε / 7800) 1 := by positivity
  have vol i := G.vol_pos (𝒜.τ i).scale_pos
  have cell j i := (fits i j).isCell (area_pos.1 (by simpa using mul_pos (vol i) (area_pos.2 (z j))))
  obtain ⟨f, h, near⟩ := (tendsto_cube_thin.eventually ((𝒜.thin_fills m p (min_le_right ..)).and
    (𝒜.thin_all fun i => thin_nearIso_shade (m i).1 (fits i) (fun j => (cell j i).2) p))).exists
  obtain ⟨N, A, o, le, size, into⟩ := h ⟨1, f, one_scale _⟩
  choose Y y using fun j => Realisation.exists_shades 𝒜.agrees (block j) (𝒜.app_base (χ j) ▸ cell j 𝒜.base) (cell j) A ((cube f).area / (2 * (χ j).area))
  refine ⟨N, Y, (Sys.over_sys.1 o).1, fun i => ?_⟩
  have eq := push_sys (𝒜.ρ i).emb N A
  convert (near i ((𝒜.ρ i).emb N) ((𝒜.ρ i).emb A) (eq ▸ (𝒜.ρ i).over_push o) ((𝒜.ρ i).emb.mono le) (eq ▸ into i) ?_).mono
    (δ' := ε) (by linarith [min_le_left (ε / 7800) 1]) using 2 with j
  · rw [y, Scaling.area_app, Scaling.area_app, mul_left_comm 2, mul_div_mul_left _ _ (vol i).ne']
  · rwa [Emb.rk_eq, Emb.excess_hom_eq, (m i).2, Scaling.area_app, div_mul_cancel_left₀ (vol i).ne', ← one_div]

theorem exists_nearIso {ψ : J → Cell G} (low : ∀ i j, (𝒜.ρ i).S.bound • (ψ j).peak ≤ 1) (e : 0 < ε) :
    ∃ (N : _) (A : J → Fn.Sub Unit), 𝓕.const.range N ∧ (∀ j, A j ≤ N) ∧ ∀ i,
      NearIso (𝒜.ρ i).v.const ε (T i).space (fun j => (T i).K (𝒜.ρ i).v.pt ((𝒜.τ i).app (ψ j))) ((𝒜.ρ i).emb N) fun j => (𝒜.ρ i).emb (A j) := by
  classical
  have := Fintype.ofFinite J
  have V : ∀ᶠ u in 𝓝 1, ∀ i, (𝒜.τ i).aut u ∈ (𝒜.ρ i).S.nhd :=
    eventually_all.2 fun i => (map_continuous (𝒜.τ i).aut).tendsto' 1 1 (map_one _) (𝒜.ρ i).S.nhd_mem
  choose η η0 most using fun j => (ψ j).exists_lower_area (half_pos e)
  choose s good cover using fun j => (ψ j).exists_blocks V (η0 j)
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt (half_pos e) (Fintype.card (Σ j, s j))
  have h (p : Σ j, s j) := good p.1 _ p.2.2
  obtain ⟨N, A, n, near⟩ := 𝒜.exists_nearIso_blocks m (fun p => (h p).1) (fun p => (h p).2.1) (fun i p =>
    ⟨(𝒜.ρ i).v.subset (m i).1, by rw [Scaling.supp_app]; exact Set.image_subset_iff.2 fun _ u => (h p).2.2.1 u i, by
      rw [Scaling.peak_app, (m i).2, ← mul_smul_comm]
      exact mul_le_of_le_one_right (𝒜.τ i).scale_pos.le
        ((smul_le_smul_of_nonneg_left (by simpa using peak_mono (h p).2.2.2) (𝒜.ρ i).S.bound_pos.le).trans (low i p.1))⟩) d
  let t j : Finset (Σ j, s j) := (s j).attach.image (⟨j, ·⟩)
  refine ⟨N, fun j => N ⊓ (t j).inf fun p => 𝓕.translate ((𝒜.ρ 𝒜.base).aut.symm p.2.1.2) (A p), n, fun _ => inf_le_left, fun i => ?_⟩
  have k := (nearIso_act (near i) (fun _ => (𝒜.ρ i).v.field_K (m i).1 _) (fun _ => (𝒜.ρ i).mem _) fun p => (𝒜.τ i).aut p.2.1.2).finsetInf d.le t
  convert (nearIso_of_dist (ε := ε / 2) (Y := fun j => (T i).K (𝒜.ρ i).v.pt ((𝒜.τ i).app (ψ j))) k fun j => ?_).mono (δ' := ε) (by linarith) using 2 with j
  · simp [Hom.map_finsetInf, (𝒜.ρ i).emb_translate, ← 𝒜.aut_eq i]
  have le := (𝒜.τ i).app_le_app.2 (Finset.sup_le fun p m => (good j p m).2.2.2)
  have := (T i).unit_pos; have := G.vol_pos (𝒜.τ i).scale_pos
  have small := (T i).exc_le (𝒜.ρ i).v.pt le
  rw [excess_of_ge₂ ((T i).K_anti _ le), ← dist_of_le ((T i).K_anti _ le), Scaling.area_app, Scaling.area_app] at small
  refine le_trans (le_of_eq ?_) (small.trans ?_)
  · simp only [← (s j).sup_attach, t, Finset.inf_image, Finset.apply_sup_eq_sup_comp _ (𝒜.τ i).app_sup (𝒜.τ i).app_zero, Frame.K_finsetSup, Function.comp_def,
      Scaling.app_about, (𝒜.ρ i).v.act_K _ (m i).1, Frame.K_smul]
  · grw [← cover, ← most, (T i).rk_space, (m i).2]; linarith

end SteinbergForms.Functions.Atlas
