import Gln.GaussianModel.SteinbergForms.Variety.Generic
import Gln.GaussianModel.SteinbergForms.Variety.FunctionField.ThickKernels

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell Generation

variable {G : DimGroup}

namespace Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] (S : Variety Ω G P) {T W : Frame Ω G P} {α C E : Cell G} {Y : Ω.Sub Unit}

theorem rk_D_inf_le (f : S.Fits T α) (m : W ∈ S.frames) (l : T.width ≤ W.width) (d : Disjoint W.sites T.sites) (o : On W.sitesᶜ Y) (y) :
    rk (W.D T α ⊓ Y) ≤ rk (T.K y α ⊓ Y) * rk W.space := by
  have e (A : Ω.Sub Unit) : (Lin.Sub.pi fun _ : Unit => A) ⊓ Lin.Sub.pi (fun _ => Y) = Lin.Sub.pi fun _ => A ⊓ Y := by ext; simp [forall_and]
  simpa [Frame.diagonals, Frame.block, e] using
    S.rk_diagonals_cell (fun _ : Unit => f) m (fun _ => l) (fun _ => d) ((On _).pi fun _ => o) y

theorem rk_le_of_thin (m : T ∈ S.frames) (l : Y ≤ T.space) {c : ℝ} (p : 0 ≤ c) (h : ∀ᶠ α in G.thin, ∀ y, exc Y (T.K y α) ≤ c * (T.unit * α.area)) :
    rk Y ≤ c * rk T.space := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨δ, q, r⟩ := exists_pos_mul_lt e (c * T.unit + 1)
  obtain ⟨n, x, α, k, a, b⟩ := S.exists_generic_list m univ_mem h q
  have s := excess_iInf_le_sum (fun j => (k j).2 (x j)) (hasSum_fintype _)
  rw [← inf_univ_eq_iInf, ← mul_sum, ← mul_sum, excess_eq_rank_sub_rank_inf₂] at s
  rw [T.rk_space]
  linarith [(rk_mono (inf_le_inf_right _ l)).trans b, mul_le_mul_of_nonneg_left a (mul_nonneg p T.unit_pos.le)]

theorem excess_K_mul_area_le (f : S.Fits T α) (c : S.Fits W C) (l : T.width ≤ W.width) (d : Disjoint W.sites T.sites) (m : α.Margin C E) (x y) :
    exc (T.K x E) (T.K y α) * C.area ≤ (G.vol (W.width + T.width + T.width) - G.vol W.width) * (T.unit * α.area) := by
  have f' := f.of_width_le c.mem l
  have u := W.unit_pos
  have : Nonempty P := ⟨x⟩
  let σ := ⨆ y, exc (T.K x E) (T.K y α)
  have s (y) : exc (T.K x E) (T.K y α) ≤ σ := le_ciSup (f := fun y => exc _ (T.K y α)) ⟨_, Set.forall_mem_range.2 fun _ => excess_le_rk₂ ..⟩ y
  have upper {β : Cell G} (i : β.Inside α) : rk (W.D T α ⊔ W.space ⊓ T.K x E) ≤
      (T.unit * (G.vol T.width - β.area) + σ) * rk W.space - σ * (W.unit * C.area) := by
    obtain ⟨θ, z, h⟩ := (Cell.thin_ne_zero.and i.inGraphs).exists
    have r (y) : rk (T.K x E ⊔ T.K y β) ≤ T.unit * (G.vol T.width - β.area) + σ := by
      rw [← S.rk_K (f.mono i.le) y]; exact sub_le_iff_le_add'.1 ((excess_mono₃ le_rfl (T.K_anti y i.le)).trans (s y))
    have a := ShareLe.iInf (S := T.sitesᶜ) (Z := W.D T α ⊔ W.space ⊓ T.K x E) ((rk_nonneg _).trans (r x)) fun y =>
      .mono (.of_le (On.compl (W.on_K y θ) d.symm) (by rw [compl_compl]; exact (On _).sup (T.on_K ..) (T.on_K ..)) (by
        grw [pow_unit, W.D_le_box T y h, Frame.box]; order)) (r y)
    rw [S.iInf_K_eq_bot c.mem z] at a
    have b := a.rk_le_sub (d := σ) ((shareLe_diagonal f' f d i m x).mono (by simp)) (On.compl W.on_space d.symm)
    rwa [pow_unit, inf_of_le_left (sup_le (W.D_le_left ..) inf_le_left), S.exc_K c] at b
  replace upper := ge_of_tendsto (x := 𝓝[>] 0) ((((((α.tendsto_area_lower.mono_left nhdsWithin_le_nhds).const_sub _).const_mul _).add_const _).mul_const
    _).sub_const _) (eventually_nhdsWithin_of_forall fun δ p => upper (α.inside_lower p))
  have meet : σ ≤ rk (T.K x E) - rk (W.D T α ⊓ T.K x E) / rk W.space := ciSup_le fun y => by
    rw [excess_eq_rank_sub_rank_inf₂, inf_comm, sub_le_sub_iff_left, div_le_iff₀ W.rk_pos]; exact S.rk_D_inf_le f c.mem l d (On.compl (T.on_K ..) d) y
  rw [le_sub_comm, div_le_iff₀ W.rk_pos] at meet
  have r := rk_sup_add_inf (W.D T α) (W.space ⊓ T.K x E)
  rw [← inf_assoc, inf_of_le_left (W.D_le_left ..), (On.indep W.on_space (T.on_K ..) d).rk_inf] at r
  have e := (S.excess_diagonal_le₃ f' f d).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G.vol_mono
    (add_nonneg (add_nonneg W.width_pos.le T.width_pos.le) (smul_nonneg S.bound_pos.le α.peak_nonneg)) (add_le_add le_rfl f.wide)) u.le)
      (mul_nonneg T.unit_pos.le α.area_nonneg))
  rw [excess_of_ge₂ (W.D_le ..), (On.indep W.on_space T.on_space d).rk_inf, T.rk_space] at e
  rw [W.rk_space] at e upper meet r
  exact (mul_le_mul_of_nonneg_right (s y) C.area_nonneg).trans (le_of_mul_le_mul_left (by linarith) u)

end Variety

theorem exists_rk_K_le (bound : ℝ) {nhd : Set G} (n : nhd ∈ 𝓝 1) {ψ : Cell G} (z : ψ ≠ 0) {ε : ℝ} (e : 0 < ε) : ∃ s : ℝ,
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] (S : Variety Ω G P), S.bound = bound → S.nhd = nhd → ∀ T ∈ S.frames, ∀ x,
      rk (T.K x ((s • T.width) • ψ)) ≤ ε * rk T.space := by
  obtain ⟨g, a, z⟩ := ne_zero.1 z
  obtain ⟨δ, d, k⟩ := exists_add_mem z
  obtain ⟨γ, z, small, wide, i⟩ := (Cell.thin_ne_zero.and ((Cell.thin_support n).and (((tendsto_peak_thin.const_smul bound).eventually_mem
    (pi_Iic_mem_nhds (a := 1) (by simp))).and (thin_le_cell (ψ := (ψ.about g⁻¹).lower δ) (a := a) (by simpa [pos z, d.le]))))).exists
  replace z := area_pos.2 z
  obtain ⟨C, -, h⟩ := G.exists_vol_add_le 2
  obtain ⟨s, one, l⟩ := ((eventually_ge_atTop 1).and ((tendsto_id.const_div_atTop C).eventually_le_const (mul_pos e z))).exists
  have p : 0 < s := one_pos.trans_le one
  replace h := (le_of_abs_le (h (fun _ => s) (by simpa))).trans (by simpa using l)
  refine ⟨s, ?_⟩
  rintro Ω _ _ P _ S rfl rfl T m x
  have q := T.width_pos.smul p
  obtain ⟨W, w, r, o⟩ := S.exists_frame_off T.countable q
  refine S.rk_le_of_thin m (T.K_le ..) e.le ?_
  filter_upwards [S.thin_fits m, (Inside.scale ⟨δ, d, i⟩ q).margin_left] with α f k y
  have b := S.excess_K_mul_area_le f ⟨w, (supp_scale_subset ..).trans small, by
    rw [peak_scale q, r, ← mul_smul_comm]; exact mul_le_of_le_one_right q.le wide⟩ (r ▸ le_smul_of_one_le_left T.width_pos.le one) o k (g • x) y
  rw [T.K_smul, ← scale_about, Cell.about_about, inv_mul_cancel, about_one, area_scale q, r, show s • T.width + T.width + T.width =
    ((fun _ => s) + 2) * T.width by ext; simp; ring, show s • T.width = (fun _ => s) * T.width from rfl, G.vol_mul, G.vol_mul] at b
  have v := G.vol_pos (w := fun _ => s) fun _ => p
  have v' := G.vol_pos T.width_pos
  have := mul_nonneg T.unit_pos.le α.area_nonneg
  grw [(div_le_iff₀ v).1 (sub_le_iff_le_add.1 h)] at b
  exact le_of_mul_le_mul_right (b.trans_eq (by ring)) (by positivity)

end SteinbergForms
