import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Defs

namespace SteinbergForms.Variety.Var

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Hulls Stars Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {T : Frame Ω G P} {E : Cell G} {Y : Ω.Sub Unit} {ε : ℝ}

theorem _root_.SteinbergForms.Width.tendsto_div (p : Width) : Tendsto (p / ·) atTop (𝓝 0) := tendsto_pi_nhds.2 fun i =>
  (tendsto_atTop_atTop.2 fun b => ⟨fun _ => b, fun (_ : Width) l => l i⟩).const_div_atTop _

theorem eventually_le_rawHull (e : S.IsCell E) (s : E.star.supp ⊆ S.nhd) (p : 0 < ε) : ∀ᶠ w : Width in atTop, ∀ T ∈ v.frames, T.width = w →
    S.Fits T E ∧ (1 - ε) * rk T.space ≤ rawHull v.const (G.vol w / E.area) T.space (T.K v.pt E) := by
  have t := ((by fun_prop : Continuous fun q : Width => G.vol (1 - q) - 2 * (G.vol (1 + 2 * q) - 1)).tendsto' 0 1 (by simp)).comp
    (S.bound • E.peak).tendsto_div
  filter_upwards [eventually_ge_atTop (S.bound • E.peak), t.eventually_const_le (sub_lt_self _ p)]
  rintro _ a b T m rfl
  have f : S.Fits T E := ⟨v.subset m, e.small, a⟩
  have μ := e.pos; have u := T.unit_pos; have o := G.vol_pos T.width_pos
  refine ⟨f, le_unnormalisedHull_of_le (v.const_space m) (by positivity) fun Y y l => ?_⟩
  have h := transfer (S := S) (ι := Empty) (L := nofun) (α := nofun) (φ := nofun) (w := T.width) (p := S.bound • E.peak) (Y := Y)
    (c := exc Y (T.K v.pt E)) ⟨f.mem, by simp [T.width_pos.le], nofun, nofun, nofun⟩ (by simp) (by simp) f.wide f e.2 s nofun nofun
    (by simpa [spaces]) fun x => by
      simpa [Stars.kernels] using
        v.excess_kernels_le_generic (L := fun _ : Unit => T) (α := fun _ => E) (fun _ => m) (fun _ => f) Subsingleton.pairwise y x
  simp only [spaces, Stars.jets, Finset.univ_eq_empty, Finset.inf_empty, Finset.prod_empty, inf_top_eq, mul_one] at h
  have c := (excess_mono₃ l le_rfl).trans (S.exc_K f v.pt).le
  have n : 0 ≤ S.bound • E.peak := smul_nonneg S.bound_pos.le E.peak_nonneg
  generalize S.bound • E.peak = q at *
  have k := G.vol_mono T.width_pos.le (le_add_of_nonneg_right (mul_nonneg zero_le_two n))
  have i := T.width_pos.isUnit.mul_div_cancel q
  have x := G.vol_mul T.width (1 - q / T.width)
  have z := G.vol_mul T.width (1 + 2 * (q / T.width))
  rw [mul_sub, mul_one, i] at x
  rw [mul_add, mul_one, mul_left_comm, i] at z
  rw [T.rk_space, ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ μ]
  dsimp at b
  linear_combination h + T.unit * G.vol T.width * E.area * b + mul_le_mul_of_nonneg_left c (sub_nonneg.2 k) + T.unit * E.area * (2 * z - x)

theorem eventually_le_exc_inf_add_exc (e : S.IsCell E) (s : E.star.supp ⊆ S.nhd) (p : 0 < ε) : ∀ᶠ w : Width in atTop, ∀ T ∈ v.frames, T.width = w →
    ∀ {Q Y : Ω.Sub Unit}, v.const Q → On T.sitesᶜ Q → v.const Y →
      (1 - ε) * (T.unit * E.area * rk Q) ≤ E.area / G.vol w * exc (T.space ⊓ Q) Y + exc Y (T.K v.pt E) := by
  filter_upwards [v.eventually_le_rawHull e s p]
  rintro _ h T m rfl Q Y q o y
  have := e.pos; have := G.vol_pos T.width_pos
  have k := mul_le_mul_of_nonneg_right (h T m rfl).2 (rk_nonneg Q)
  rw [← unnormalisedHull_inf_const v.rich (by positivity) (v.const_space m) q T.on_space (T.on_K ..) o, T.rk_space] at k
  convert mul_le_mul_of_nonneg_left (k.trans (rawHull_le (by positivity) y)) (by positivity : 0 ≤ E.area / G.vol T.width) using 1 <;> field_simp

theorem exists_hull_narrow (e : 0 < ε) : ∃ δ > 0, ∀ w₀ : Width, w₀.Pos → ∀ᶠ β in G.thin, ∀ᶠ w : Width in atTop, ∀ T ∈ v.frames, T.width = w →
    ∀ T₀ ∈ v.frames, T₀.width = w₀ → ∀ {X}, v.Spread δ δ w X → ∀ᶠ α : Cell G in G.thin,
      α.area * (v.pad T₀ α * (v.pad T β * X)).hull v.const (4 * G.vol w / α.area) ≤ (1 + ε) * G.vol w ∧
        (1 - ε) * G.vol w ≤ α.area * (v.pad T₀ α * (v.pad T β * X)).hull v.const (G.vol w / α.area) := by
  obtain ⟨δ, d, small⟩ := (((by fun_prop : Continuous fun δ : ℝ => (1 + δ + δ) ^ (2 * G.m) + 9 * δ).tendsto' 0 1 (by simp)).eventually_le_const
    (lt_add_of_pos_right _ e)).exists_gt
  refine ⟨δ, d, fun w₀ p => ?_⟩
  obtain ⟨T', m', rfl⟩ := v.exists_frame p
  filter_upwards [S.thin_fits (v.subset m'), thin_ne_zero] with β b z
  filter_upwards [eventually_ge_atTop T'.width, eventually_ge_atTop fun i => 3 * T'.width i / δ, G.tendsto_vol.eventually_ge_atTop 1,
    (((G.continuous_slack 1).tendsto' 0 0 (by simp)).comp (S.bound • β.peak).tendsto_div |>.comp
      (tendsto_atTop_add_const_left _ T'.width tendsto_id)).eventually_le_const (by positivity : 0 < ε / 2 / 2 ^ (2 * G.m))] with w l big one slack
  rintro T m rfl T₀ m₀ e₀ X x
  have q := one_pos.trans_le one
  have f : S.Fits T β := ⟨v.subset m, b.small, b.wide.trans l⟩
  have lo := Leaves.le_hull (v := v) (ι := Unit) p ⟨fun _ => m, fun _ => f, fun _ => z⟩ rfl rfl (by simpa using b.wide) (mul_pos (half_pos e) q)
  simp only [Fintype.sum_unique, Fintype.prod_unique] at lo
  have s := p.add T.width_pos.le
  replace slack : G.slack (T'.width + T.width) (S.bound • β.peak) ≤ ε / 2 * G.vol T.width := by
    have k := G.slack_mul (T'.width + T.width) 1 (S.bound • β.peak / (T'.width + T.width))
    rw [mul_one, s.isUnit.mul_div_cancel] at k
    have := G.vol_pos s
    dsimp at slack
    grw [k, slack, G.vol_mono (b := (2 : ℝ) • T.width) s.le (by grw [two_smul, l]), G.vol_smul]; exact le_of_eq (by field)
  filter_upwards [lo, x.hull_le (c := 1 + δ) (width_pad m f z) m₀ (fun i => by
    have k := b.wide i; simp [e₀] at k ⊢; linarith [(div_le_iff₀ d).1 (big i)]) d, thin_ne_zero] with α lo hi n
  have a := area_pos.2 n
  specialize lo T₀ m₀ e₀ _ q.le
  grw [min_eq_left (G.vol_mono T.width_pos.le (le_add_of_nonneg_left p.le)),
    Sys.hull_le_mul v.rich (Sys.source_mem_mul (v.source_pad m₀ α) (v.source_pad m β)) x.over (by positivity), mul_assoc (v.pad ..)] at lo
  exact ⟨by linear_combination hi (4 * G.vol T.width) (by positivity) + δ * one + G.vol T.width * small, by linarith⟩

end SteinbergForms.Variety.Var
