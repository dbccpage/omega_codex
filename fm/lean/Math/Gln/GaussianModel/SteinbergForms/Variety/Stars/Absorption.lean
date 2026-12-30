import Gln.GaussianModel.SteinbergForms.Variety.Stars
import Gln.GaussianModel.SteinbergForms.Variety.Stars.Dense
noncomputable section
namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {X : Sys Ω} {ε : ℝ}

theorem exists_thin_sections {N A : Ω.Sub Unit} (n : v.const N) (a : v.field A) (e : 0 < ε) :
    ∃ W, ∀ᶠ Z in Site.large, ∀ T ∈ v.frames, W ≤ T.width.least → Disjoint T.sites Z → ∃ Y, v.const Y ∧ Y ≤ N ⊓ T.space ∧ ∀ᶠ α : Cell G in G.thin,
      (rk (N ⊓ A) - 5 * ε) * (T.unit * α.area) ≤ exc Y (T.K v.pt α) ∧ exc Y (A ⊔ T.K v.pt α) ≤ 2 * ε * (T.unit * α.area) := by
  obtain ⟨B, b, near⟩ := v.exists_near_exprAt (Class.inf _ (v.const_le n) a) e
  obtain ⟨k, g, R, r, (eq : R.relImage (Frame.block (g · |>.frame) (g · |>.cell) v.pt) = B)⟩ := Class.adjoin_iff_pi.1 b
  obtain ⟨C, h⟩ := S.abs_relImage fun i => (g i).fits.toWide
  obtain ⟨δ, low, d⟩ := (((Frame.eventually_dist_block_lower (g · |>.frame) (g · |>.cell) e).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  refine ⟨max (C / ε) ‖∑ i, (g i).frame.width‖, ?_⟩
  filter_upwards [eventually_on N, eventually_on A, eventually_on R, eventually_all.2 fun i => Site.eventually_subset (g i).frame.countable]
    with Z on oa or sub T m w dj
  have di i := dj.mono_right (sub i)
  have t := T.rk_pos
  replace h {X} (x : v.const X) (o : On Z X) := abs_le.1 ((h T (v.subset m) di R X _ (On.compl or dj) (On.compl o dj)
    (v.tendsto_excess₂ (v.values_relImage r (v.values_block (g · |>.mem) _)) (.const x))).trans
      ((div_le_comm₀ e T.width_pos.least).1 (le_of_max_le_left w)))
  have h₁ := (h (Class.bot _) (Class.bot _)).1
  have h₂ := (h n on).2
  rw [eq, pow_unit] at h₁ h₂
  set Y := R.relImage (T.diagonals (g · |>.frame) (g · |>.cell))
  have y : v.const (Y ⊓ T.space ⊓ N) := Class.inf _ (Class.inf _ (Class.relImage _ r (Class.pi _ fun i => v.const_D m (g i).mem (di i)
    ((g i).fits.of_width_le (v.subset m) ((single_le_sum (fun j _ => (g j).frame.width_pos.le) (mem_univ i)).trans (Width.le_of_norm_le (le_of_max_le_right w))))
      (g i).fits)) (v.const_space m)) n
  have big : (rk (N ⊓ A) - 4 * ε) * rk T.space ≤ rk (Y ⊓ T.space ⊓ N) := by
    rw [excess_bot₂, excess_bot₂] at h₁
    rw [excess_eq_rank_sub_rank_inf₂, sub_div] at h₂
    rw [← le_div_iff₀ t]
    linarith [rk_le_rk_add_excess (N ⊓ A) B, dist_eq_excess_add_excess (N ⊓ A) B, excess_mono₃ (le_refl B) (inf_le_left : N ⊓ A ≤ N)]
  refine ⟨_, y, by order, ?_⟩
  have := G.vol_pos T.width_pos; have := T.unit_pos
  filter_upwards [v.le_hull_pad m (ε := ε * G.vol T.width) (by positivity), S.thin_fits (v.subset m), Cell.thin_ne_zero,
    eventually_all.2 fun i => ((g i).cell.inside_lower d).inGraphs] with α l f z i
  have p := Cell.area_pos.2 z
  constructor
  · grw [pad, Sys.hull_sys, S.exc_K f, rawHull_le (by positivity) y, excess_of_ge₂ (inf_le_of_left_le inf_le_right), ← big, T.rk_space] at l
    field_simp at l; linarith
  · have o : On T.sitesᶜ (R.relImage (Frame.block (g · |>.frame) (fun i => (g i).cell.lower δ) v.pt)) :=
      Class.relImage _ (On.compl or dj) (Class.pi _ fun i => On.compl (Frame.on_K ..) (di i))
    have j := T.relImage_diagonals_le di i (On.compl or dj) v.pt
    have c : dist (R.relImage (Frame.block (g · |>.frame) (fun i => (g i).cell.lower δ) v.pt)) B ≤ ε :=
      eq ▸ (dist_relImage ..).trans (by simpa using low v.pt)
    generalize R.relImage (Frame.block (g · |>.frame) (fun i => (g i).cell.lower δ) v.pt) = B' at o j c
    replace j : Y ⊓ T.space ⊓ N ≤ T.space ⊓ B' ⊔ T.K v.pt α := by
      rw [inf_sup_assoc_of_le _ (T.K_le ..)]; rw [pow_unit] at j; exact inf_le_of_left_le (le_inf inf_le_right (inf_le_of_left_le j))
    replace c : exc B' A ≤ 2 * ε := by
      linarith [excess_mono₃ (le_refl B') (inf_le_right : N ⊓ A ≤ A), excess_le_dist₂ B' (N ⊓ A), dist_triangle_right B' (N ⊓ A) B]
    grw [j, excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, sup_comm, excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) o (On.compl oa dj), S.exc_K f, c]
    linarith

variable (o : X.Over v.const v.field) (e : 0 < ε)
include o e

theorem hull_mul_le : ∃ W, ∀ T ∈ v.frames, W ≤ T.width.least → ∀ᶠ α in G.thin, ∀ M : Sys Ω, M.Over v.const ⊤ → ∀ Λ ≥ 0,
    (X * (v.pad T α * M)).hull v.const Λ ≤
      M.hull v.const Λ + X.size / X.rank * ((v.pad T α * M).hull v.const Λ - M.hull v.const Λ) + ε * Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 o
  obtain ⟨W, h⟩ := v.exists_thin_sections n a (ε := ε * exc N A / 7) (by positivity)
  obtain ⟨Z, c, h, on, oa⟩ := Site.exists_large (h.and ((eventually_on N).and (eventually_on A)))
  refine ⟨W, fun T m w => ?_⟩
  wlog d : Disjoint Z T.sites generalizing T
  · obtain ⟨g, d⟩ := Site.exists_disjoint T.countable c
    simpa only [pad_move] using this _ (v.move_mem m g) w d
  obtain ⟨Y, y, le, h⟩ := h T m w d.symm
  filter_upwards [h, S.thin_fits (v.subset m), Cell.thin_ne_zero] with α ⟨lo, hi⟩ f z M k Λ l
  have t := (v.over_pad m f z).top.mul k
  have h₁ := (Sys.mul_le_quot_add l (v.const.inf n (v.const_space m)) k.1 (A ⊔ T.K v.pt α) Y).trans
    (add_le_add (Sys.unnormalizedHull_mul_mono l le_rfl (sup_le_sup_right le_sup_right Y) M) le_rfl)
  have h₂ := Sys.mul_add_quot y l le (T.K v.pt α) M
  have h₃ := Sys.unnormalizedHull_le_mul (Y := sys Y (T.K v.pt α)) v.rich k.1 (by simpa) l
  have h₄ := Sys.unnormalizedHull_mul_const (Y := sys N ⊥) v.rich t.1 (by simpa) (by simp) l
  rw [← sys_mul_of_disjoint d on oa T.on_space (T.on_K ..), mul_assoc, ← pad, (o.top.mul t).raw_eq_rank_mul_hull] at h₁
  rw [mul_comm M, k.raw_eq_rank_mul_hull, Sys.rank_sys] at h₃
  rw [t.raw_eq_rank_mul_hull, mul_comm _ (sys N ⊥), ← mul_assoc, pad, sys_mul_of_disjoint d on (Class.bot _) T.on_space (T.on_K ..), bot_sup_eq, ← pad] at h₄
  simp only [Sys.rank_mul, v.rank_pad f, Sys.rank_sys, Sys.size_sys, excess_bot₂] at h₁ h₄ ⊢
  have := k.pos; have := T.unit_pos; have := Cell.area_pos.2 z; have := M.hull_nonneg (k := v.const) l
  grw [hi] at h₁; grw [← lo, show rk (N ⊓ A) = rk N - exc N A by simp [excess_eq_rank_sub_rank_inf₂]] at h₃
  obtain ⟨C, eq⟩ : ∃ C, rk N = C * exc N A := ⟨_, (div_mul_cancel₀ _ p.ne').symm⟩
  rw [eq] at h₃ h₄
  rw [eq, mul_div_cancel_right₀ _ p.ne']
  refine le_of_mul_le_mul_left (a := exc N A * (T.unit * α.area * M.rank)) ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_left (k.hull_le l) (show 0 ≤ ε * exc N A * (T.unit * α.area * M.rank) by positivity)]

theorem star_absorbs : ∃ W : ℝ, ∀ {ι : Type} [Fintype ι] {T L} {α : ι → Cell G} {w}, v.StarAt T L α → T.width + ∑ i, (L i).width = w →
    W • (1 + S.bound • ∑ i, (α i).peak) ≤ w → ∀ᶠ β : Cell G in G.thin, ∀ Λ ≥ 0,
      β.area * (X * (v.pad T β * ∏ i, v.pad (L i) (α i))).hull v.const (Λ / β.area) ≤ (1 + ε) * G.vol w + ε * Λ := by
  obtain ⟨W, h⟩ := v.hull_mul_le o (half_pos e)
  obtain ⟨R, r, wr⟩ := v.exists_frame (Width.pos_const.2 (lt_max_of_lt_right (b := W) one_pos))
  obtain ⟨γ, h, f, z⟩ := ((h R r (by simp [wr])).and ((S.thin_fits (v.subset r)).and Cell.thin_ne_zero)).exists
  obtain ⟨C, c, eq⟩ := le_iff_exists_nonneg_add.1 ((one_le_div o.pos).2 X.rank_le_size)
  have lim : Tendsto (fun δ : ℝ => (1 + C) * G.vol (1 + δ • (2 + 3 * R.width)) - C * (1 - G.slack 1 (δ • 1)) + (1 + 2 * C) * G.vol (δ • 1)) (𝓝[>] 0) (𝓝 1) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, small, d, d1⟩ := ((lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ e))).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨τ, t, t1, t2⟩ : ∃ τ > 0, τ ≤ 1 ∧ (1 + C) * τ ≤ ε / 2 :=
    ⟨min 1 (ε / 2 / (1 + C)), by positivity, min_le_left .., (le_div_iff₀' (by positivity)).1 (min_le_right ..)⟩
  refine ⟨δ⁻¹, fun {ι _ T L α w} s hw big => ?_⟩
  have y := Leaves.width ⟨s.leaf, s.fits, s.ne_zero⟩
  have y' := (v.width_pad' r f z).mul y
  have w0 : w.Pos := hw ▸ T.width_pos.add (sum_nonneg fun i _ => (L i).width_pos.le)
  have v0 := (G.vol_pos w0).le
  filter_upwards [s.le_hull hw t, y'.hull_le T.width_pos t, S.thin_fits (v.subset s.root), Cell.thin_ne_zero] with β lo hi g β0 Λ l
  have a := Cell.area_pos.2 β0
  have n := div_nonneg l a.le
  have m := (v.over_pad s.root g β0).top.mul y.over.top
  obtain le | le := le_total Λ (G.vol w)
  · linarith [(le_div_iff₀' a).1 ((o.top.mul m).hull_le n), mul_nonneg e.le l, mul_nonneg e.le v0]
  have h₁ := Sys.hull_le_mul v.rich (o.top.mul m).1 (v.over_pad r f z) n
  rw [mul_assoc, mul_comm _ (v.pad R γ)] at h₁
  replace h₁ := mul_le_mul_of_nonneg_left (h₁.trans (h _ m _ n)) a.le
  rw [← eq, mul_left_comm (v.pad R γ), mul_add, mul_left_comm β.area (ε / 2), mul_div_cancel₀ _ a.ne'] at h₁
  replace lo := lo Λ l
  replace hi := hi T s.root rfl Λ l
  have p0 : 0 ≤ S.bound • ∑ i, (α i).peak := smul_nonneg S.bound_pos.le (sum_nonneg fun i _ => (α i).peak_nonneg)
  have q0 := (T.width_pos.add y'.nonneg).le
  rw [sum_add_distrib, ← mul_sum, ← smul_sum, add_left_comm T.width, ← add_assoc T.width, hw] at hi q0
  generalize S.bound • ∑ i, (α i).peak = p at *
  replace big (i) : 1 + p i ≤ δ * w i := (inv_mul_le_iff₀ d).1 (big i)
  have p1 (i) : 0 ≤ p i := p0 i
  have k₁ := G.slack_mono (w := w * 1) (q := w * δ • 1) p0 (fun i => by dsimp; linarith [big i]) fun i => by dsimp; nlinarith [w0 i]
  have k₂ := G.vol_mono (b := w * (1 + δ • (2 + 3 * R.width))) q0 fun i => by dsimp; nlinarith [big i, p1 i, R.width_pos i]
  have k₃ := G.vol_mono (b := w * δ • 1) zero_le_one fun i => by dsimp; linarith [big i, p1 i]
  rw [G.slack_mul, mul_one] at k₁
  rw [G.vol_mul] at k₂ k₃
  rw [G.vol_one] at k₃
  grw [min_eq_right le, k₁] at lo
  grw [k₂] at hi
  linarith [mul_le_mul_of_nonneg_left lo c, mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 + C by positivity), mul_le_mul_of_nonneg_left t2 l,
    mul_le_mul_of_nonneg_left small v0, mul_le_mul_of_nonneg_left (t1.trans k₃) (show 0 ≤ 1 + 2 * C by positivity)]

theorem absorbs : ∃ W, ∀ T ∈ v.frames, W ≤ T.width.least → ∀ᶠ β : Cell G in G.thin, ∀ Λ ≥ 0,
    β.area * (X * v.pad T β).hull v.const (Λ / β.area) ≤ (1 + ε) * G.vol T.width + ε * Λ := (v.star_absorbs o e).imp fun W h T m w => by
  simpa using h (ι := Empty) (L := nofun) (α := nofun) ⟨m, nofun, nofun, nofun, by simp [T.width_pos.le]⟩ rfl fun i => by simpa using Width.le_least.1 w i

end SteinbergForms.Variety.Var
