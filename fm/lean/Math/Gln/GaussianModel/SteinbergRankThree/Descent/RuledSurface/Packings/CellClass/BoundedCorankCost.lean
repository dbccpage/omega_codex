import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Stars Filter Topology Finset
variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {T T' : Frame Ω G P} {α β χ C : Profile G} {K A N R : Ω.Sub Unit} {x : P}
  {c ε Λ : ℝ}

theorem thin_room {q : Profile G → Prop} (h : ∀ᶠ χ in thin G, q χ) (e : 0 < ε) :
    ∀ᶠ α : Profile G in thin G, ∃ χ, q χ ∧ α.Inside χ ∧ χ.area ≤ (1 + ε) * α.area := by
  obtain ⟨V, m, δ, d, h⟩ := eventually_thin.1 h
  filter_upwards [thin_support (interior_mem_nhds.2 m), thin_ne_zero, tendsto_peak_thin.eventually_lt_const d] with α s z p
  obtain ⟨χ, i, s, l, a⟩ := α.exists_outside (subset_interior_iff_mem_nhdsSet.1 s) (lt_min (sub_pos.2 p) (mul_pos e (area_pos.2 z)))
  grw [min_le_left] at l; grw [min_le_right] at a
  exact ⟨χ, h χ (ne_bot_of_le_ne_bot z i.le) ((subset_tsupport _).trans s) (peak_le.1 (by linarith)), i, by linarith⟩

theorem rawHull_le_add_relations {k : SubField Ω} (n : 0 ≤ Λ) (r : k R) (l : R ≤ A) (N K) : rawHull k Λ N A ≤ rawHull k Λ K A + exc N (R ⊔ K) := by
  refine sub_le_iff_le_add.1 (le_rawHull fun Y y => ?_)
  grw [rawHull_le n (Class.sup _ r y), excess_triangle₄ N (R ⊔ K), excess_sup_sup R K, excess_sup_le₂ R Y, excess_eq_zero₂.2 l, excess_self₃]
  linarith

namespace Surface.Var
variable [Complete Ω] {S : Surface Ω G P} (v : S.Var)

structure HasProductCorankLeCost (T : Frame Ω G P) (K : Ω.Sub Unit) (c : ℝ) : Prop where
  mem : T ∈ v.frames
  const : v.const K
  le : K ≤ T.space
  sites : On T.sites K
  nonneg : 0 ≤ c
  out {T' : Frame Ω G P} {χ : Profile G} : T' ∈ v.frames → S.Fits T χ → S.Fits T' χ → Disjoint T.sites T'.sites →
    exc (T.space ⊓ T'.space) (T.D T' χ ⊔ K ⊓ T'.space) ≤ T.unit * c * (T'.unit * χ.area)

variable {v}

theorem hasProductCorankLeCost_K (r : v.Rational x) (m : T ∈ v.frames) (f : S.Fits T C) : v.HasProductCorankLeCost T (T.K x C) C.area :=
  ⟨m, r T m C, T.K_le .., T.on_K .., C.area_nonneg, fun _ a b d => (S.excess_diagonal_jets₂ a b d f x).le⟩

theorem thin_fits_star (m : T ∈ v.frames) : ∀ᶠ χ : Profile G in thin G, S.Fits T χ.star := by
  simpa using (⊥ : Level G).tendsto_star.eventually (p := S.Fits T) (by simpa using S.thin_fits (v.subset m))

variable (S) in
theorem nhd_mem_bot : S.nhd ∈ 𝓝ˢ ((⊥ : Level G) : Set G) := show S.nhd ∈ 𝓝ˢ {1} from nhdsSet_singleton (X := G) ▸ S.nhd_mem

namespace HasProductCorankLeCost
variable (h : v.HasProductCorankLeCost T K c)
include h

theorem raw_pad_mul_le₂ (m : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (f : S.Fits T χ.star) (w : T.width ≤ T'.width) (i : InGraphs χ β α) (o : On T.sites A)
    (l : T.K v.pt α ≤ A) (n : 0 ≤ Λ) :
    (v.pad T' β * sys T.space A).raw v.const Λ ≤ (v.pad T' β * sys K A).raw v.const Λ + T.unit * c * (T'.unit * χ.area) := by
  have e {N} (n : On T.sites N) : v.pad T' β * sys N A = _ := (mul_comm ..).trans (sys_mul n o (On.compl T'.on_space d) (On.compl (T'.on_K ..) d))
  have f' := f.of_width_le (v.subset m) w
  grw [e T.on_space, e h.sites, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, ← χ.area_star, ← h.out m f f' d]
  exact rawHull_le_add_relations n (v.const_D h.mem m d f f') ((T.D_le_box T' v.pt (inGraphs_star.2 i)).trans (by unfold Frame.box; order)) ..

theorem generates : ∀ᶠ α in thin G, exc K (T.K v.pt α) = T.unit * α.area := by
  filter_upwards [thin_room (thin_fits_star h.mem) one_pos, S.thin_fits (v.subset h.mem)] with α ⟨χ, f, i, _⟩ fit
  suffices exc T.space (T.K v.pt α ⊔ K) ≤ 0 by
    have e := Hulls.exc_sup_eq_sub_of_le h.le (T.K v.pt α)
    linarith [S.exc_K fit v.pt, exc_nonneg T.space (T.K v.pt α ⊔ K)]
  by_contra! p
  obtain ⟨W, w, big⟩ := ((eventually_ge_atTop T.width).and (((tendsto_atTop_add_const_right _ (-1) (tendsto_pow_atTop two_ne_zero)).atTop_mul_const
    p).eventually_gt_atTop (T.unit * c * χ.area))).exists
  obtain ⟨T', m, rfl, d⟩ := v.exists_frame_off T.countable (T.width_pos.trans_le w)
  obtain ⟨β, full, g, z, fit⟩ := ((Level.thin_bot (G := G) ▸ v.le_hull_pad (nhd_mem_bot S) m one_pos).and
    (i.inGraphs.and (thin_ne_zero.and (S.thin_fits (v.subset m))))).exists
  have n := div_nonneg (sq_nonneg T'.width) β.area_nonneg
  have a := (Sys.unnormalizedHull_le_mul v.rich (v.source_pad m β) (Sys.source_mem_sys.2 (v.const_space h.mem)) n).trans
    (h.raw_pad_mul_le₂ m d.symm f w g (Class.sup _ (T.on_K v.pt α) h.sites) le_sup_left n)
  grw [Sys.raw_le_mul_rank (Sys.source_mem_mul (v.source_pad m β) (Sys.source_mem_sys.2 h.const)) n, (v.over_pad m fit z).raw_eq_rank_mul_hull] at a
  simp only [Sys.rank_mul, Sys.rank_sys, excess_eq_zero₂.2 le_sup_right, v.rank_pad fit] at a
  linarith [mul_le_mul_of_nonneg_left full (mul_pos T'.unit_pos p).le, mul_lt_mul_of_pos_left big T'.unit_pos]

theorem le_hull (m : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (w : T.width ≤ T'.width) (e : 0 < ε) : ∀ᶠ α in thin G, ∀ᶠ β : Profile G in thin G,
    (T'.width + T.width) ^ 2 - (c + ε) ≤ β.area * (v.pad T' β * sys K (T.K v.pt α)).hull v.const ((T'.width + T.width) ^ 2 / β.area) := by
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt e (c + 2)
  filter_upwards [thin_room (thin_fits_star h.mem) p, S.thin_fits (v.subset h.mem), thin_ne_zero, h.generates,
    ((tendsto_peak_thin.const_mul S.bound).const_mul (14 * (T'.width + T.width))).eventually_le_const (u := δ) (by simpa)] with α ⟨χ, f, i, near⟩ fit z r pk
  filter_upwards [Level.thin_bot (G := G) ▸ Leaves.le_hull (ι := Unit) (nhd_mem_bot S) T'.width_pos
    ⟨fun _ => h.mem, fun _ => fit, fun _ => Level.bot_fixes, fun _ => z⟩ rfl rfl (by simpa using fit.wide.trans w) p,
    i.inGraphs, thin_ne_zero, S.thin_fits (v.subset m)] with β full g z' fit'
  replace full := full T' m rfl _ (sq_nonneg (T'.width + T.width))
  simp only [Fintype.sum_unique, Fintype.prod_unique, min_self] at full
  have a := h.raw_pad_mul_le₂ m d f w g (T.on_K ..) le_rfl (div_nonneg (sq_nonneg (T'.width + T.width)) β.area_nonneg)
  have := T.unit_pos; have := T'.unit_pos; have := area_pos.2 z; have := area_pos.2 z'; have := h.nonneg
  grw [near, ← pad] at a
  simp only [Sys.hull_eq_div, Sys.rank_mul, Sys.rank_sys, v.rank_pad fit, v.rank_pad fit', r] at full ⊢
  linear_combination (norm := (apply le_of_eq; field)) full + a / (T.unit * T'.unit * α.area) + pk + small.le

end HasProductCorankLeCost
end Surface.Var
end SteinbergRankThree
