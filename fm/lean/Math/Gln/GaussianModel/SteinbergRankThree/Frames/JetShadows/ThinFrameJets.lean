import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Stack
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Profile G} {A B X Y Z : Ω.Sub ι} {N C Q : Ω.Sub Unit} {R : Set Site} {ε σ τ : ℝ}

theorem acts_K_eq_zero (e : S.IsCell E) (m : T ∈ v.frames) (f : S.Fits T α) (i : Margin α E E') : v.acts E (T.K v.pt E') (T.K v.pt α) = 0 := by
  obtain ⟨T', m', c, g, d⟩ := (v.fresh_mem.and <| (v.fresh_fits e.1).and <| (v.fresh_fits f.small).and (v.fresh_disjoint T.countable)).exists
  rw [v.acts_eq m' c (v.dom_K m d α) (v.dom_K m d E').2, excess_eq_zero₂.2, zero_div]
  grw [v.jets_K m' c m d g f, pow_unit, inf_comm, ← T'.K_zero v.pt, S.le_D_sup g f d c _ (by simpa using i), inf_le_left]

theorem le_acts_K (e : S.IsCell E') (m : T ∈ v.frames) (c : S.Fits T E) (f : S.Fits T α) (f' : S.Fits T α.star) (i : Margin α.star E E')
    (l : Y ≤ T.space.pow ι) : α.area * exc Y ((T.K v.pt E).pow ι) ≤ E'.area * v.acts E' Y ((T.K v.pt α).pow ι) := by
  obtain ⟨R, r, s, y⟩ := Site.exists_large ((Site.eventually_subset T.countable).and (eventually_on Y))
  obtain ⟨T', m', e', w, n⟩ := v.exists_fits_off r e.1 T.width
  have d := n.mono_right s
  have g := f'.of_width_le e'.mem w
  obtain ⟨Q, q, o, t, u, k⟩ := v.exists_compl_K m' g r n
  have q' : v.dom T (Q.pow ι) := Class.pow _ (v.dom_const q (On.mono o (by simpa)))
  have j := v.jets_jets_le (A := (⊥ : Ω.Sub ι)) m m' (Class.bot _) (Class.bot _) ⟨⟨c, f, f'⟩, ⟨e', f.of_width_le e'.mem w, g⟩, i, d⟩
  have h := v.jets_inf m c (Class.pow _ (v.dom_K m' d.symm α.star)) q'
  rw [v.jets_bot m f, bot_sup_eq] at j
  rw [← Lin.Sub.pow_inf, t, pow_bot, v.jets_bot m c, v.jets_const m c (Class.pow _ q) q'.2] at h
  refine le_of_mul_le_mul_left ?_ T'.unit_pos
  rw [← mul_assoc, ← mul_assoc, ← v.excess_jets_eq_acts m' e' (Class.pow _ (v.dom_K m d α)) (On.compl y n), ← α.area_star, ← k, mul_comm,
    ← excess_inf_pow₃ (On.indep_compl y o) (On.indep_compl (Class.pow _ (On.mono (T.on_K ..) s)) o), excess_inf_of_le₈ inf_le_right, h,
    Frame.mark, excess_inf_of_le₈ (le_sup_of_le_right (le_inf inf_le_right (inf_le_of_left_le l)))]
  grw [← j, excess_inf_of_le₈ (inf_le_of_left_le l), ← u, ← le_sup_right]

theorem thin_excess_shade_kernel_le (e : S.IsCell ψ) (p : 0 < ε) (l : ε ≤ 1) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames, S.Fits T ψ → S.Fits T α ∧
    exc (v.shade ψ ((1 - ε) * (α.area / ψ.area)) (T.K v.pt α)) (T.K v.pt ψ) ≤ 2 * ε * (T.unit * ψ.area) := by
  have q := e.pos
  obtain ⟨φ, i', -, -, hi⟩ := ψ.exists_outside univ_mem (mul_pos (pow_pos p 2) q)
  obtain ⟨δ, d, lo⟩ := ψ.exists_lower_area (mul_pos (pow_pos p 2) q)
  have w : ∀ᶠ α : Profile G in thin G, ∀ {T}, S.Fits T ψ → S.Fits T α := by
    filter_upwards [thin_support S.nhd_mem, tendsto_peak_thin.eventually (ge_mem_nhds (Divisor.peak_pos.2 e.2))] with α s k T f
    exact ⟨f.mem, s, (mul_le_mul_of_nonneg_left k S.bound_pos.le).trans f.wide⟩
  filter_upwards [w, i'.margin_left, tendsto_star_thin.eventually (w.and (ψ.inside_lower d).margin_left), S.thin_isCell,
    tendsto_area_thin.eventually (gt_mem_nhds q)] with α f i g z small T m c
  have a := v.field_K m α
  have r := div_pos z.pos q
  have h := v.shade_max e a ((1 - ε) * (α.area / ψ.area)) (T.K v.pt φ)
  have k := v.le_acts_K e m (c.lower δ) (f c) (g.1 c) g.2 (Y := v.shade ψ ((1 - ε) * (α.area / ψ.area)) (T.K v.pt α))
    (by simpa using v.shade_le_const e a (v.const_space m) (T.K_le ..) (by nlinarith [(div_lt_one q).2 small]))
  generalize v.shade ψ _ (T.K v.pt α) = Y at *
  simp only [pow_unit] at k
  rw [← div_le_iff₀' q, mul_div_right_comm] at k
  rw [v.acts_K_eq_zero e m (f c) i] at h
  have x : exc Y (T.K v.pt (ψ.lower δ)) ≤ (1 - ε) * (rk Y - rk (T.K v.pt φ)) := le_of_mul_le_mul_left (by linarith) r
  have u := T.unit_pos
  have n := sub_nonneg.2 l
  have y := excess_triangle₄ Y (T.K v.pt (ψ.lower δ)) (T.K v.pt ψ)
  grw [rk_le_rk_add_excess Y (T.K v.pt φ), add_sub_cancel_left, excess_triangle₄ Y (T.K v.pt ψ) (T.K v.pt φ), T.exc_le _ i'.le, hi] at x
  grw [x, T.exc_le _ (ψ.lower_le_self δ), ← lo] at y
  exact ⟨f c, le_of_mul_le_mul_left (by linarith [mul_pos (mul_pos (pow_pos p 3) q) u]) p⟩

theorem thin_shade_K (e : S.IsCell ψ) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames, S.Fits T ψ →
    ∫ τ in 0..1, dist (v.shade ψ τ (T.K v.pt α)) (if τ < α.area / ψ.area then T.K v.pt ψ else T.space) ≤ ε * (T.unit * α.area) := by
  obtain ⟨θ, q, t⟩ := exists_between (lt_min one_pos (div_pos p (by norm_num : (0 : ℝ) < 6)))
  replace ⟨t, l⟩ := lt_min_iff.1 t
  filter_upwards [v.thin_excess_shade_kernel_le e q t.le, tendsto_area_thin.eventually (ge_mem_nhds e.pos)] with α h small T m c
  replace ⟨f, h⟩ := h T m c
  have a := v.field_K m α
  have r₀ := div_nonneg α.area_nonneg e.pos.le
  have r₁ := (div_le_one e.pos).2 small
  have mul := div_mul_cancel₀ α.area e.pos.ne'
  generalize α.area / ψ.area = r at *
  have step (s) : IntervalIntegrable (fun τ : ℝ => if τ < s then (1 : ℝ) else 0) volume 0 1 := Antitone.intervalIntegrable fun _ _ _ => by grind
  have int {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 1) : ∫ τ in 0..1, (if τ < s then (1 : ℝ) else 0) = s := by
    have : Set.Iio s ∩ Set.Ioc 0 1 = Set.Ioo 0 s := by grind
    simpa [intervalIntegral.integral_of_le, this, lo, Set.indicator] using integral_indicator_one (μ := volume.restrict (.Ioc 0 1)) (measurableSet_Iio (a := s))
  have i : IntervalIntegrable (fun τ => rk (v.shade ψ τ (T.K v.pt α))) volume 0 1 := by simpa using v.integrable_rk_shade e a ⊤ 0 1
  have i₁ := (step r).const_mul ((1 + 4 * θ) * (T.unit * ψ.area))
  have i₂ := (step ((1 - θ) * r)).const_mul (2 * (T.unit * ψ.area))
  have i₃ := (intervalIntegrable_const (c := rk T.space)).sub i
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine (integral_mono_of_nonneg (.of_forall fun _ => dist_nonneg) (((i₁.sub i₂).add i₃).1.mono_set Set.Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun τ s => ?_)).trans ?_
  · have le := v.shade_le_const e a (v.const_space m) (T.K_le ..) s.2
    have k := S.rk_sub_rk_K c v.pt
    simp only [dist_eq_two_mul_excess]
    split_ifs with x y y
    · grw [← v.shade_mono e a a le_rfl y.le] at h; linarith
    · linarith [(excess_mono₃ le le_rfl).trans_eq (S.exc_K c v.pt), mul_pos q (mul_pos T.unit_pos e.pos)]
    · nlinarith
    · simp [excess_eq_zero₂.2 le]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_add (i₁.sub i₂) i₃,
      intervalIntegral.integral_sub i₁ i₂, intervalIntegral.integral_sub intervalIntegrable_const i, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int r₀ r₁, int (by nlinarith) (by nlinarith), v.integral_rk_shade e a, intervalIntegral.integral_const,
      sub_zero, one_smul, S.rk_sub_rk_K f, ← mul]
    linarith [mul_le_mul_of_nonneg_left l.le (mul_nonneg (mul_pos T.unit_pos e.pos).le r₀)]

variable {v} in
theorem IsJets.into {A B B' : Ω.Sub Unit} (h : v.IsJets E A B) (e : S.IsCell E) (a : v.field A) (h' : v.IsJets E A B') (c : v.const N) (l : A ≤ N)
    (p : 0 < ε) : Into v.const ε (sys N B) (sys N B') := by
  obtain z | z := (exc_nonneg N A).eq_or_lt'
  · have k {B} (h : v.IsJets E A B) := (h.le_const e a c l).antisymm (h.const_le e a c (excess_eq_zero₂.1 z))
    rw [k h, k h']; exact (Into.refl ..).mono p.le
  obtain ⟨f, m, b, n, d⟩ := h.exists_auto e a h' c l (mul_pos p z)
  refine into_sys m n.le ((h.excess_eq_of_const_of_le e a c l).trans (h'.excess_eq_of_const_of_le e a c l).symm) ?_
  grw [dist_inf_inf, dist_self, zero_add, h.excess_eq_of_const_of_le e a c l, ← d, ← f.dist_preimage_le (f.image B), f.preimage_image, f.injective_iff.1 b.1, sup_bot_eq]

omit [IsRich Ω] in
theorem _root_.SteinbergRankThree.IsEnergyMinimisingPair.into_sup_inf {k : SubField Ω} {V V' : Ω.Sub Unit} (i : IsCompl V V') (c : k V) (c' : k V') (l : C ≤ N) (n : On R N) (o : On R C)
    (x : On Rᶜ V) (x' : On Rᶜ V') (z : V ≠ ⊥) : Into k 0 (sys N (C ⊔ N ⊓ V')) (sys N C) ∧ Into k 0 (sys N C) (sys N (C ⊔ N ⊓ V')) := by
  have h {N A N' A'} {f : Ω.Map Unit Unit} (c : k f.graph) (l : f.image N ≤ N') (a : f.image A ≤ A') (e : exc N A = exc N' A')
      (r : exc (f.image N) A' = exc N' A') : Into k 0 (sys N A) (sys N' A') := into_sys c l e <| by
    rw [← IsEnergyMinimisingPair.excess_preimage_eq_excess_image₃, ← e, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at r
    simpa using eq_of_le_of_rk_le (inf_le_inf_left N (Lin.Map.image_le_iff.1 a)) (by linarith)
  have split {N : Ω.Sub Unit} (n : On R N) : N ⊓ V ⊔ N ⊓ V' = N := by rw [← (On.indep_compl n x).inf_sup (On.indep_compl n x'), i.sup_eq_top, inf_top_eq]
  have im {N} (n : On R N) : (projAlong i).image N = N ⊓ V := by
    conv_lhs => rw [image_projAlong, ← split n, sup_assoc, sup_eq_right.2 (inf_le_right (b := V')), sup_inf_assoc_of_le _ inf_le_right, i.symm.inf_eq_bot, sup_bot_eq]
  have e : exc N (C ⊔ N ⊓ V') = exc (N ⊓ V) C := by
    have a := excess_inf_sup_of_on_compl₂ n o x (Class.bot _)
    have b := rk_sup_inf_pow (On.indep_compl n x') (On.indep_compl o x') l
    simp only [pow_unit, sup_bot_eq] at a b
    rw [a, excess_of_ge₂ (sup_le l inf_le_left), b, excess_of_ge₂ l, excess_bot₂, eq_sub_of_add_eq (rk_add_of_isCompl i)]; simp; ring
  rw [← into_mul_const_right c z, ← into_mul_const_left (X := sys N C) c z, sys_mul n o x (Class.bot _), sup_bot_eq]
  refine ⟨h (hasMap_projAlong i c c') (im n).le ?_ e (by rw [im n]), h (f := 1) Class.HasMap.one (by simp) (by simp) e.symm ?_⟩
  · grw [Lin.Map.image_sup, im o, image_projAlong, sup_eq_right.2 (inf_le_right (b := V')), i.symm.inf_eq_bot, sup_bot_eq, inf_le_left]
  · rw [Lin.Map.image_one, exc, exc, sup_left_comm, split n, sup_left_comm N, sup_inf_self]

theorem thin_into_pad (e : S.IsCell ψ) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames, S.Fits T ψ → ∀ B, v.IsJets ψ (T.K v.pt α) B →
    Into v.const ε (sys T.space B) (v.pad T ψ) ∧ Into v.const ε (v.pad T ψ) (sys T.space B) := by
  filter_upwards [v.thin_shade_K e (half_pos p), v.thin_excess_shade_kernel_le e one_pos le_rfl, S.thin_isCell, tendsto_area_thin.eventually (ge_mem_nhds e.pos)]
    with α h f z small T m c B b
  replace h := h T m c
  have a := v.field_K m α
  have n := v.const_space m
  have r₀ := div_pos z.pos e.pos
  have r₁ := (div_le_one e.pos).2 small
  have mul := div_mul_cancel₀ α.area e.pos.ne'
  generalize α.area / ψ.area = r at *
  obtain ⟨u, R, w, k, -, d, o⟩ := IsEnergyMinimisingPair.exists_label v.rich T.countable
  replace o : u.In (On T.sitesᶜ) := fun V => On.compl (o V) d
  have j := v.isJets_stack e a w k (o.off_compl (T.on_K ..))
  have rV : rk (u (.Iio r)) = r := by
    have : Set.Iio r ∩ Set.Ioc 0 1 = Set.Ioo 0 r := by grind
    simp [u.rk_eq measurableSet_Iio, show u.law = _ from w, this, r₀.le]
  have rV' : rk (u (.Iio r)ᶜ) = 1 - r := by rw [u.rk_eq measurableSet_Iio.compl, probReal_compl_eq_one_sub measurableSet_Iio, ← u.rk_eq measurableSet_Iio, rV]
  have top : u (.Iio r) ⊔ u (.Iio r)ᶜ = ⊤ := eq_of_le_of_rk_le le_top <| by
    rw [← u.union measurableSet_Iio measurableSet_Iio.compl, Set.union_compl_self, u.rk_eq .univ]; simp
  have i : IsCompl (u (.Iio r)) (u (.Iio r)ᶜ) := .of_eq (by
    have h := rk_sup_add_inf (u (.Iio r)) (u (.Iio r)ᶜ)
    rw [top, rV, rV'] at h; simpa using h) top
  rw [← w.dist_eq (v.hasIntegral_stack e a (o.off_compl (T.on_K ..))) (((Label.hasIntegral_const (o.off_compl (T.on_K v.pt ψ))).sup
    ((Label.hasIntegral_const (o.off_compl T.on_space)).inf (u.hasIntegral_event (measurableSet_Iio (a := r)).compl))).congr fun τ => by
      by_cases h : τ < r <;> simp [h, -Set.compl_Iio]), pow_unit] at h
  have ⟨i₁, i₂⟩ := IsEnergyMinimisingPair.into_sup_inf i (k _) (k _) (T.K_le v.pt ψ) T.on_space (T.on_K ..) (o _) (o _) fun h => r₀.ne' (rV ▸ rk_eq_zero.2 h)
  have x := (j.excess_eq_of_const_of_le e a n (T.K_le ..)).trans (S.exc_K (f T m c).1 _)
  have y : exc T.space (T.K v.pt ψ ⊔ T.space ⊓ u (.Iio r)ᶜ) = T.unit * α.area := by
    rw [excess_of_ge₂ (by simp), ← pow_unit (u _), rk_sup_inf_pow (On.indep_compl T.on_space (o _)) (On.indep_compl (T.on_K ..) (o _)) (T.K_le ..), rV', ← mul,
      S.rk_K c, T.rk_space]
    ring
  have near {B B'} (x : exc T.space B = T.unit * α.area) (y : exc T.space B' = T.unit * α.area) (h : dist B B' ≤ ε / 2 * (T.unit * α.area)) :
      Into v.const (ε / 2) (sys T.space B) (sys T.space B') :=
    into_sys (f := 1) Class.HasMap.one (by simp) (x.trans y.symm) (by grw [dist_inf_inf, x]; simpa using h)
  exact ⟨(((b.into e a j n (T.K_le ..) (half_pos p)).trans (near x y h)).trans i₁).mono (by simp),
    (i₂.trans ((near y x (by rwa [dist_comm])).trans (j.into e a b n (T.K_le ..) (half_pos p)))).mono (by simp)⟩

end SteinbergRankThree.Surface.Var
