import Gln.GaussianModel.SteinbergRankThree.Surface.Jets.VanishingOrders
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Profile G} {A B X Y Z : Ω.Sub ι} {U : Level G} {ε : ℝ}

omit [Complete Ω] [IsRich Ω] in
theorem _root_.SteinbergRankThree.Jets.sup_pow_inf {Q R : Ω.Sub Unit} (q : Indep A Q) (r : Indep A R) : A ⊔ (Q ⊓ R).pow ι = (A ⊔ Q.pow ι) ⊓ (A ⊔ R.pow ι) := by
  refine eq_of_le_of_rk_le (by rw [Lin.Sub.pow_inf]; exact sup_inf_le) ?_
  have h := rk_sup_add_inf (A ⊔ Q.pow ι) (A ⊔ R.pow ι)
  rw [← sup_sup_distrib_left, ← Lin.Sub.pow_sup, rk_sup_pow q, rk_sup_pow r, rk_sup_pow (q.sup_right r), eq_sub_of_add_eq (rk_sup_add_inf Q R)] at h
  rw [rk_sup_pow (q.inf_right r)]; linarith

theorem excess_jets_le_of_vanishes (m : T ∈ v.frames) (e : S.Fits T E) (a : v.dom T A) (c : v.Vanishes E' Y X) (l : Y ≤ T.space.pow ι)
    (f : S.Fits T α) (f' : S.Fits T α.star) (i : Margin α.star E E') (s : tsupport E' ⊆ S.nhd) :
    exc Y (v.jets T E A) * α.area ≤ E'.area * exc X (v.jets T α A) := by
  refine v.dom_induction m
    (p := fun {ι} _ A => ∀ Y X : Ω.Sub ι, v.Vanishes E' Y X → Y ≤ T.space.pow ι → exc Y (v.jets T E A) * α.area ≤ E'.area * exc X (v.jets T α A)) a
    (fun {ι} _ Z B z Y X c l => ?_) (fun g B b h Y X c l => ?_) (fun B b t h Y X c l => ?_) Y X c l
  · obtain ⟨R, -, r, o⟩ := On.exists_countable_family (X := ![Y, Z, B]) fun _ => on_univ _
    have oY : On R Y := o 0
    have oZ : On R Z := o 1
    have oB : On R B := o 2
    obtain ⟨T', m', e', w, d, y', c⟩ := (v.fresh_mem.and <| (v.fresh_fits s).and <| (v.fresh_wide T.width).and <|
      (v.fresh_disjoint (T.countable.union r)).and <| (v.fresh_dom c.1).and c.2).exists
    have ⟨d₁, d₂⟩ := Set.disjoint_union_right.1 d
    have g := f'.of_width_le e'.mem w
    obtain ⟨Q, q, o, t, u, n⟩ := v.exists_compl_K m' g (T.countable.union r) d
    have q' : v.dom T (Q.pow ι) := Class.pow _ (v.dom_const q (On.mono o (by simp)))
    have k := v.dom_K m' d₁.symm α.star
    have k' := v.dom_K m d₁ α
    have z' := v.dom_const z.const (On.compl oZ d₂)
    have b := z.dom
    have j : v.jets T' E' (Z ⊔ (T.K v.pt α).pow ι) ⊓ T.space.pow ι ≤ v.jets T E (B ⊔ (T'.K v.pt α.star).pow ι) := by
      rw [v.jets_sup m' e' z' (Class.pow _ k'), v.jets_const m' e' z.const z'.2, v.jets_pow m' e' k', v.jets_K m' e' m d₁ (f.of_width_le e'.mem w) f,
        v.jets_sup m e b (Class.pow _ k), v.jets_pow m e k, v.jets_K m e m' d₁.symm f' g, v.jets_of_spans m e z]
      grw [← v.inf_D_sup_le f' g d₁.symm e i, ← le_sup_left (a := Z), Lin.Sub.pow_inf, ← sup_inf_assoc_of_le _ z.le]
      exact inf_le_inf_right _ (sup_le (sup_le (le_sup_of_le_right (Lin.Sub.pow_mono le_sup_right)) (le_sup_of_le_left inf_le_left)) le_sup_right)
    have j' : v.jets T' E' (Z ⊔ (T.K v.pt α).pow ι) ⊓ (T.space.pow ι ⊓ Q.pow ι) ≤ v.jets T E B := by
      have h := sup_pow_inf (Frame.off_indep_K v.pt α.star (On.compl oB d₂)) (On.indep_compl (On.inr oB) o)
      rw [t, pow_bot, sup_bot_eq] at h
      grw [h, v.jets_inf m e (by in_class) (by in_class), ← j, ← v.jets_mono m e q' (Class.sup _ b q') le_sup_right,
        v.jets_const m e (Class.pow _ q) q'.2]
      exact le_inf (inf_le_inf_left _ inf_le_left) (le_sup_of_le_right (inf_le_right.trans (inf_comm ..).le))
    have x : On (T.sites ∪ R) (v.jets T E B) := v.jets_of_spans m e z ▸ Class.sup _ (On.inr oZ) (Class.pow _ (On.inl (T.on_K ..)))
    refine le_of_mul_le_mul_left ?_ T'.unit_pos
    rw [mul_left_comm, ← α.area_star, ← n, ← excess_inf_pow₃ (On.indep_compl (On.inr oY) o) (On.indep_compl x o), excess_inf_of_le₈ inf_le_right, ← mul_assoc,
      v.jets_of_spans m f z, ← v.excess_jets_jets m' e' y' (by in_class)]
    grw [← j', excess_inf_of_le₈ (inf_le_inf_right _ l)]
    exact excess_mono₃ ((inf_le_inf_left _ (Lin.Sub.pow_mono (T'.K_zero _ ▸ u ▸ le_sup_right))).trans (c 0 E' e' le_add_self)) le_rfl
  · rw [v.jets_comap m e b, v.jets_comap m f b, excess_inf_of_le₈ l, excess_comap_eq]
    grw [h _ _ (c.map g) (map_le_iff.2 (l.trans (pow_le_comap ..))), ← excess_comap_eq]
    exact mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl inf_le_left) E'.area_nonneg
  · have k (Y : Ω.Sub ι) : Continuous (exc Y) := by fun_prop
    exact le_of_tendsto_of_tendsto' ((((k _).tendsto _).comp (v.tendsto_jets m e a b t)).mul_const _)
      ((((k _).tendsto _).comp (v.tendsto_jets m f a b t)).const_mul _) fun n => h n Y X c l

theorem excess_jets_mul_le (m : T ∈ v.frames) (e : S.Fits T E) (a : v.dom T A) (c : v.const Y) (l : Y ≤ T.space.pow ι) (f : S.Fits T α)
    (f' : S.Fits T α.star) (i : Margin α.star E E') (s : tsupport E' ⊆ S.nhd) : exc Y (v.jets T E A) * α.area ≤ E'.area * exc Y (v.jets T α A) :=
  v.excess_jets_le_of_vanishes m e a (v.vanishes_of_le c (v.const_le c) le_rfl) l f f' i s

variable (ι) in
theorem excess_fat_jets_le_thin_jets (e : S.Fits T E) (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (f : U.Fixes E.star) (p : 0 < ε) : ∀ᶠ α in U.thin, ∀ v : S.Var,
    T ∈ v.frames → ∀ A Y X : Ω.Sub ι, v.dom T A → v.Vanishes E Y X → Y ≤ T.space.pow ι →
      exc Y (v.jets T E A) ≤ E.area * (exc X (v.jets T α A) / α.area) + ε := by
  obtain ⟨η, q, r⟩ := exists_pos_mul_lt p (Nat.card ι)
  obtain ⟨δ, d, h⟩ := (T.eventually_K_lower E q).exists_gt
  filter_upwards [U.thin_ne_zero, S.level_fits u e.mem, U.tendsto_star.eventually ((S.level_fits u e.mem).and (f.margin_left (E.inside_lower d)))]
    with α z f i v m A Y X a c l
  have k := (le_div_iff₀ (Divisor.area_pos.2 z)).2 (v.excess_jets_le_of_vanishes m (e.lower δ) a c l f i.1 i.2 e.small)
  grw [excess_triangle₄ _ (v.jets T (E.lower δ) A), k, v.jets_of_le m e a (E.lower_le_self δ), sup_comm, excess_sup_self₁₀, ← v.K_le_jets T E, excess_pow,
    (excess_le_dist₂ ..).trans (h v.pt).le, r, mul_div_assoc]

theorem le_jets_of_frequently (m : T ∈ v.frames) (e : S.Fits T E) (a : v.dom T A) (c : v.Vanishes E Y X) (l : Y ≤ T.space.pow ι)
    (h : ∀ ε > 0, ∃ᶠ α in thin G, exc X (v.jets T α A) ≤ ε * α.area) : Y ≤ v.jets T E A := by
  refine excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))
  refine le_of_small (f := fun _ => exc Y (v.jets T E A)) (g := fun ε => E.area * ε + ε) fun ε p => ?_
  have k := excess_fat_jets_le_thin_jets ι (U := ⊥) e (mem_nhdsSet_iff_forall.2 fun _ h => Level.mem_bot.1 h ▸ S.nhd_mem) Level.bot_fixes p
  rw [Level.thin_bot] at k
  obtain ⟨α, h, k⟩ := ((h ε p).and_eventually k).exists
  have := E.area_nonneg
  grw [k v m A Y X a c l, div_le_of_le_mul₀ α.area_nonneg p.le h]

theorem thin_dist_jets (m : T ∈ v.frames) (a : v.dom T A) (p : 0 < ε) :
    ∀ᶠ α in thin G, dist (v.jets T α A) (T.mark v.pt α A) ≤ ε * α.area := by
  refine v.dom_induction m (p := fun A => ∀ ε > 0, ∀ᶠ α in thin G, dist (v.jets T α A) (T.mark v.pt α A) ≤ ε * α.area) a
    (fun Z B s ε p => ?_) (fun f B b h ε p => ?_) (fun B b t h ε p => ?_) ε p
  · filter_upwards [s.thin_dist m p, S.thin_fits (v.subset m)] with α h e
    rwa [v.jets_of_spans m e s]
  · filter_upwards [h ε p, S.thin_fits (v.subset m)] with α h e
    grw [v.jets_comap m e b, Frame.mark_comap _ _ b.2, dist_inf_inf, dist_comap_le]; simpa
  · obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p (2 * T.unit + 1)
    obtain ⟨n, d⟩ := (Metric.tendsto_nhds.1 t δ q).exists
    filter_upwards [h n δ q, S.thin_fits (v.subset m)] with α h e
    grw [dist_triangle4 _ (v.jets T α (B n)) (T.mark v.pt α (B n)), v.dist_jets m e a (b n), S.dist_mark e _ (b n).2 a.2, dist_comm A]
    linarith [mul_le_mul_of_nonneg_left d.le (mul_nonneg T.unit_pos.le α.area_nonneg), mul_le_mul_of_nonneg_left l.le α.area_nonneg]

theorem le_jets_of_mark (m : T ∈ v.frames) (e : S.Fits T E) (a : v.dom T A) (c : v.Vanishes E Y X) (l : Y ≤ T.space.pow ι)
    (h : ∀ ε > 0, ∃ᶠ α in thin G, exc X (T.mark v.pt α A) ≤ ε * α.area) : Y ≤ v.jets T E A :=
  v.le_jets_of_frequently m e a c l fun _ p => ((h _ (half_pos p)).and_eventually (v.thin_dist_jets m a (half_pos p))).mono fun α h => by
    grw [excess_triangle₄ _ (T.mark v.pt α A), h.1, excess_le_dist₂, dist_comm]; linarith [h.2]

variable {v} in
theorem IsSection.le_jets (h : v.IsSection T Y A) (m : T ∈ v.frames) (e : S.Fits T E) (a : v.dom T A) : Y ≤ v.jets T E A :=
  v.le_jets_of_mark m e a (v.vanishes_of_le h.const (v.const_le h.const) le_rfl) h.le fun _ p => (h.thin p).frequently

theorem fixed_dist_jets (m : T ∈ v.frames) (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (a : v.dom T A) (x : ∀ g ∈ U, v.act g A = A) (p : 0 < ε) :
    ∀ᶠ α in U.thin, dist (v.jets T α A) (T.mark v.pt α A) ≤ ε * α.area := by
  have := T.unit_pos
  obtain ⟨η, q, r⟩ := exists_pos_mul_lt p (2 * (1 + T.unit + Nat.card ι * T.unit))
  obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 ((S.thin_fits (v.subset m)).and (v.thin_dist_jets m a q))
  have o : IsOpen {g | dist (v.act g A) A < η} := isOpen_lt ((v.act.continuous a.1).dist continuous_const) continuous_const
  filter_upwards [U.thin_ne_zero, S.level_fits u (v.subset m), U.thin_support (o.mem_nhdsSet.2 fun g h => by simpa [x g h]),
    U.tendsto_peak.eventually (ge_mem_nhds d)] with α z e s k
  obtain ⟨W, w, s⟩ := compact_open_separated_mul_left α.hasCompactSupport o s
  obtain ⟨n, φ, g, t, j, lo, hi⟩ := α.exists_tiles (inter_mem n (inv_mem_nhds_one G w)) (mul_pos q (Divisor.area_pos.2 z))
  have tile (i) : exc (v.jets T α A) (A ⊔ (T.K v.pt ((φ i).about (g i))).pow ι) ≤ (η + T.unit * η) * (φ i).area := by
    obtain ⟨z, b, l⟩ := t i
    have l' (y) : φ i y ≤ α (y * g i) := by simpa using Divisor.le_def.1 l (y * g i)
    obtain ⟨f, h⟩ := h _ z (fun _ h => (b (subset_tsupport _ h)).1) fun y => (l' y).trans (Divisor.peak_le.1 k _)
    obtain ⟨y, z⟩ := DFunLike.ne_iff.1 z
    have near : dist (v.act (g i) A) A < η := s ⟨y⁻¹, (b (subset_tsupport _ z)).2, y * g i,
      subset_tsupport _ ((Divisor.apply_pos.2 z).trans_le (l' y)).ne', by simp⟩
    have K := v.field_K m (φ i)
    have N := v.const_le (v.const_space m)
    have a' : v.field A := a.1
    have c : v.act (g i) (T.mark v.pt (φ i) A) = T.mark v.pt ((φ i).about (g i)) (v.act (g i) A) := by
      simp (disch := in_class) only [Frame.mark, PHom.map_sup, PHom.map_inf, PHom.map_pow, v.act_K _ m, T.K_smul, v.act_const _ (v.const_space m)]
    rw [← (v.act (g i)).dist_eq (v.field_jets m f a) (by unfold Frame.mark; in_class), v.act_jets m f a (e.mono l), c] at h
    grw [le_sup_left.trans (v.jets_of_le m e a l).ge, ← T.excess_mark_right _ _ (v.jets_le ..), excess_triangle₄ _ (T.mark v.pt _ (v.act (g i) A)),
      (excess_le_dist₂ ..).trans h, S.excess_mark₂ (e.mono l) _ (v.dom_act a _).2 a.2, Divisor.area_about]
    linarith [mul_le_mul_of_nonneg_left ((excess_le_dist₂ ..).trans near.le) (mul_nonneg this.le (φ i).area_nonneg)]
  have sum (s : Finset (Fin n)) : exc (v.jets T α A) (A ⊔ (T.K v.pt (s.sup fun i => (φ i).about (g i))).pow ι) ≤
      (η + T.unit * η) * ∑ i ∈ s, (φ i).area := by
    induction s using Finset.cons_induction with
    | empty => exact (excess_eq_zero₂.2 (le_sup_of_le_right ((v.jets_le ..).trans (Lin.Sub.pow_mono (T.K_zero _).ge)))).trans_le (by simp)
    | cons i s _ h =>
      grw [Finset.sup_cons, T.K_sup, sup_pow_inf (Frame.off_indep_K _ _ a.2) (Frame.off_indep_K _ _ a.2), excess_inf_le₂, tile, h, Finset.sum_cons, mul_add]
  have rest := T.exc_le v.pt (Finset.sup_le (s := .univ) fun i _ => (t i).2.2)
  conv_rhs at rest => rw [Divisor.finsetSup_eq_sum (j.set_pairwise _), Divisor.area_sum (j.set_pairwise _)]; simp only [Divisor.area_about]
  grw [← lo] at rest
  grw [dist_eq_two_mul_excess, v.rk_jets m e a, S.rk_mark e _ a.2, T.excess_mark_right _ _ (v.jets_le ..),
    excess_triangle₄ _ (A ⊔ (T.K v.pt (Finset.univ.sup fun i => (φ i).about (g i))).pow ι), sum, hi, excess_sup_sup, excess_self₃, excess_pow, rest]
  linarith [mul_le_mul_of_nonneg_left r.le α.area_nonneg]

end SteinbergRankThree.Surface.Var
