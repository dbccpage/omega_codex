import Gln.GaussianModel.Foundations.Motives.Crossings.Ergodic

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square GaussianFoundations.Cross Sheaf Places Graphs MeasureTheory Set Lin.Sub
open scoped ENNReal
variable {Z : Flow} {a s x ε : ℝ} {p : Nat.Primes} {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {X Y : L.Sub Unit} {j : ℕ}
  {J : L.Place → ℝ}

theorem less_bounds (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a : ℝ≥0∞) :
    (1 - μ.real (Ioi a)) * ν.real (Ioi a) ≤ (μ.prod ν).real {e | e.1 < e.2} ∧
      (μ.prod ν).real {e | e.1 < e.2} ≤ (1 - μ.real (Ioi a)) * ν.real (Ioi 0) + μ.real (Ioi a) * ν.real (Ioi a) := by
  simp only [← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi, ← measureReal_prod_prod]
  refine ⟨measureReal_mono fun e m => m.1.out.trans_lt m.2, .trans (measureReal_mono fun e m => ?_) (measureReal_union_le ..)⟩
  exact (le_or_gt e.1 a).imp (⟨·, m.out.bot_lt⟩) fun l => ⟨l, mem_Ioi.2 (lt_trans l m.out)⟩

theorem map_prod_sheaf (x : Bdl X) (y : Bdl Y) : (sheaf (X.prod Y)).map (.fst + .snd) = sheaf X ⊔ sheaf Y := by rw [sheaf_prod x y, ← Lin.Sub.sup_eq_map]

variable (c : Curve L Z)

structure Tight (x : ℝ) (X Y : L.Sub Unit) : Prop where
  left : Plain c X
  right : Plain c Y
  sup_eq : X ⊔ Y = ⊤
  lt : height (sheaf X ⊔ sheaf Y) < (1 - rk Y) * x

variable {c} [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem tr_disc (F : Factor c.square) {h δ t} (n : 0 ≤ h) (u) : c.tr u (F.K (disc Z h δ t)) = F.K (disc Z h δ (Z.pos u + t)) :=
  (F.tr_K (isProfile_band n) u).trans (by rw [shift_band_eq, disc]; ring_nf)

variable [Arith c]

theorem plain_disc (F : Factor c.square) {h δ t} (n : 0 ≤ h) : Plain c (F.K (disc Z h δ t)) :=
  ⟨F.alg_K _, F.bundle_kernel_of_finite (square_finite_band c n), fun u e => by rw [tr_disc F n, e, zero_add]⟩

omit [Arith c] in
theorem less_mem (F : Factor c.square) {B C} (b : c.square.Fin B) (q : c.square.Fin C) (m : mass B + mass C ≤ F.width) (x : Bdl X) (y : Bdl Y) (v a) :
    less (.fst + .snd) ((F.K C).prod (F.K B)) (X.prod Y) v ∈
      Icc ((1 - c.crossTail B C v a / F.width) * (1 - rk Y - excessAtDepth X Y v a)) (1 - rk Y - c.crossTail B C v a / F.width * excessAtDepth X Y v a) := by
  have e₁ : tail (sheaf (F.K C) ⊔ sheaf (F.K B)) v a = c.crossTail B C v a / F.width := by
    have := excAt_kernel F b.profile q.profile (by linarith [mass_sup_add_inf b.profile q.profile, mass_nonneg (b.profile.inf q.profile)]) v a
    rw [excAt_eq (F.bundle_kernel_of_finite q) (F.bundle_kernel_of_finite b), Nat.card_unique, Nat.cast_one] at this
    exact eq_div_of_mul_eq F.width_pos.ne' (by linarith [rk_K_eq F b.profile (by linarith [mass_nonneg q.profile])])
  have e₂ a : tail (sheaf X ⊔ sheaf Y) v a = 1 - rk Y - excessAtDepth X Y v a := by simp [excAt_eq x y]
  have := less_bounds (law (sheaf (F.K C) ⊔ sheaf (F.K B)) v) (law (sheaf X ⊔ sheaf Y) v) (.ofReal a)
  rw [← ENNReal.ofReal_zero, ← tail, ← tail, ← tail, e₁, e₂, e₂] at this
  rw [less, map_prod_sheaf (F.bundle_kernel_of_finite q) (F.bundle_kernel_of_finite b), map_prod_sheaf x y]
  exact ⟨this.1, by linarith [this.2, mul_nonneg (sub_nonneg.2 (e₁.ge.trans (tail_le_one ..))) (excAt_nonneg X Y v 0)]⟩

theorem Tight.hasLength (T : Tight c x X Y) (ex : Exact c v) (dvd : ∀ u ∈ c.stab v, ∃ n : ℤ, Z.pos u = n * Real.log p) {a : ℚ → ℝ}
    (h : ∀ t : ℚ, excessAtDepth (c.tr (Z.real t) X) (c.tr (Z.real t) Y) v (a t) = 0) : Z.HasLength (c.stab v) (Real.log p) := by
  obtain ⟨u, m, nz⟩ := Small.periodic (X := X.prod Y) (r := rk Y) (f := .fst + .snd) (fun t => by
    rw [(c.tr _).map_prod T.1.1 T.2.1, Lax.map_prod, ← Lin.Sub.sup_eq_map]
    simpa [exc] using (excess_val_le_excessAt ..).trans (h t).le) ex ((Plain c).prod T.left T.right :) (by rw [← Lin.Sub.sup_eq_map, T.sup_eq])
    (by simpa using (rk_le_one Y).lt_of_ne fun e => T.lt.not_ge (by simp [e]))
  obtain ⟨ℓ, l⟩ := exists_hasLength (t := 1 / 2 * Real.log p) (c.isClosed_stab v) m nz fun u m e => by
    obtain ⟨n, k⟩ := dvd u m
    have : (2 * n : ℝ) = 1 := by linarith [mul_right_cancel₀ (log_pos p).ne' (e.symm.trans k)]
    norm_cast at this; omega
  obtain ⟨r, rfl⟩ := exists_prime l; obtain ⟨u, m, e⟩ := l.mem; obtain ⟨n, k⟩ := dvd u m
  exact prime_eq (p := r) (q := p) (n := n) one_ne_zero (by simp [← e, k]) ▸ l

theorem Tight.le (T : Tight c (x * Real.log p) X Y) : ∀ᵐ v, (∀ u ∈ c.stab v, ∃ n : ℤ, Z.pos u = n * Real.log p) →
    ∀ d, (∀ t : ℚ, excessUpToDepth (c.tr (Z.real t) X) (c.tr (Z.real t) Y) v (d * Real.exp t) = 0) → d ≤ Real.log p * c.ord p v * x := by
  have P := log_pos p; have bX := T.1.2.1; have bY := T.2.2.1
  have px := pos_of_mul_pos_left (pos_of_mul_pos_right ((height_nonneg _).trans_lt T.lt) (sub_nonneg.2 (rk_le_one _))) P.le
  have ev {f : ℝ → ℝ} {a b} (l : f a < b) (h : Continuous f) := h.continuousAt.eventually (gt_mem_nhds l)
  obtain ⟨y, lt, py, big⟩ := ((lt_mem_nhds px).and (((tendsto_id.mul_const _).const_mul _).eventually (lt_mem_nhds T.lt))).exists_lt
  obtain ⟨δ, q, l₁, l₂⟩ := ((ev (f := (2 * ·)) (a := 0) (b := Real.log p / 2) (by simpa) (by fun_prop)).and
    (ev (f := fun δ => Real.exp δ * (δ + (δ + y * Real.exp δ))) (b := x) (by simpa) (by fun_prop))).exists_gt
  have n : 0 ≤ δ + y * Real.exp δ := by positivity
  obtain ⟨F, wide, o, o'⟩ := ((wide_gt (C := c.square) (2 * δ * (δ + (δ + y * Real.exp δ)))).and ((wide_off X).and (wide_off Y))).exists
  have pA := plain_disc F (δ := δ) (t := Real.log p) n; have pB := plain_disc F (δ := δ) (t := 0) q.le
  have key t := less_mem F (square_finite_band c (a := t - δ) (b := t + δ) q.le) (square_finite_band c (a := t + Real.log p - δ) (b := t + Real.log p + δ) n)
    (by rw [mass_intervalSlab, mass_intervalSlab] <;> linarith) (c.bundle_translate_and_height T.1.1 bX (Z.real t)).1 (c.bundle_translate_and_height T.2.1 bY (Z.real t)).1
  have zero v a := (key 0 v a).2
  simp only [Z.real_zero, c.tr_one, zero_add (Real.log p)] at zero
  have i := On.indep_compl ((On F.sites).prod (F.on_K (disc Z (δ + y * Real.exp δ) δ (Real.log p))) (F.on_K (disc Z δ δ 0)) :) ((On F.sitesᶜ).prod o o' :)
  have le v := (zero v 0).trans (sub_le_self _ (mul_nonneg (div_nonneg (crossTail_nonneg (isProfile_band q.le) (isProfile_band n)) F.width_pos.le) (excAt_nonneg ..)))
  have all := ae_le_less (p := p) _ ((Plain c).prod pA pB :) ((Plain c).prod T.left T.right :) i.symm le
  simp only [(c.tr _).map_prod pA.1 pB.1, (c.tr _).map_prod T.1.1 T.2.1, tr_disc F n, tr_disc F q.le, Z.pos_real, add_zero] at all
  filter_upwards [c.isLocal, ae_exact c, all] with v loc ex all dvd d h
  by_contra! gt
  have := ord_nonneg c p v
  replace h (t : ℚ) := excTo_eq_zero.1 (h t) (Real.log p * c.ord p v * x * Real.exp t) ⟨by positivity, by gcongr⟩
  have ov : Over c p v := ⟨loc, T.hasLength ex dvd h⟩
  replace all := all ov fun t => le_trans (by
    have := bound_disc (t := t) loc.1 q.le n l₁ (half_lt_self P) l₂
    rw [ov.real_Ioo ⟨half_pos P, half_le_self P.le⟩, ← mul_assoc] at this
    simp [this, h]) (key t v (Real.log p * c.ord p v * x * Real.exp t)).1
  have reg := regular_ord c p (mul_pos py P).le
  have z : excMod ((y * Real.log p) • c.ord p) X Y = 0 := integral_eq_zero_of_ae <| by
    filter_upwards [all, c.isLocal] with v le loc
    refine excTo_eq_zero.2 fun a m => le_antisymm ?_ (excAt_nonneg ..)
    have := (le (pos_of_mul_pos_right (m.1.trans_lt m.2) (mul_pos py P).le)).trans (zero v a)
    have e := vanishes_disc (δ := δ) (t := 0) loc.1 q.le py.le P.ne' a ⟨m.1, m.2.trans_eq (by simp [← log_mul_ord]; ring)⟩
    rw [zero_add] at e
    rw [e, mass_intervalSlab (by linarith), le_sub_self_iff] at this
    exact nonpos_of_mul_nonpos_right this (by simp [F.width_pos, q])
  have := ht_add_le_height reg.integrable (sheaf X ⊔ sheaf Y)
  rw [excMod_eq reg.integrable reg.nonneg bX bY] at z
  simp [bX, bY, T.3, integral_const_mul, integral_ord] at this z big; linarith

variable (c)

theorem tight_disc (pos : 0 < s) (lt : c.κTotal.real (level Z s) < x) : ∀ᶠ δ in 𝓝[>] 0, mass (disc Z (δ + Real.exp δ) δ s) < 1 / 2 ∧
    mass (disc Z δ δ 0) < 1 / 2 ∧ Tight c x (c.kernel 1 (disc Z (δ + Real.exp δ) δ s)) (c.kernel 1 (disc Z δ δ 0)) := by
  have fin {r} (l : r < s) : c.κTotal (Z.pos ⁻¹' Ioo (s - r) (s + r)) ≠ ∞ :=
    measure_ne_top_of_subset (preimage_mono Ioo_subset_Icc_self) (c.crosses_total.finite (Z.isCompact_setOf_pos_mem_Icc ..) (by simp [l.not_ge])).ne
  have t := tendsto_measure_thickening_of_isClosed (μ := c.κTotal.map Z.pos) (s := {s})
  simp only [Metric.thickening_singleton, Real.ball_eq_Ioo, Measure.map_apply Z.measurable_pos measurableSet_Ioo,
    Measure.map_apply Z.measurable_pos (.singleton s)] at t
  replace t := (ENNReal.tendsto_toReal (c.crosses_total.radon.level pos.ne')).comp (t ⟨_, half_pos pos, fin (half_lt_self pos)⟩ isClosed_singleton)
  obtain ⟨r, lt, pr, l⟩ := ((t.eventually (gt_mem_nhds lt)).and (Ioo_mem_nhdsGT pos)).exists
  have ev (f : ℝ → ℝ) {a b} (l : f a < b) (h : Continuous f) := h.continuousAt.eventually (gt_mem_nhds l)
  obtain ⟨y, one, lt⟩ := (ev (c.κTotal.real (Z.pos ⁻¹' Ioo (s - r) (s + r)) * ·) ((mul_one _).trans_lt lt) (by fun_prop)).exists_gt
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [ev (2 * ·) (a := 0) (b := r) (by simpa) (by fun_prop), ev (fun δ => Real.exp δ * (δ + (δ + Real.exp δ))) (a := 0) (b := y) (by simpa) (by fun_prop),
    ev (fun δ => 2 * δ * (δ + Real.exp δ)) (a := 0) (b := 1 / 2) (by simp) (by fun_prop)] with δ l₁ l₂ l₃ (q : 0 < δ)
  have n : 0 ≤ δ + Real.exp δ := by positivity
  have m₁ : mass (disc Z (δ + Real.exp δ) δ s) < 1 / 2 := by rw [mass_intervalSlab] <;> linarith
  have m₂ : mass (disc Z δ δ 0) ∈ Ioo 0 (1 / 2) := by rw [mass_intervalSlab (by linarith)]; constructor <;> nlinarith [Real.exp_pos δ]
  have d : Disjoint (tsupport (disc Z δ δ 0)) (tsupport (disc Z (δ + Real.exp δ) δ s)) :=
    disjoint_left.2 fun z m m' => by linarith [(tsupport_band_subset m).2, (tsupport_band_subset m').1]
  have cr : Crossing c.square 0 _ _ := ⟨.zero, square_finite_band c q.le, square_finite_band c n, inf_eq_zero (isOpenProfile_band q.le).1 (isOpenProfile_band n).1 d⟩
  obtain ⟨top, len, rank⟩ := cr.plain (c.factor 1) (by rw [zero_add, mass_add cr.2.profile cr.3.profile, c.width_factor one_pos]; push_cast; linarith [m₂.2])
  simp only [c.width_factor one_pos, Nat.cast_one, one_mul] at len rank
  refine ⟨m₁, m₂.2, plain_disc _ n, plain_disc _ q.le, 
    by rwa [Hom.map_sup, sat_sheaf (Factor.bundle_kernel_of_finite _ cr.2), sat_sheaf (Factor.bundle_kernel_of_finite _ cr.3), sup_comm] at top, ?_⟩
  obtain ⟨i, e⟩ := integral_crossLen cr.2 cr.3 d
  have me := Z.measurable_pos (measurableSet_Ioo (a := s - r) (b := s + r)); have py := one_pos.trans one
  rw [sup_comm, len, rank, ← e, mul_comm]
  refine (mul_lt_mul_of_pos_right lt m₂.1).trans_le' ?_
  rw [← integral_real c me (fin l), ← integral_mul_const, ← integral_mul_const]
  exact integral_mono_ae i ((regular_real c me (fin l) py.le).integrable.mul_const _) (c.isLocal.mono fun v h =>
    crossLen_le cr.2.profile cr.3.profile (by positivity) (by simpa [disc] using bound_disc (t := 0) h.1 q.le n l₁ l l₂))

variable {c} in
theorem excTo_disc {δ κ} (lim : c.IsLimit v κ) (q : 0 ≤ δ) (m : mass (disc Z δ δ 0) < 1 / 2) (nz : s ≠ 0) (t) :
    excessUpToDepth (c.kernel 1 (disc Z (δ + Real.exp δ) δ (t + s))) (c.kernel 1 (disc Z δ δ t)) v (κ.real (level Z s) * Real.exp t) = 0 := by
  simpa using (vanishes_disc (δ := δ) (t := t) lim q zero_le_one nz).excessUpToDepth_kernel_eq_zero (j := 1) (isProfile_band q) (isProfile_band (by positivity))
    (by rw [mass_intervalSlab (by linarith)] at m ⊢; push_cast; linarith)

theorem level_eq (p : Nat.Primes) (nz : j ≠ 0) : ∀ᵐ v, (c.κ v).real (level Z (j * Real.log p)) = Real.log p * c.ord p v := by
  have P := log_pos p; have pos : 0 < j * Real.log p := by positivity
  refine (integral_eq_iff_of_ae_le (by simpa using (regular_real c (measurableSet_level _) (c.crosses_total.radon.level pos.ne') zero_le_one).integrable)
    ((integrable_ord c p).const_mul _) ?_).1 (by simp [integral_level c p nz, integral_const_mul, integral_ord])
  obtain ⟨x, -, gt, lim⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  choose δ q _ m T using fun n => (eventually_mem_nhdsWithin.and (tight_disc c (x := x n * Real.log p) pos (by simp [Measure.real, total_level c p nz, P, P.le, gt]))).exists
  filter_upwards [ae_all_iff.2 (T · |>.le), ae_over_level c p nz] with v h o
  refine (le_or_gt _ 0).elim (·.trans (mul_nonneg P.le (ord_nonneg ..))) fun l => ge_of_tendsto' (by simpa using lim.const_mul (Real.log p * c.ord p v))
    fun n => h n (o l).length.dvd _ fun t => ?_
  have q := (q n).out.le
  rw [tr_disc _ q, tr_disc _ (by positivity), Z.pos_real, add_zero, excTo_disc (o l).1.1 q (m n) pos.ne']

theorem ae_kills (p : Nat.Primes) : ∀ᵐ v, 0 < c.ord p v → ∀ a h ξ b, 0 ≤ h → h * Real.log p < a → b ≤ ξ + Real.log p →
    Kills c (a • c.ord p) (intervalSlab Z h ξ b) v ((a - h * Real.log p) * Real.exp ξ * c.ord p v) := by
  have P := log_pos p
  filter_upwards [ae_over c p, ae_all_iff.2 fun j => eventually_imp_distrib_left.2 (level_eq c (j := j) p)] with v o e pos a h ξ b n lt le k m
  refine excTo_eq_zero.2 fun d l => ?_
  obtain ⟨x, lt, ge, big⟩ := ((le_mem_nhds ((lt_div_iff₀ P).2 lt)).and (Continuous.tendsto' (f := fun x => (x - h) * Real.exp ξ * (Real.log p * c.ord p v))
    (by fun_prop) _ _ (by field_simp) (lt_mem_nhds l.2))).exists_lt
  obtain ⟨j, nz, lt⟩ := ((eventually_ne_atTop 0).and (((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const P)).const_div_atTop h).eventually (gt_mem_nhds (sub_pos.2 lt)))).exists
  have := (o pos).kills (by positivity) n ge (lt_sub_iff_add_lt'.1 lt) le k m
  rw [e j nz, c.σ.vanLaws.congr (J' := a • c.ord p) ((level_eq c p nz).mono fun v e => by simp [e]; field_simp)] at this
  exact excTo_eq_zero.1 this d ⟨l.1, big⟩

theorem exists_steady (p : Nat.Primes) (hε : 0 < ε) : ∃ (w : ℕ) (ψ α : ℝ → ℝ), IsOpenProfile (ψ ∘ Z.pos) ∧ IsOpenProfile (α ∘ Z.pos) ∧
    mass (ψ ∘ Z.pos) < w ∧ mass (α ∘ Z.pos) < w ∧
    Steady (c.ord p) (Real.log p) ε (fun t => c.kernel w fun z => ψ (Z.pos z - t)) fun t => c.kernel w fun z => α (Z.pos z - t) := by
  have P := log_pos p
  obtain ⟨δ, ⟨m₁, m₂, T⟩, q, small⟩ := ((tight_disc c (x := Real.log p + ε) P (by simp [Measure.real, total_log c p.2.one_lt,
    ArithmeticFunction.vonMangoldt_apply_prime p.2, P.le, hε])).and (Ioo_mem_nhdsGT (half_pos hε))).exists
  have n : 0 ≤ δ + Real.exp δ := by positivity
  have e h s t : (fun z => disc Z h δ s (Z.real (Z.pos z - t))) = disc Z h δ (t + s) := by ext; simp only [intervalSlab_apply, Z.pos_real]; grind
  have e' h s : (disc Z h δ s ∘ Z.real) ∘ Z.pos = disc Z h δ s := by ext; simp [intervalSlab_apply]
  refine ⟨1, disc Z (δ + Real.exp δ) δ (Real.log p) ∘ Z.real, disc Z δ δ 0 ∘ Z.real, ?_⟩
  simp only [e', Function.comp_apply, e, add_zero, Nat.cast_one]
  refine ⟨isOpenProfile_band n, isOpenProfile_band q.le, by linarith, by linarith, fun t => ⟨(plain_disc _ n).2.1, (plain_disc _ q.le).2.1⟩, by simpa using T.3,
    by simpa [height_sheaf_sup T.1.2.1 T.2.2.1] using T.4, fun t => integral_eq_zero_of_ae (c.isLocal.mono fun v h => ?_), fun {t} far => ?_⟩
  · refine .trans (congrArg _ ?_) (excTo_disc h.1 q.le m₂ P.ne' t); simp [← log_mul_ord]; ring
  have o {t} : IsOpenProfile (disc Z δ δ t) := isOpenProfile_band q.le
  have ms : mass (disc Z δ δ t) = mass (disc Z δ δ 0) := by rw [mass_intervalSlab, mass_intervalSlab] <;> linarith
  have ap {v} (h : Over c p v) x y (p : 0 < disc Z δ δ 0 x) (q : 0 < disc Z δ δ t y) : x⁻¹ * y ∉ c.stab v := fun m => by
    obtain ⟨n, k⟩ := h.length.dvd _ m
    have := pos_mem_Ioo_of_band_ne_zero p.ne'; have := pos_mem_Ioo_of_band_ne_zero q.ne'; have := far n; rw [Z.pos_mul, Z.pos_inv] at k; grind
  have w : (c.factor 1).width = 1 := by simp [c.width_factor]
  rw [← mul_one (1 - _), ← congrArg (_ * ·) (integral_ord c p), ← integral_const_mul]
  refine integral_congr_ae ((ae_over c p).mono fun v h => (excTo_of_const (ord_nonneg ..) fun a m => ?_).trans (mul_comm ..))
  replace ap := ap (h (m.1.trans m.2))
  have := excAt_kernel (c.factor 1) o.profile o.profile (by rw [inf_of_apart o o ap]; linarith) v a
  rw [crossTail_of_le o.profile o.profile (crossTail_of_apart o o ap) m.1.le] at this
  have r := rk_K_eq (c.factor 1) (@o 0).profile (by linarith)
  rw [w] at this r; linarith

variable {c} in
theorem ord_eq (n : 0 ≤ J) (one : ∫ v, J v = 1) (h : ∀ ε > 0, ∃ X Y, c.Alg (X 0) ∧ c.Alg (Y 0) ∧
    (∀ u, c.tr u (X 0) = X (Z.pos u) ∧ c.tr u (Y 0) = Y (Z.pos u)) ∧ Steady J (Real.log p) ε X Y) : J =ᵐ[volume] c.ord p := by
  have P := log_pos p; have i := integrable_of_integral_eq_one one
  obtain ⟨ε, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose X Y x y tr S using fun k => h _ (mul_pos (pos k) P)
  have T k : Tight c ((1 + ε k) * Real.log p) (X k 0) (Y k 0) := ⟨⟨x k, ((S k).1 0).1, by simp +contextual [tr]⟩, ⟨y k, ((S k).1 0).2, by simp +contextual [tr]⟩,
    (S k).2, by rw [height_sheaf_sup ((S k).1 0).1 ((S k).1 0).2]; linarith [(S k).3]⟩
  have cr k (t : ℚ) := (integral_eq_zero_iff_of_nonneg (fun _ => excessUpToDepth_nonneg ..) (integrable_excessUpToDepth _ _ (i.smul _))).1 ((S k).crosses t)
  have ap k (t : ℚ) : ∀ᵐ v, (∀ n : ℤ, ε k * Real.log p ≤ |t - n * Real.log p|) → 0 < J v → 1 - rk (Y k 0) ≤ exc (val v (Y k t)) (val v (Y k 0)) := by
    refine eventually_imp_distrib_left.2 fun far => ?_
    have le v a : excessAtDepth (Y k t) (Y k 0) v a ≤ 1 - rk (Y k 0) := (excessAt_le_excess ..).trans (sub_le_sub_right (rk_le_one _) _)
    filter_upwards [ae_excAt_zero (Y k t) (Y k 0), (integral_eq_iff_of_ae_le (integrable_excessUpToDepth (Y k t) (Y k 0) i) (i.mul_const (1 - rk (Y k 0))) (.of_forall fun v =>
      (excessUpToDepth_le_mul _ _ _ (n v)).trans (mul_le_mul_of_nonneg_left (le ..) (n v)))).1 (((S k).apart far).trans (by simp [integral_mul_const, one]))] with v z e pos
    refine z ▸ le_of_not_gt fun lt => ?_
    obtain ⟨a, lt, q, l⟩ := ((((continuousWithinAt_excessAtDepth ..).mono Ioi_subset_Ici_self).eventually (gt_mem_nhds lt)).and (Ioo_mem_nhdsGT pos)).exists
    have := intervalIntegral.integral_mono (μ := volume) l.le (monotone_excAt ..).intervalIntegrable intervalIntegrable_const (le v)
    rw [← excTo_sub _ _ _ q.le l.le, intervalIntegral.integral_const, smul_eq_mul] at this
    linarith [excessUpToDepth_le_mul (Y k t) (Y k 0) v q.le, mul_lt_mul_of_pos_left lt q]
  refine (integral_eq_iff_of_ae_le i (integrable_ord c p) ?_).1 (one.trans (integral_ord c p).symm)
  filter_upwards [ae_all_iff.2 (T · |>.le), ae_all_iff.2 (ae_all_iff.2 <| cr ·), ae_all_iff.2 (ae_all_iff.2 <| ap ·)] with v le cr ap
  refine (le_or_gt _ 0).elim (·.trans (ord_nonneg ..)) fun q => ge_of_tendsto' (by simpa using (lim.const_add 1).const_mul (c.ord p v)) fun k =>
    le_of_mul_le_mul_left ((le k (fun u m => ?_) _ fun t => ?_).trans_eq (mul_assoc ..)) P
  · by_contra! no
    obtain ⟨r, pr, far⟩ := Metric.mem_nhds_iff.1 (((Homeomorph.mulRight₀ _ P.ne').isClosedMap _ Real.isClosedEmbedding_intCast.isClosed_range).compl_mem_nhds (x := Z.pos u)
      (by simpa [eq_comm] using no))
    obtain ⟨k, lt⟩ := ((lim.mul_const (Real.log p)).eventually (gt_mem_nhds (a := r / 2) (by simpa))).exists
    have co : Continuous (Y k) := by simpa [Function.comp_def, tr] using (c.continuous_tr (Y k 0)).comp Z.continuous_real
    obtain ⟨t, d, l⟩ := Rat.denseRange_cast.mem_nhds (inter_mem (Metric.ball_mem_nhds _ (half_pos pr)) (Continuous.tendsto'
      (f := fun t => exc (val v (Y k t)) (val v (Y k 0))) (by fun_prop) (Z.pos u) 0 (by rw [← (tr k u).2, c.mem_stab.1 m _ (y k), excess_self₃])
      (gt_mem_nhds (pos_of_mul_pos_left ((height_nonneg _).trans_lt (T k).lt) (by have := pos k; positivity)))))
    refine (ap k t (fun n => le_of_not_gt fun h => far (a := n * Real.log p) ?_ ⟨n, ⟨n, rfl⟩, rfl⟩) q).not_gt l
    rw [Metric.mem_ball, Real.dist_eq] at d ⊢; linarith [abs_sub_le (n * Real.log p) t (Z.pos u), abs_sub_comm (n * Real.log p) t,
      show ε k * Real.log p < r / 2 from lt]
  · simpa [tr, mul_comm, mul_left_comm, mul_assoc] using cr k t

end GaussianFoundations.Crossings
