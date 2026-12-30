import Gln.GaussianModel.SteinbergForms.Frames.Width.SortedHullMonotonicity
import Gln.GaussianModel.SteinbergForms.Frames.Width.SystemWidth
import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.JetBundle

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {T L W : Frame Ω G P} {φ χ : Cell G} {X Y : Sys Ω} {A B : Ω.Sub Unit} {ε : ℝ} {R U : Set Site}

open GaussianFoundations.Nullstellensatz GaussianFoundations.Flag in
theorem shadowFlag_eq_shadow (e : S.IsCell φ) (a : v.field A) (r : R.Countable) (u : U.Countable) (o : On R A) (d : Disjoint U R) (b : On (U ∪ R) B)
    (h : ∀ Y, On Uᶜ Y → v.acts φ Y A = exc Y B) : v.shadowFlag φ A = shadow R (ind B) := by
  have ⟨i, _⟩ := shadow_spec (Shadow.lawSupportedIn_ind B) (U := U ∪ R) (fun t => by rw [ind_apply]; split_ifs <;> in_class) R
  have s := shadow_on (Shadow.lawSupportedIn_ind B) R
  have k {Y} (y : On Uᶜ Y) : rk Y - v.acts φ Y A = (ind B).meanOn Y := by simp [h Y y, excess_eq_rank_sub_rank_inf₂, inf_comm]
  refine IsShadow.shadowOf_eq ⟨fun _ => trivial, fun {Z} _ => ?_, fun t => (k (On.compl (s t) d)).trans (i.eq t), i.mean.trans (k (Class.top _)).symm⟩
  obtain ⟨g, V, f, -, -, n, z⟩ := exists_perm_fresh r u Z
  rw [← Shadow.meanOn_perm s f, ← v.acts_perm e a g, On.fixed o f, ← (perm g).rk_eq Z]
  exact (k (On.compl z (Set.disjoint_union_right.2 ⟨d, n⟩))).trans_le (i.le (On.mono z (by grind)))

open MeasureTheory in
theorem isJets_of_flag {u : Label Ω ℝ} (e : S.IsCell φ) (a : v.field A) (w : u.IsUniform) (c : u.In v.const.toClass) (o : u.In (On R)) (oA : On Rᶜ A)
    (i : u.HasIntegral (v.shadowFlag φ A) B) : v.IsJets φ A B := by
  have o' : (u.map (1 - ·)).In (On R) := o.map
  have j := v.hasIntegral_stack e a (o'.off oA)
  rw [← i.unique (j.of_map fun _ => o.off (v.on_shade e a oA _)) fun t => by simp [v.shade_eq e a]] at j
  refine ⟨_, ?_, c.map, j⟩
  have h := ((volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage (measurableSet_Ico (a := 0) (b := 1))).map_eq
  rw [Label.IsUniform, Label.law_map, w]
  simpa [restrict_Ico_eq_restrict_Ioc] using h

theorem IsJetSys.covered (j : v.IsJetSys φ X Y) (m : T ∈ v.frames) (f : S.Fits T φ) (z : φ ≠ 0) (x : X.Over v.const v.field) (p : 0 < ε) :
    Sys.Covers v.const ε (v.bundle T φ X) Y := fun M o Λ l => by
  have e := f.isCell z
  have y := j.over e x
  obtain ⟨N, A₀, U, u, d, oN, o₀, n, a₀, pos, rfl⟩ := x.exists_copy_off T.countable
  obtain ⟨B', j, rfl⟩ := j.exists_isJets e n a₀
  have a : v.dom T (N ⊓ A₀) := ⟨v.field.inf (v.const_le n) a₀, by sites⟩
  have oA := (On U).inf oN o₀
  have le : N ⊓ A₀ ≤ N := inf_le_left
  rw [← Hulls.excess_self_inf₃] at pos
  have x' := Sys.over_sys.2 ⟨n, a.1, pos⟩
  have same := (into_bundle_bundle (into_congr (by simp)) m f x' x).covers v.rich (v.over_bundle m f z x') (v.over_bundle m f z x) M o Λ l
  rw [zero_mul, add_zero] at same
  grw [← same]
  clear same
  generalize N ⊓ A₀ = A at *
  obtain ⟨M, C, V, w, d', oM, oC, k, -, pM, rfl⟩ := o.exists_copy_off (T.countable.union u)
  obtain ⟨Q, q, oQ, -, top, rQ⟩ := v.exists_compl_K m f (u.union w) (by sites)
  obtain ⟨R, s, r, oQ⟩ := On.exists_countable oQ
  have := e.pos; have := T.unit_pos
  obtain ⟨c, i, new⟩ := v.rich.exists_cancel (Class.bot _) q (bot_lt_iff_ne_bot.2 fun h => (rQ ▸ (by positivity) : rk Q ≠ 0) (by simp [h]))
    (T.countable.union r) (Class.bot _) (On.inr oQ) (u.union w)
  have dc := c.disjoint
  have oJ := v.on_jets m f a oA
  have flag := shadowFlag_eq_shadow (B := c.down (v.jets T φ A)) e a.1 (u.union w) ((T.countable.union r).union c.countable) (On.inl oA) (by sites)
    (by sites [c.on_down oJ]) fun Y y => by
      have t : On T.sitesᶜ Y := by sites
      rw [v.acts_eq m f a t, c.excess_down_right_eq_div y (by sites), ← top, inf_pow_sup (Frame.off_indep_K _ _ t) (by sites)]
      simp only [exc, sup_right_comm _ _ (v.jets T φ A), sup_eq_right.2 (inf_le_of_right_le (a := Y) (v.K_le_jets T φ A))]
      simp [rQ, sup_comm]
  obtain ⟨t, B, uniform, const, int, off, h⟩ := exists_rawHull_shadow_le (A := c.down (v.jets T φ A)) (ε := ε / 2 * (exc M C * exc N A)) v.rich l
    (v.const.inf k n) (u.union w) (by sites) (On.inr oC) Set.subset_union_right oC (by sites [c.on_down oJ]) (by positivity)
  rw [← flag] at int
  have b := isJets_of_flag e a.1 uniform const off (by sites) int
  have oB : On Vᶜ B := int.mem (On.closed _) (fun X => by sites [off X]) fun τ => by sites [((v.shadeFlag_spec e a.1 oA).2.2 τ).2]
  have rank := b.excess_eq_excess_of_const e a.1 n le
  grw [rawHull_down_le l (v.const.inf k n) c i (v.const_space m) (le_sup_right.trans top.le) (On.inl T.on_space) (by sites) (by sites) oC (by sites)] at h
  grw [(j.into e a.1 b n le (half_pos p)).covers v.rich y (Sys.over_sys.2 ⟨n, b.field e a.1, rank ▸ pos⟩) _ o Λ l]
  simp only [mul_comm _ (sys M C), Sys.hull_eq_div, Sys.rank_mul, v.rank_bundle m f x', Sys.rank_sys, rank]
  grw [v.bundle_sys m f (by sites) a, sys_mul oM oC (by sites) oB, sys_mul oM oC (by sites [T.on_space]) (by sites), Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, h, rQ, inf_assoc]
  exact le_of_eq (by field)

theorem thin_hull_bundle (h : v.Absorbs (ε ^ 2) L X) (x : X.Over v.const v.field) (p : 0 < ε) (l : ε ≤ 6⁻¹) (m : T ∈ v.frames) (mL : L ∈ v.frames)
    (mW : W ∈ v.frames) (f : S.Fits T φ) (z : φ ≠ 0) (fW : S.Fits W χ) (i : φ.star.Inside χ) (wide : (2 * S.bound) • χ.peak ≤ T.width)
    (d : Disjoint T.sites L.sites) (d' : Disjoint W.sites (T.sites ∪ L.sites)) : ∀ᶠ β : Cell G in G.thin, ∀ Λ ≥ 0,
      (v.pad W β * v.bundle T φ X).hull v.const Λ ≤ χ.area / φ.area * (G.vol (W.width + L.width + 2 * T.width) / β.area) + 6 * ε * Λ := by
  obtain ⟨N, A, R, r, dR, oN, oA, n, a, pos, rfl⟩ := x.exists_copy_off (T.countable.union L.countable)
  obtain ⟨α, ⟨B, Z, b, k, le, oB, oZ, h, large, small⟩, α0, fL, share, low⟩ := ((h.petridis mL x p (by linarith) oN oA (by sites)).and <|
    Cell.thin_ne_zero.and <| (S.thin_fits (v.subset mL)).and <| (thin_share mL p).and
      (thin_peak_le (T.width_pos.smul (inv_pos.2 (mul_pos two_pos S.bound_pos))))).exists
  filter_upwards [i.inGraphs, S.thin_fits fW.mem, Cell.thin_ne_zero, (star_star φ ▸ i.star).inGraphs] with β _ fβ β0 graphs Λ q
  replace share := share B b large
  have := area_pos.2 α0; have := area_pos.2 β0; have := area_pos.2 z; have := T.unit_pos; have := L.unit_pos; have := W.unit_pos; have := rk_nonneg N
  have oT := T.on_space; have oL := L.on_space; have oK := L.on_K v.pt α
  have K := v.dom_K mL d α
  have KA := Class.sup _ K (show v.dom T A from ⟨a, by sites⟩)
  have oJ := v.on_jets m f K oK
  have y : (sys B (L.K v.pt α)).Over v.const v.field := Sys.over_sys.2 ⟨b, K.1, share.trans_lt' (mul_pos (by linarith) (by positivity))⟩
  have pad := v.over_pad mW fβ β0
  have sum j : S.bound * α.peak j + S.bound * χ.peak j ≤ T.width j := by
    linarith [(le_inv_mul_iff₀ (mul_pos two_pos S.bound_pos)).1 (low j), show 2 * S.bound * χ.peak j ≤ _ from wide j]
  have ties := S.star_le (T := T) (L := fun j => bif j then L else W) (α := fun j => bif j then α else χ)
    ⟨f.mem, fun j => by simpa [mul_add] using sum j, Bool.rec fW fL, Bool.rec (show Disjoint _ W.sites by sites) d, by
      rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | (simp only [cond]; sites)⟩
  simp only [Fintype.univ_bool, Finset.inf_insert, Finset.inf_singleton, Finset.sup_insert, Finset.sup_singleton, cond] at ties
  obtain ⟨V, hV⟩ : ∃ V, V = G.vol (W.width + L.width + 2 * T.width) := ⟨_, rfl⟩
  have count {Λ} (q : 0 ≤ Λ) : (sys (B ⊓ T.space) (v.jets T φ (L.K v.pt α)) * v.pad W β).raw v.const Λ ≤
      T.unit * V * (L.unit * α.area * (W.unit * χ.area)) := by
    have fα : S.Fits T α := ⟨f.mem, fL.small, fun j => (le_add_of_nonneg_right (mul_nonneg S.bound_pos.le (χ.peak_nonneg j))).trans (sum j)⟩
    have D := T.D_le_box W v.pt (inGraphs_star.1 graphs)
    rw [Var.pad, sys_mul (by sites) oJ (by sites [W.on_space]) (by sites [W.on_K v.pt β]), Sys.raw_sys_eq_unnormalisedHull, v.jets_K m f mL d fα fL]
    grw [rawHull_le q (v.const.sup (v.const_D m mL d fα fL) (v.const_D (ψ := χ) m mW (by sites)
      ⟨f.mem, fW.small, fun j => (le_add_of_nonneg_left (mul_nonneg S.bound_pos.le (α.peak_nonneg j))).trans (sum j)⟩ fW)),
      (excess_eq_zero₂ (a := T.D L α ⊔ _)).2 (by unfold Frame.box at D; order), mul_zero, add_zero]
    refine ((excess_mono₃ (by order) le_rfl).trans ties).trans ?_
    have := χ.area_nonneg
    simp only [hV, Finset.sum_pair Bool.false_ne_true.symm, Finset.prod_pair Bool.false_ne_true.symm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G.vol_mono (fun j => ?_) fun j => ?_) T.unit_pos.le) (by positivity)
    · have := T.width_pos j; have := L.width_pos j; have := W.width_pos j; have := α.peak_nonneg j; have := χ.peak_nonneg j; have := S.bound_pos
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply]; positivity
    · simp; linarith [sum j]
  have main := (h.inf v.rich (v.const_space m) (r.union L.countable) Set.subset_union_left (On.inr oB) oZ (by sites)).rawHull_mul_le₂
    (K := v.jets T φ (L.K v.pt α)) (A := ⊥) (c := rk N / ((1 + ε) * exc N A)) v.rich r (v.const.inf b (v.const_space m)) n (v.const.inf k (v.const_space m))
    (by sites) (Class.bot _) (sup_le (v.jets_mono m f K KA le_sup_left) bot_le) (by positivity) (le_of_eq (by rw [excess_bot₂]; field)) q pad.source
  have ov := (v.over_bundle m f z (y.mul x)).mul pad
  have cover := (into_bundle_bundle (mul_comm (sys N A) _ ▸ into_mul v.rich v.const_swaps _ y) m f x (y.mul x)).covers v.rich (v.over_bundle m f z x)
    (v.over_bundle m f z (y.mul x)) _ pad.top Λ q
  have top := ov.hull_le q
  have := Sys.hull_nonneg (k := v.const) (X := v.bundle T φ (sys B (L.K v.pt α) * sys N A) * v.pad W β) q
  grw [count (by positivity), v.excess_inf_space_jets m f KA k (by sites), inf_right_comm, ← v.bundle_sys m f (by sites) KA,
    ← sys_mul oB oK (by sites) (by sites), ov.raw_eq_rank_mul_hull, Sys.rank_mul, v.rank_bundle m f (y.mul x), Sys.rank_mul, v.rank_pad fβ, Sys.rank_sys, Sys.rank_sys,
    small, ← share] at main
  rw [mul_comm (v.pad W β), ← hV]
  generalize Sys.hull (v.bundle T φ (sys B _ * _) * _) _ Λ = H at *
  have : (1 - 3 * ε) * H ≤ (1 + ε) * (χ.area / φ.area * (V / β.area)) + 2 * ε * Λ := by
    linear_combination (norm := (apply le_of_eq; field)) main / (T.unit * φ.area * (L.unit * α.area * exc N A) * (W.unit * β.area))
  refine cover.trans (le_of_mul_le_mul_left ?_ (show 0 < 1 + ε by positivity))
  linear_combination this + 4 * ε * top + 6 * ε ^ 2 * q

variable (v) in
theorem exists_absorbs_jets (e : 0 < ε) : ∃ δ > 0, ∃ C > 0, ∀ {a : ℝ} {φ : Cell G} {X Y W}, S.nhd ∈ 𝓝ˢ φ.supp → S.nhd ∈ 𝓝ˢ φ.star.supp → φ ≠ 0 →
    φ.peak ≤ (fun _ => a) → v.Within δ a X → v.IsJetSys φ X Y → W ∈ v.frames → (∀ i, C * a ≤ W.width i) → v.Absorbs ε W Y := by
  have c : ContinuousAt (fun η : ℝ => (1 + η) * (1 + η) ^ (2 * G.m) + 14 * η) 0 := by fun_prop
  obtain ⟨η, small, p, l⟩ := (((c.tendsto.eventually_le_const (u := 1 + ε) (by simpa)).filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (show (0 : ℝ) < 6⁻¹ by simp))).exists
  obtain ⟨δ, d, C, C0, absorbs⟩ := v.exists_absorbs (pow_pos p 2)
  have := S.bound_pos
  refine ⟨δ, d, (C + 8 * S.bound) / η, by positivity, fun {a φ X Y W} u u' z low h j mW wide => ?_⟩
  have a0 : 0 < a := (peak_pos.2 z 0).trans_le (low 0)
  have pφ := area_pos.2 z
  obtain ⟨χ, i, s, peak, area⟩ := φ.star.exists_outside u' (lt_min a0 (mul_pos p pφ))
  replace peak k : S.bound * χ.peak k ≤ S.bound * (a + a) := by grw [peak, min_le_left, peak_star, low k]
  grw [min_le_right, area_star] at area
  replace wide k : (C + 8 * S.bound) * a ≤ η * W.width k := by grw [← wide]; exact le_of_eq (by field)
  obtain ⟨L, mL, wL, dL⟩ := v.exists_frame_off W.countable (w := fun _ => C * a) fun _ => by positivity
  obtain ⟨T, m, wT, dT⟩ := v.exists_frame_off (W.countable.union L.countable) (w := fun _ => 4 * S.bound * a) fun _ => by positivity
  have f : S.Fits T φ := ⟨v.subset m, subset_of_mem_nhdsSet u, fun k => by simp [wT]; nlinarith [show φ.peak k ≤ a from low k]⟩
  filter_upwards [thin_hull_bundle (absorbs h mL (by simp [wL])) h.over p l m mL mW f z
    ⟨v.subset mW, s, fun k => (peak k).trans (by nlinarith [wide k, W.width_pos k])⟩ i (fun k => by simp [wT]; linarith [peak k]) (by sites) (by sites),
    S.thin_fits (v.subset mW), Cell.thin_ne_zero] with β hull fβ β0
  have := area_pos.2 β0; have := G.vol_pos W.width_pos; have := χ.area_nonneg
  have vol : G.vol (W.width + L.width + 2 * T.width) ≤ G.vol ((1 + η) • W.width) :=
    G.vol_mono (add_nonneg (add_nonneg W.width_pos.le L.width_pos.le) (mul_nonneg zero_le_two T.width_pos.le)) fun k => by simp [wL, wT]; linarith [wide k]
  grw [((j.covered m f z h.over p).mul_left (v.over_pad mW fβ β0)).hull_le (by positivity), hull _ (by positivity), vol, G.vol_smul, area, ← small]
  exact le_of_eq (by field)

end SteinbergForms.Variety.Var
