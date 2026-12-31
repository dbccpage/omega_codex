import Gln.GaussianModel.Foundations.Motives.Crossings.VanishingOnBands

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square GaussianFoundations.Cross Sheaf Places Graphs MeasureTheory Set Lin.Sub
variable {Z : Flow} {r ε : ℝ} {p : Nat.Primes} {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {ι κ : Type} [Finite ι] [Finite κ]
  {X V W : L.Sub ι} {f : Mat ι κ} (c : Curve L Z)

def Plain : Class L where
  Mem X := c.Alg X ∧ Bdl X ∧ ∀ u, Z.pos u = 0 → c.tr u X = X
  top := ⟨Class.top _, Class.top _, by simp⟩
  inf h k := ⟨Class.inf _ h.1 k.1, Class.inf _ h.2.1 k.2.1, fun u e => by rw [(c.tr u).map_inf h.1 k.1, h.2.2 u e, k.2.2 u e]⟩
  map h := ⟨Class.map _ h.1, Class.map _ h.2.1, fun u e => by rw [(c.tr u).map_map _ h.1, h.2.2 u e]⟩
  comap h := ⟨Class.comap _ h.1, Class.comap _ h.2.1, fun u e => by rw [(c.tr u).map_comap _ h.1, h.2.2 u e]⟩

def Small (f : Mat ι κ) (X : L.Sub ι) (v : L.Place) (r : ℝ) : Prop := ∀ t : ℚ, rk ((val v (c.tr (Z.real t) X)).map f) ≤ r

variable {c} in
theorem exists_off (x : Plain c X) (f : Mat ι κ) :
    ∃ Y, Plain c Y ∧ On c.σ.sitesᶜ Y ∧ rk (Y.map f) = rk (X.map f) ∧ ∀ u v, rk ((val v (c.tr u Y)).map f) = rk ((val v (c.tr u X)).map f) := by
  obtain ⟨S, n, o⟩ := Site.exists_large (eventually_on X)
  obtain ⟨g, d⟩ := Site.exists_disjoint n c.σ.countable
  exact ⟨perm g X, ⟨c.alg_perm.2 x.1, by simpa using x.2.1, by simpa using x.2.2⟩, On.compl (On.image o g) d,
    by rw [← Hom.map_map, Emb.rk_eq], fun u v => by rw [c.tr_perm, val_perm, ← Hom.map_map, Emb.rk_eq]⟩

variable [MovingDivisors c] [Graphs c]

def Exact (v : L.Place) : Prop :=
  ∀ k B C, IsProfile B → IsProfile C → excessAtDepth (c.K k B) (c.K k C) v 0 = exc (val v (c.K k B)) (val v (c.K k C))

theorem ae_exact : ∀ᵐ v, Exact c v := ae_all_iff.2 fun k => ae_excAt_val <| by
  obtain ⟨T, f, e⟩ : ∃ (T : Type) (f : T → Z → ℝ), range f = {φ | IsProfile φ} := ⟨_, _, Subtype.range_coe⟩
  have p t : IsProfile (f t) := e.le ⟨t, rfl⟩
  let _ : PseudoMetricSpace T := .induced (fun t => (p t).integrable.toL1 _) inferInstance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology T := TopologicalSpace.secondCountableTopology_induced _ _ _
  rw [← e, ← range_comp]
  refine TopologicalSpace.isSeparable_range (LipschitzWith.mk_one fun t t' => (c.dist_K_le (p t) (p t') k).trans_eq ?_).continuous
  change _ = dist (Integrable.toL1 _ _) (Integrable.toL1 _ _)
  rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl

variable {c} [GraphBoxes c]

theorem Small.eventually_excess_band_le (s : Small c f X v r) (ex : Exact c v) (x : Plain c X) (o : On c.σ.sitesᶜ X) (hε : 0 < ε) : ∃ h > 0, ∀ ℓ ≥ 0,
    (∀ u ∈ c.stab v, |Z.pos u| < ℓ → Z.pos u = 0) → ∀ᶠ k in atTop,
      exc (val v ((c.σ.Γ k (sheaf X)).map (f.right _))) ((val v (c.K k (intervalSlab Z h 0 ℓ))).left κ) ≤ (r + ε) * (ℓ * h) := by
  replace s t : rk ((val v (c.tr (Z.real t) X)).map f) ≤ r := Rat.denseRange_cast.induction_on t (isClosed_le
    (continuous_rk.comp' <| (continuous_map f).comp' <| (val v).continuous.comp' <| (c.continuous_tr X).comp' Z.continuous_real) continuous_const) s
  obtain ⟨δ, q, drift⟩ := c.exists_drift_le x.1 hε
  have pr {a b} := isProfile_band (Z := Z) (a := a) (b := b) q.le
  have one {a b} (l : a ≤ b) (l' : b ≤ a + δ) k :
      exc (val v ((c.σ.Γ k (sheaf X)).map (f.right _))) ((val v (c.K k (intervalSlab Z δ a b))).left κ) ≤ (r + ε) * ((b - a) * δ) := by
    have h := c.exc_sections_le_of_drift_le x.1 (c.alg_tr (Z.real a) x.1) x.2.1 o (c.on_tr _ o) (pr (a := a) (b := b)) (ε := ε) (fun σ p => by
      have := pos_mem_Ioo_of_band_ne_zero p.ne'
      rw [c.tr_tr, ← Z.real_mul_phase (_ * _), Z.real_comm, ← c.tr_tr, x.2.2 _ (Z.pos_phase _)]
      exact drift _ (by rw [← Z.real_zero, Z.dist_real]; simp; grind) _ (intervalSlab_le q.le)) k
    replace h := (excess_map_le₃ (f.right _) ..).trans (((val v).excess_spec_le ..).trans h)
    have i := On.indep_compl (c.on_K k (intervalSlab Z δ a b)) (c.on_tr (Z.real a) o)
    have le (U : (Fib v).Sub (Fin k)) : (U.left ι).map (f.right _) ≤ U.left κ := map_le_iff.2 fun x m => mem_comap.2 <| mem_left.2 fun j => by
      convert f.app_mem (x := fun i a => x (a, i)) (mem_left.1 m) j with a
      simpa using f.app_natural (Pi.evalAddMonoidHom _ a) (fun i a => x (a, i)) j
    grw [← val_map v _ (c.C.neutral (c.σ.const_Γ ..)), val_left_sup_right v i, Lin.Sub.map_sup, ← right_map, le, ← mass, mass_intervalSlab l] at h
    grw [excess_triangle₄, h, excess_of_ge₂ le_sup_left, rk_left_sup_right (On.indep_compl (on_val v (c.on_K ..)) (Class.map _ (on_val v (c.on_tr _ o)))), rk_left,
      Spec.rk_eq, Nat.card_fin]
    have : k - rk (c.K k (intervalSlab Z δ a b)) ≤ (b - a) * δ := by rw [c.rk_K pr, ← mass, mass_intervalSlab l]; grind
    linarith [mul_le_mul this (s a) (rk_nonneg _) (mul_nonneg (sub_nonneg.2 l) q.le)]
  refine ⟨δ, q, fun ℓ n short => ?_⟩
  obtain ⟨i, lt⟩ := exists_lt_nsmul q ℓ
  induction i generalizing ℓ with
  | zero => simp at lt; linarith
  | succ i ih =>
    obtain l | l := le_total ℓ δ; exact .of_forall (by simpa using one n (by simpa))
    filter_upwards [ih (ℓ - δ) (by linarith) (fun u m _ => short u m (by linarith)) (by rw [succ_nsmul] at lt; linarith),
      K_band_eq_inf_of_adjacent (c := c) (v := v) q.le (sub_nonneg.2 l) (sub_le_self _ q.le) (by simpa)] with k h cl
    have e : val v (c.K k (intervalSlab Z δ 0 ℓ)) = val v (c.K k (intervalSlab Z δ 0 (ℓ - δ))) ⊓ val v (c.K k (intervalSlab Z δ (ℓ - δ) ℓ)) :=
      cl.2 ▸ eq_of_le_of_rk_le (Lax.inf_le ..) (by simpa only [Clean, ex k _ _ pr pr, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, sub_le_sub_iff_left] using cl.1)
    grw [e, left_inf, excess_inf_le₂, h, one (sub_le_self _ q.le) (by simp)]; linarith

theorem Small.periodic (s : Small c f X v r) (ex : Exact c v) (x : Plain c X) (top : X.map f = ⊤) (l : r < Nat.card κ) : ∃ u ∈ c.stab v, Z.pos u ≠ 0 := by
  replace top := congrArg rk top
  wlog o : On c.σ.sitesᶜ X generalizing X
  · obtain ⟨Y, y, o, e, e'⟩ := exists_off x f; exact this (by simpa only [Small, e']) y (e.trans top) o
  by_contra! no
  have pos := half_pos (sub_pos.2 l)
  obtain ⟨h, q, all⟩ := s.eventually_excess_band_le ex x o pos
  obtain ⟨ℓ, n, big⟩ := ((eventually_ge_atTop 0).and (((tendsto_id.atTop_mul_const q).const_mul_atTop pos).eventually_gt_atTop (H1 ⊥ (sheaf X) 0))).exists
  obtain ⟨k, le, wide⟩ := ((all ℓ n fun u m _ => no u m).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (ℓ * h))).exists
  have := c.σ.le_rk_map_Γ f (c.σ.dom_sheaf (c.reg_of_alg x.1) o) le_rfl k.cast_nonneg
  replace le := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl le)
  rw [Spec.rk_eq, rk_left, Spec.rk_eq, c.rk_K (isProfile_band q.le), ← mass, mass_intervalSlab n, max_eq_left (by linarith)] at le
  rw [sat_sheaf x.2.1, top, rk_top] at this; dsimp at big; linarith

variable [Arith c]

theorem Small.ae (s : Small c f X v r) (ex : Exact c v) (x : Plain c X) (ov : Over c p v) (ge : ∀ᵐ w, r ≤ rk ((val w X).map f)) :
    ∀ᵐ w, 0 < c.ord p w → rk ((val w X).map f) ≤ r := by
  wlog o : On c.σ.sitesᶜ X generalizing X
  · obtain ⟨Y, y, o, -, e⟩ := exists_off x f
    have e' := e 1; simp only [c.tr_one] at e'
    simpa only [e'] using this (by simpa only [Small, e]) y (by simpa only [e']) o
  have P := log_pos p; have nr := (rk_nonneg _).trans (s 0)
  have int {J : L.Place → ℝ} (i : Integrable J) : Integrable fun w => J w * (rk ((val w X).map f) - r) := by
    simpa only [mul_sub] using (integrable_mul_rk f i X).sub' (i.mul_const r)
  have n : 0 ≤ᵐ[volume] fun w => c.ord p w * (rk ((val w X).map f) - r) := ge.mono fun w l => mul_nonneg (ord_nonneg ..) (sub_nonneg.2 l)
  refine ((integral_eq_zero_iff_of_nonneg_ae n (int (integrable_ord c p))).1 (le_antisymm ?_ (integral_nonneg_of_ae n))).mono
    fun w z p => sub_nonpos.1 (nonpos_of_mul_nonpos_right z.le p)
  refine le_of_forall_mul (2 * (1 + 2 * Nat.card κ)) fun ε hε => ?_
  obtain ⟨h, q, all⟩ := s.eventually_excess_band_le ex x o hε
  obtain ⟨j, one, lt⟩ := ((eventually_ge_atTop 1).and (((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const P)).const_div_atTop h).eventually (gt_mem_nhds (mul_pos hε q)))).exists
  have pj : 0 < j * Real.log p := by positivity
  have half {w} (l : c.IsLocal w (c.κ w)) : Real.log p * c.ord p w ≤ 2 * (c.κ w).real (level Z (j * Real.log p)) := by
    rw [log_mul_ord]
    refine (le_or_gt _ 0).elim (·.trans (by positivity)) fun pos => ?_
    have := le_level l.1 ((two_le p).trans (exp_log p).ge) (mul_inv_cancel₀ pos.ne').ge one
    rwa [← mul_assoc, le_mul_inv_iff₀ pos, one_mul, mul_comm] at this
  have kills := ov.kills (x := h + ε * h) (r := h + 2 * ε * h) pj q.le (by simp; positivity) (by dsimp at lt; linarith) (zero_add _).ge
  have reg := regular_real c (t := h + 2 * ε * h) (measurableSet_level _) (c.crosses_total.radon.level pj.ne') (by positivity)
  have deg : ∫ w, (c.κ w).real (level Z (j * Real.log p)) * (h + 2 * ε * h) = Real.log p * (h + 2 * ε * h) := by
    rw [integral_mul_const, integral_level c p (by omega)]
  have lo := integral_mono_ae ((int (integrable_ord c p)).const_mul (Real.log p * h / 2)) (int reg.integrable) (by
    filter_upwards [c.isLocal, ge] with w l ge
    rw [← mul_assoc]; gcongr ?_ * _
    nlinarith [half l, mul_pos hε q, measureReal_nonneg (μ := c.κ w) (s := level Z (j * Real.log p))])
  obtain ⟨J, e⟩ : ∃ J : L.Place → ℝ, ∀ w, (c.κ w).real (level Z (j * Real.log p)) * (h + 2 * ε * h) = J w := ⟨_, fun _ => rfl⟩
  simp only [e] at kills reg deg lo
  have dom := c.σ.dom_sheaf (c.reg_of_alg x.1) o
  have mid : ∫ w, J w * rk ((val w X).map f) ≤ lenMod J ((sheaf X).map f) := integral_mono_ae (integrable_mul_rk f reg.integrable X)
    (integrable_lenTo _ reg.integrable) (reg.nonneg.mono fun w (n : 0 ≤ J w) => by dsimp only; grw [← le_lenTo _ w n, tail_le_share, share_map _ _ x.2.1, sub_sub_cancel])
  suffices lenMod J ((sheaf X).map f) - (r + ε + 2 * ε * Nat.card κ) * (Real.log p * h) ≤ 0 + 0 by
    rw [integral_const_mul] at lo
    conv_rhs at lo => simp only [mul_sub]; rw [integral_sub (integrable_mul_rk f reg.integrable X) (reg.integrable.mul_const r), integral_mul_const, deg]
    exact le_of_mul_le_mul_left (by linarith [show 0 ≤ Real.log p * ε * h * r by positivity]) (mul_pos P q)
  refine ge_of_tendsto ((c.σ.tendsto_excess_sections_map f dom).add ((tendsto_H1 (bot_le (a := (sheaf X).map f))).comp
    (tendsto_atTop_add_const_right _ (-∫ w, J w) tendsto_natCast_atTop_atTop))) ?_
  filter_upwards [all _ P.le ov.length.short, kills.eventually, tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log p * h)] with k le z wide
  have pos := pos_of_mul_pos_right ((mul_pos P (ov.ord_pos ov.length)).trans_le (half ov.1)) two_pos.le
  replace z := (excess_val_le_excessAt ..).trans (excTo_eq_zero.1 z 0 ⟨le_rfl, by rw [add_sub_cancel_left]; positivity⟩).le
  replace z : exc (val v (c.K k (intervalSlab Z h 0 (Real.log p)))) (val v (c.σ.van k J)) ≤ 2 * ε * (Real.log p * h) := by
    rw [excess_swap₂, Spec.rk_eq, Spec.rk_eq, c.σ.vanLaws.rk_eq reg, deg, c.rk_K (isProfile_band q.le), ← mass, mass_intervalSlab P.le, max_eq_left (by linarith)]
    grw [← le_max_left]; linarith
  have : exc ((c.σ.Γ k (sheaf X)).map (f.right _)) ((c.σ.van k J).left κ) ≤ (r + ε) * (Real.log p * h) + Nat.card κ * (2 * ε * (Real.log p * h)) := by
    grw [← le, ← z, ← excess_left₂, ← excess_triangle₄, ← Lax.map_left, exc, exc,
      ← val_sup v (Class.map _ (c.C.neutral (c.σ.const_Γ ..))) (Class.left _ (c.C.neutral (c.σ.vanLaws.const ..))), Spec.rk_eq, Spec.rk_eq]
  grw [c.σ.vanLaws.lenMod_le (Class.map _ dom) reg k, excess_triangle₄ _ ((c.σ.Γ k (sheaf X)).map (f.right _)) ((c.σ.van k J).left κ), this]
  simp only [Function.comp, ← sub_eq_add_neg]; linarith

def less (f : Mat ι Unit) (W V : L.Sub ι) (v : L.Place) : ℝ := ((law ((sheaf W).map f) v).prod (law ((sheaf V).map f) v)).real {e | e.1 < e.2}

theorem ae_le_less (f : Mat ι Unit) (w : Plain c W) (u : Plain c V) (i : Indep V W) (le : ∀ v, less f W V v ≤ r) : ∀ᵐ v, Over c p v →
    (∀ t : ℚ, r ≤ less f (c.tr (Z.real t) W) (c.tr (Z.real t) V) v) → ∀ᵐ v, 0 < c.ord p v → r ≤ less f W V v := by
  have e z : ∀ᵐ v, rk ((val v (c.tr z (W.prod V ⊓ .ker (f.comp .snd - f.comp .fst)))).map .fst) = rk W - less f (c.tr z W) (c.tr z V) v := by
    have b := (c.bundle_translate_and_height w.1 w.2.1 z).1; have b' := (c.bundle_translate_and_height u.1 u.2.1 z).1
    obtain ⟨S, o, o'⟩ := i
    have m := Bdl.inf (Bdl.prod b b') (Bdl.comap (f := f.comp .snd - f.comp .fst) Bdl.bot)
    rw [(c.tr z).map_inf (Class.prod _ w.1 u.1) (Class.comap _ (Class.bot _)), (c.tr z).map_prod w.1 u.1, c.tr_const (Class.comap _ (Class.bot _))]
    filter_upwards [tail_inf_comap f b (Lies.apart_compl (Class.map (f := f) _ (lies_sheaf (c.on_tr z o))) (lies_sheaf (c.on_tr z o'))),
      ae_tail_zero (sheaf (c.tr z W) ⊓ ((sheaf (c.tr z V)).map f).comap f)] with v h k
    have := share_map v .fst m
    rw [sheaf_inf (Bdl.prod b b') (Bdl.comap Bdl.bot), sheaf_prod b b', sheaf_ker, show Lin.Sub.map _ _ = sheaf (c.tr z W) ⊓ ((sheaf (c.tr z V)).map f).comap f by
      ext; simp [(Equiv.sumArrowEquivProdArrow ..).exists_congr_left, sub_eq_zero]; grind] at this
    rw [c.rk_tr] at h; rw [less]; linarith
  filter_upwards [ae_all_iff.2 fun t : ℚ => e (Z.real t), ae_exact c] with v h ex o l
  specialize e 1; simp only [c.tr_one] at e
  filter_upwards [e, Small.ae (fun t => (h t).trans_le (sub_le_sub_left (l t) _)) ex (Class.inf _ (Class.prod _ w u) (Class.comap _ (Class.bot _))) o
    (e.mono fun v e => e ▸ sub_le_sub_left (le v) _)] with v e k p
  linarith [k p]

end GaussianFoundations.Crossings
