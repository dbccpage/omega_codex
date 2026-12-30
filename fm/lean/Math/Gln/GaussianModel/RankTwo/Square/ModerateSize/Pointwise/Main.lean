import Gln.GaussianModel.RankTwo.Square.ModerateSize.Pointwise.Defs
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Pointwise.SpanningSections
import Gln.GaussianModel.RankTwo.Square.ModerateSize.ModeratePrimes
import Gln.GaussianModel.RankTwo.Square.Reciprocity.Basic
import Gln.GaussianModel.RankTwo.BaseField.Covers.Heights

noncomputable section
namespace RankTwoForms.Square.Moderate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {F : Q.Factor}
  {ε H G ℓ : ℝ} {n : ℕ} {z : Fin n → Posn} {A : Posn → L.Sub ι} {U : L.Sub ι}

theorem Sections.most [Q.Kernels] (u : Sections F (6 * H ^ 4) A U) (T : Tiling 1 ℓ z) (s : Tiny F ℓ H G) (a : Q.IsFn₂ A) (m : Θ.field U) (h : ht U ≤ F.width)
    (wide : 6 * H ^ 4 ≤ F.width) (g : F.width ^ 3 ≤ G) : volume {σ : Posn | σ.1 ∈ Icc 0 1 ∧ ¬Spanned F ℓ H G H⁻¹ (scale Θ (-σ) 0 A)} ≤ .ofReal H⁻¹ := by
  have two := s.two_le; have l := s.pos; have w := F.width_pos
  have pG : 0 < G := lt_of_lt_of_le (by positivity) g
  have big : 2 * H ≤ 6 * H ^ 4 := by linarith [le_self_pow₀ (n := 4) (show 1 ≤ H by linarith) (by simp)]
  obtain ⟨V, k, b, le, peak⟩ : ∃ V, Θ.field V ∧ Bdl V ∧ V ≤ U ∧ ∀ X, Bdl X → X ≤ U → ht V - ht X ≤ G * (rk V - rk X) :=
    ⟨_, ExactField.peak_mem m pG.le, Rules.subbundle_peak .., Rules.peak_le .., fun X x l => by
      have := GaussianFoundations.le_h0 ⟨Class.bot _, u.bdl, bot_le⟩ x bot_le l G
      simp only [Rules.h0_eq_peak, ht_bot, rk_bot] at this; linarith⟩
  have long (σ) : grk A - 2 * (6 * H ^ 4)⁻¹ ≤ F.jets (strip σ 1 H) V ⊥ := by
    have e : exc U V ≤ F.width / G := by rw [le_div_iff₀ pG, excess_of_ge₂ le]; linarith [peak U u.bdl le_rfl, ht_nonneg b]
    have : F.jets (strip σ 1 H) U V ≤ (6 * H ^ 4)⁻¹ := by
      grw [F.jets_le_excess (by profile), mass_strip zero_le_one, e, ← g, wide]; field_simp; linarith
    linarith [F.jets_triangle (φ := strip σ 1 H) (by profile) U V ⊥, abs_le.1 (u.fills σ one_pos (h := H) (by positivity) (by linarith))]
  have fills (σ) {θ} (p : 0 < θ) (o : θ ≤ H) := abs_le.1 (u.fills σ l p (by nlinarith [s.half]))
  obtain ⟨f, ef⟩ : ∃ f : Posn → ℝ, f = fun σ => grk A + (6 * H ^ 4)⁻¹ - F.jets (strip σ ℓ H) V ⊥ := ⟨_, rfl⟩
  have c : Continuous f := ef ▸ continuous_const.sub (by
    simpa only [shift_strip, zero_add] using F.continuous_jets_shift (φ := strip 0 ℓ H) (by profile) (continuous_const (y := V)) (continuous_const (y := ⊥)))
  have lo (σ) : F.jets (strip σ ℓ H) U V ≤ f σ := by
    rw [F.jets_eq_sub, sup_eq_left.2 le, ef]; linarith [fills σ (by positivity) le_rfl]
  have total : mean 0 1 f ≤ 3 * (6 * H ^ 4)⁻¹ := by
    have e : mean 0 1 f = mean 0 ℓ fun σ => ℓ * ∑ i, f (σ + z i) := by
      rw [mean_mul, ← integral_eq_mean l, mean, div_one, T.integral_eq c.integrableOn_boxAt, integral_finsetSum _ fun _ _ => Continuous.integrableOn_boxAt (by fun_prop)]
      simp only [integral_boxAt_add]
    refine e.trans_le ((mean_mono l 0 fun σ _ => ?_).trans (mean_const l).le)
    rw [ef, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc, mul_comm ℓ, Finset.card_univ, T.card_mul]
    linarith [long σ, F.jets_le_tiles (s := σ) (U := V) (h := H) T (by positivity) (Class.bot _)]
  have markov := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (boxAt 0 1)) (.of_forall fun σ => (F.jets_nonneg (by profile) ..).trans (lo σ))
    c.integrableOn_boxAt (2 * H ^ 3)⁻¹
  rw [mean, div_one] at total
  refine le_trans (b := volume.restrict (boxAt 0 1) {σ | (2 * H ^ 3)⁻¹ ≤ f σ}) ?_ ((ofReal_measureReal).ge.trans (ENNReal.ofReal_le_ofReal
    (le_of_mul_le_mul_left (markov.trans (total.trans (by field_simp; norm_num))) (by positivity))))
  rw [Measure.restrict_congr_set (boxAt_ae_eq le_rfl), Measure.restrict_apply' (measurable_fst measurableSet_Icc), Prod.fst_zero, zero_add]
  refine measure_mono fun σ ⟨i, no⟩ => ⟨(not_lt (a := f σ)).1 fun good => no ?_, i⟩
  have j {φ} (p : Profile φ) {X} (x : Θ.field X) : F.jets φ (Θ.tr (-σ) V) (Θ.tr (-σ) X) = F.jets (shift σ φ) V X := by simpa using F.jets_tr (p.shift σ) (-σ) k x
  have e (t) : scale Θ (-σ) 0 A t = Θ.tr (-σ) (A (t + σ)) := by simp [scale]
  refine Spanning.spanned (g := 1) (U := Θ.tr (-σ) V) ?_ s.bundle_of_tiny (a.scale ..).toTop
  simp only [perm_one]
  refine ⟨fun t => Θ.on_tr _ (a.mem _) (u.off _), Θ.bundle_transport _ k b, ?_, ?_, fun θ t => ?_⟩
  · filter_upwards [(u.follows.weaken (η := H⁻¹) (by gcongr; linarith)).anti le (.of_forall fun _ => le_rfl), eventually_thin one_pos] with φ h p
    exact ((Posn.tendsto_add_cocompact σ).eventually h).mono fun t h => by rwa [e, j (by profile) (a.mem _), shift_shift]
  · have x : Θ.field ((F.K (strip σ ℓ (H + 1))).pow ι) := Class.pow _ (F.K_mem _)
    have y := Bdl.inf b (Bdl.pow (s.bundle_of_tiny σ))
    have : Θ.tr (-σ) V ⊓ (F.K (strip 0 ℓ (H + 1))).pow ι = Θ.tr (-σ) (V ⊓ (F.K (strip σ ℓ (H + 1))).pow ι) := by
      rw [(Θ.tr _).map_inf k x, (Θ.tr _).map_pow (F.K_mem _), F.tr_K (by profile), shift_strip, add_neg_cancel]
    have r : exc V ((F.K (strip σ ℓ (H + 1))).pow ι) ≤ Nat.card ι * ℓ := by grw [le_top (a := V), excess_of_ge₂ le_top, rk_top, rk_pow, ← mul_one_sub, s.corank_strip_le]
    grw [drop, this, Θ.ht_tr _ k b, Θ.ht_tr _ (Class.inf _ k x) y, ← mul_sub, peak _ y (inf_le_left.trans le), ← excess_eq_rank_sub_rank_inf₂, r, Prod.fst_neg, exp_le_one_iff.2 (neg_nonpos.2 i.1)]
    linarith
  · have pθ : 0 < θ := lt_of_lt_of_le (by positivity) t.1
    have r : grk (scale Θ (-σ) 0 A) = grk A := tendsto_nhds_unique (a.scale ..).tendsto_rk <|
      (a.tendsto_rk.comp (Posn.tendsto_add_cocompact σ)).congr fun t => by rw [e, (Θ.tr _).rk_eq (a.mem _)]; rfl
    have small : F.jets (strip σ ℓ θ) U V ≤ (2 * H)⁻¹ := by
      have := (lo σ).trans good.le
      rw [Factor.jets, mass_strip l.le, div_le_iff₀ (by positivity)] at this ⊢
      grw [← F.K_anti (by profile) (by profile) (strip_mono t.2), this, ← t.1]; field_simp; rfl
    rw [← (Θ.tr (-σ)).map_bot, j (by profile) (Class.bot _), shift_strip, zero_add, r]
    linarith [F.jets_triangle (φ := strip σ ℓ θ) (by profile) U V ⊥, fills σ pθ t.2, inv_anti₀ (by positivity) big, mul_inv 2 H]

theorem cost_exists_heightBounds_near (a : Q.IsFn₂ A) (e : 0 < ε) : ∃ B H, Q.IsFn₂ B ∧ BoundedAtBothEndsCost Θ.field H H B ∧
    ∀ᶠ σ in 𝓝 0, ∀ᶠ t in cocompact Posn, dist (scale Θ (-σ) 0 B t) (A t) ≤ ε := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨R, ⟨κ, _, X, Y, f, x, m, r⟩, d⟩ := a.exists_rat p
  have dense {X : L.Sub κ} (x : Θ.field X) : ∃ Z, Θ.field Z ∧ Bdl Z ∧ dist Z X < ε / 3 :=
    have := Nonempty.intro Q.O; (Θ.cover.exists_mem_class_dist_lt x p).imp fun Z ⟨⟨m, b⟩, d⟩ => ⟨m, b, dist_comm X Z ▸ d⟩
  obtain ⟨X', x, bx, dx⟩ := dense x; obtain ⟨Y', y, b, dy⟩ := dense m
  refine ⟨_, max _ _, ((IsFn₂.const x).inf (.tr y)).map f, (((BoundedAtBothEndsCost.const x bx).inf (.tr y b)).map f).mono (le_max_left ..) (le_max_right ..), ?_⟩
  filter_upwards [((((Θ.continuous_tr x).comp continuous_neg).dist (continuous_const (y := X))).tendsto 0).eventually_le_const (u := ε / 3)
    (by simpa [Θ.tr_zero x])] with σ s
  filter_upwards [d] with t d
  dsimp only [Function.comp] at s
  grw [dist_triangle_right _ _ (R t), d, r, scale, (Θ.tr _).map_map _ (Class.inf _ x (Θ.tr_mem _ y)), (Θ.tr _).map_inf x (Θ.tr_mem _ y), Θ.tr_tr _ _ y,
    sub_add_cancel, add_zero, dist_map_le, dist_inf_inf, s, (Θ.tr t).dist_eq y m]
  linarith

variable (Q) [Q.Kernels] [Q.Crossings] [Q.Taylor] [Q.Interpolation]

theorem nonempty_pointwise : Nonempty Q.Pointwise := by
  obtain ⟨B, sections⟩ := exists_sections Q
  obtain ⟨C, D, save⟩ := save_spanning Q
  obtain ⟨E, hE⟩ := exists_pow fun H => ((6 * H ^ 4) ^ (B + 1) + 1) ^ 3 + 6 * boxDim * (H ^ 4 + H ^ C + H)
  have key (H : ℝ) (two : 2 ≤ H) : ∃ (F : Q.Factor) (ℓ : ℝ), (∃ n, ∃ z : Fin n → Posn, Tiling 1 ℓ z) ∧ Tiny F ℓ H (H ^ E) ∧ (6 * H ^ 4) ^ (B + 1) ≤ F.width ∧ F.width ^ 3 ≤ H ^ E ∧
      ℓ ≤ (H ^ C)⁻¹ ∧ sideOf ℓ ≤ exp (-H) := by
    obtain ⟨F, ⟨w, w'⟩, -⟩ := exists_width Q countable_empty (show 0 < (6 * H ^ 4) ^ (B + 1) by positivity)
    have four := le_self_pow₀ (n := 4) (show 1 ≤ H by linarith) (by simp)
    have six := le_self_pow₀ (n := B + 1) (show 1 ≤ 6 * H ^ 4 by linarith) (by simp)
    have cube : F.width ^ 3 ≤ H ^ E := le_trans (le_add_of_le_of_nonneg (by gcongr; linarith) (by positivity)) (hE H two)
    have : 0 < H ^ C := by positivity
    obtain ⟨ℓ, l, fine, g, tiles⟩ := exists_fine (a := H ^ 4 + H ^ C + H) (by linarith)
    have side : sideOf ℓ ≤ exp (-(H ^ 4 + H ^ C + H)) := by linarith [sideOf_nonneg ℓ]
    have := add_one_le_exp (H ^ 4 + H ^ C + H)
    refine ⟨F, ℓ, tiles, ⟨two, l, ?_, le_trans (le_add_of_nonneg_of_le (by positivity) g) (hE H two), by linarith,
      (le_self_pow₀ (by linarith) (by simp)).trans cube⟩, w, cube, ?_, ?_⟩
    · grw [side, exp_neg]; gcongr; linarith
    · grw [le_sideOf ℓ, side, exp_neg]; gcongr; linarith
    · grw [side]; gcongr; linarith
  choose! F ℓ tiles s wide cube short tiny using key
  have most {ι : Type} [Finite ι] {A : Posn → L.Sub ι} {H : ℝ} (a : Q.IsFn₂ A) (c : BoundedAtBothEndsCost Θ.field H H A) (card : Nat.card ι + 2 ≤ H) :
      volume {σ : Posn | σ.1 ∈ Icc 0 1 ∧ ¬Spanned (F H) (ℓ H) H (H ^ E) H⁻¹ (scale Θ (-σ) 0 A)} ≤ .ofReal H⁻¹ := by
    have two : 2 ≤ H := le_trans (by simp) card
    have big : H ≤ 6 * H ^ 4 := by linarith [le_self_pow₀ (n := 4) (show 1 ≤ H by linarith) (by simp)]
    obtain ⟨g, o, -⟩ := exists_off (F H) a.toTop a.toTop
    obtain ⟨U, m, h, u⟩ := sections (F H) le_rfl (a.perm g).1 ((c.perm g).mono big big) (card.trans big) (wide H two) o
    obtain ⟨n, z, T⟩ := tiles H two
    refine (u.most T (s H two) (a.perm g) m (h.trans (wide H two)) ((le_self_pow₀ (by linarith) (by simp)).trans (wide H two)) (cube H two)).trans'
      (measure_mono fun σ ⟨i, no⟩ => ⟨i, fun k => no ?_⟩)
    convert k.copy g⁻¹ using 2; simp only [scale, (Θ.tr _).map_perm g (a.mem _), perm_inv_perm]
  refine ⟨⟨fun H ε A => 2 ≤ H ∧ Spanned (F H) (ℓ H) H (H ^ E) ε A, fun {ι _ A H} a c card => ?_, fun {ι _} X ε e => ?_, fun {ι _ A ε} a e => ?_, (·.2.isFn),
    fun a l => ⟨a.1, a.2.mono l⟩, fun a b => ⟨a.1, a.2.prod (s _ a.1).bundle_of_tiny b.2⟩, fun e a => ⟨a.1, a.2.reindex (s _ a.1).bundle_of_tiny e⟩, fun g a => ⟨a.1, a.2.copy g⟩,
    fun a b d => ⟨a.1, a.2.near (s _ a.1).bundle_of_tiny b d⟩, (E + 1) * D, fun {ι κ _ _ A H ε θ} f ⟨two, a⟩ card small near t => ?_⟩⟩
  · simpa only [show 2 ≤ H from le_trans (by simp) card, true_and] using most a c card
  · obtain ⟨Y, b, d⟩ := Degrees.dense.exists_dist_lt X e
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (ht Y)] with H two h
    refine ⟨two, (((s H two).const b ?_).near (s H two).bundle_of_tiny (isFn_const X) (.of_forall fun _ => (dist_comm ..).trans_le d.le)).mono (zero_add ε).le⟩
    obtain _ | _ := isEmpty_or_nonempty ι
    · simp [rk_eq_zero.1 (le_antisymm (by simpa using rk_le_card Y) (rk_nonneg Y))]
    · exact le_trans (by linarith [(s H two).wide, (s H two).width_le]) (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 Nat.card_pos))
  · obtain ⟨A', G, b, c, d⟩ := cost_exists_heightBounds_near a (half_pos e)
    obtain ⟨δ, q, d⟩ := Metric.eventually_nhds_iff.1 (d.and ((continuous_fst.tendsto _).eventually_le_const one_pos))
    have p := volOf_pos q
    filter_upwards [eventually_ge_atTop (Nat.card ι + 2 : ℝ), eventually_ge_atTop G, tendsto_inv_atTop_zero.eventually_lt_const p,
      tendsto_inv_atTop_zero.eventually_lt_const (half_pos e)] with H card g small small'
    have two : 2 ≤ H := le_trans (by simp) card
    refine ⟨two, by_contra fun no => ((ENNReal.ofReal_lt_ofReal_iff p).2 small).not_ge (le_trans ?_ (most b (c.mono g g) card))⟩
    refine le_trans (by simp) (measure_mono (s := boxAt 0 (volOf δ)) fun σ m => ?_)
    obtain ⟨d, o⟩ := @d σ (sideOf_volOf q.le ▸ dist_lt_of_mem_boxAt m)
    exact ⟨⟨m.1.1.le, o⟩, fun k => no ((k.near (s H two).bundle_of_tiny a.toTop d).mono (by linarith))⟩
  · obtain ⟨g, o, -⟩ := exists_off (F H) a.isFn a.isFn
    obtain ⟨U, u⟩ := a.out g o
    have e (x X) : Q.reductionRankModulo x θ (perm g X) (ker f) = Q.reductionRankModulo x θ X (ker f) := by rw [← Q.reductionRankModulo_perm x θ X _ g, Lin.Sub.ker, Hom.map_comap, Lax.map_bot]
    have := save f (s H two) (short H two) (a.isFn.perm g) u card small (fun s t l d => by simpa using near s t l (d.trans (tiny H two))) t
    simpa only [drift_perm, taylor, e, pow_mul, pow_succ'] using this

instance : Q.Pointwise := (nonempty_pointwise Q).some

end RankTwoForms.Square.Moderate
