import Gln.Motives.AbelianVarieties.Shtukas.Model.ReductionsAnyDepth
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Model MeasureTheory Set
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl rk ht)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.TestsBoundedBy (move)
open GaussianFoundations.Motives (Aut Loc redAt Meas HasTotalLengthLeCost)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

theorem eval_redAt_emb (v : L.Place) (a : ℝ) (τ : Aut L) (u : GaussianFoundations.Site ↪ GaussianFoundations.Site) (p : Formula (L.Sub Unit)) :
    (p.eval fun X => (redAt v a (τ • move u X) : (Loc v a).Sub Unit)) =
      τ • move u (p.eval fun X => (redAt v a X : (Loc v a).Sub Unit)) := by
  induction p with
  | var X => exact (Aut.smul_redAt τ _).symm.trans (congrArg (τ • ·) ((FiniteCoverTheory.DivisibilityMarkings.Host.deepAt v a).spec_move u X))
  | inf p q h k => simp only [Formula.eval, h, k, GaussianFoundations.Hom.map_inf, Aut.loc_smul_inf]
  | sup p q h k => simp only [Formula.eval, h, k, GaussianFoundations.Hom.map_sup, Aut.loc_smul_sup]

namespace Site
variable {S : Sites D} (ω : Site S) {Δ : ℝ}

theorem share_of_nonpos (h : Δ ≤ 0) (p) : ω.share Δ p = ω.share 0 p := by
  simp only [share, depths, h.not_gt, lt_irrefl, ite_false]

theorem share_mem (Δ : ℝ) (p) : ω.share Δ p ∈ Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (ω.tendsto_share Δ p)
    (.of_forall fun _ => ⟨GaussianFoundations.rk_nonneg _, (GaussianFoundations.Flag.rk_le_top _).trans_eq FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.total_eq⟩)

theorem len_expr_meet (Δ : ℝ) (X Y : L.Sub Unit) :
    GaussianFoundations.rk (ω.expr Δ (.inf (.var X) (.var Y))) = rk (redAt ω.v (Δ * ω.ord) X ⊓ redAt ω.v (Δ * ω.ord) Y) := rfl

theorem share_meet (h : 0 < Δ) (X Y : L.Sub Unit) :
    ω.share Δ (.inf (.var X) (.var Y)) = rk (redAt ω.v (Δ * ω.ord) X ⊓ redAt ω.v (Δ * ω.ord) Y) :=
  (ω.share_of_pos h _).trans (ω.len_expr_meet Δ X Y)

theorem len_le_share (Δ : ℝ) (X Y : L.Sub Unit) : GaussianFoundations.rk (X ⊓ Y) ≤ ω.share Δ (.inf (.var X) (.var Y)) :=
  ((ω.shares Δ).var _).ge.trans ((ω.shares Δ).mono fun _ _ _ m => m.map_inf_le X Y)

theorem share_antitone (X Y : L.Sub Unit) : Antitone fun Δ => ω.share Δ (.inf (.var X) (.var Y)) := by
  have k {a b : ℝ} (p : 0 < a) (le : a ≤ b) : ω.share b (.inf (.var X) (.var Y)) ≤ ω.share a (.inf (.var X) (.var Y)) := by
    have q := p.trans_le le
    have m : GaussianFoundations.Integers.locDist ω.v (a * ω.ord) X Y ≤ GaussianFoundations.Integers.locDist ω.v (b * ω.ord) X Y :=
      GaussianFoundations.Integers.monotone_locDist ω.v X Y (mul_le_mul_of_nonneg_right le ω.ord_pos.le)
    rw [ω.regular.locDist_eq (mul_pos p ω.ord_pos), ω.regular.locDist_eq (mul_pos q ω.ord_pos)] at m
    rw [ω.share_meet p, ω.share_meet q]
    simp only [GaussianFoundations.rk_inf_eq_dist, GaussianFoundations.Spec.rk_eq]
    linarith
  intro a b le
  rcases lt_or_ge 0 a with p | n
  · exact k p le
  rcases lt_or_ge 0 b with p | m
  · exact ge_of_tendsto (ω.tendsto_share' a _) (depths_le n (mem_of_superset (Ioc_mem_nhdsGT p) fun _ h => k h.1 h.2))
  · exact ((ω.share_of_nonpos m _).trans (ω.share_of_nonpos n _).symm).le

theorem share_neutral (Δ : ℝ) {X Y : L.Sub Unit} (x : extendedHeight X = 0) (y : extendedHeight Y = 0) : ω.share Δ (.inf (.var X) (.var Y)) = GaussianFoundations.rk (X ⊓ Y) :=
  tendsto_nhds_unique (ω.tendsto_share Δ _) (tendsto_const_nhds.congr fun d => by
    rw [len_expr_meet, ← GaussianFoundations.Motives.redAt_inf (GaussianFoundations.Flag.eheight_eq_zero.1 x) (GaussianFoundations.Flag.eheight_eq_zero.1 y), GaussianFoundations.Spec.rk_eq])

theorem expr_emb (τ : Aut L) (u : GaussianFoundations.Site ↪ GaussianFoundations.Site) {φ : L.Sub Unit → L.Sub Unit} (e : ∀ X, φ X = τ • move u X) (Δ : ℝ) (p) :
    ω.expr Δ (rename φ p) = τ • move u (ω.expr Δ p) := by
  simp only [expr, eval_rename, e]; exact eval_redAt_emb ..

theorem share_emb {φ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (Δ : ℝ) (p) (h : IsEmb φ) : ω.share Δ (rename φ p) = ω.share Δ p := by
  obtain ⟨τ, u, e⟩ := h
  refine tendsto_nhds_unique (ω.tendsto_share Δ _) ((ω.tendsto_share Δ p).congr fun d => ?_)
  rw [ω.expr_emb τ u e, Aut.rk_loc_smul, GaussianFoundations.Emb.rk_eq]

theorem share_indep {φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (Δ : ℝ) (X q) (h : IsProd φ ψ) :
    ω.share Δ (.inf (.var (φ X)) (rename ψ q)) = GaussianFoundations.rk X * ω.share Δ q := by
  obtain ⟨τ, u, w, d, e, e'⟩ := h
  refine tendsto_nhds_unique (ω.tendsto_share Δ _) (((ω.tendsto_share Δ q).const_mul _).congr fun a => ?_)
  have o : On (range w)ᶜ (move u X) :=
    let ⟨T, s, k⟩ := FiniteCoverTheory.DivisibilityMarkings.Host.on_range u X; ⟨T, s.trans d.subset_compl_right, k⟩
  change _ = GaussianFoundations.rk (redAt ω.v (a * ω.ord) (φ X) ⊓ ω.expr a (rename ψ q))
  rw [ω.expr_emb τ w e', e, ← Aut.smul_redAt, ← Aut.loc_smul_inf, Aut.rk_loc_smul, inf_comm,
    GaussianFoundations.Motives.rk_inf_redAt (FiniteCoverTheory.DivisibilityMarkings.Host.on_range w _) o, GaussianFoundations.Emb.rk_eq, GaussianFoundations.Emb.rk_eq, mul_comm]

theorem cost_liouville_lintegral_le {H : ℝ} {f : L.Place → ℝ → ℝ} (h : HasTotalLengthLeCost H f) {g Δ : Site S → ℝ}
    (pos : ∀ ω, 0 < Δ ω → g ω ≤ Δ ω * f ω.v (Δ ω * ω.ord)) (neg : ∀ ω, Δ ω ≤ 0 → g ω ≤ 0) : ∫⁻ ω, .ofReal (g ω) ≤ .ofReal H := by
  obtain ⟨δ, i, z, b, k⟩ := h.exists_loss D
  have a : ∀ᵐ x ∂allPlaces D, ∀ d > 0, d * f x.2 (d * D.ord x.1 x.2) ≤ δ x.1 x.2 := (ae_allPlaces D).2 k
  calc _ ≤ ∫⁻ ω : Site S, .ofReal (δ ω.x.1 ω.x.2) := by
        refine lintegral_mono_ae ((measurePreserving_x.quasiMeasurePreserving.ae a).mono fun ω l => ?_)
        rcases lt_or_ge 0 (Δ ω) with p | n
        · exact ENNReal.ofReal_le_ofReal ((pos ω p).trans (l _ p))
        · exact (ENNReal.ofReal_eq_zero.2 (neg ω n)).le.trans bot_le
    _ = ∑' r, .ofReal (∫ v, δ r v ∂placesOver D r) := by
        rw [lintegral_x fun x => .ofReal (δ x.1 x.2), lintegral_allPlaces]
        exact tsum_congr fun r => (ofReal_integral_eq_lintegral_ofReal (i r) (z r)).symm
    _ ≤ _ := ENNReal.summable.tsum_le_of_sum_le fun T => by
        rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => integral_nonneg_of_ae (z r)]
        exact ENNReal.ofReal_le_ofReal (b T)

theorem share_det (X Y : L.Sub Unit) (Δ : Site S → ℝ) : extendedHeight (X ⊓ Y) + extendedHeight (X ⊔ Y) +
    ∫⁻ ω, .ofReal (Δ ω * (ω.share (Δ ω) (.inf (.var X) (.var Y)) - GaussianFoundations.rk (X ⊓ Y))) ≤ extendedHeight X + extendedHeight Y := by
  by_cases x : Bdl X
  swap; · simp [extendedHeight, x]
  by_cases y : Bdl Y
  swap; · simp [extendedHeight, y]
  have c := GaussianFoundations.Motives.cost_lengthBound_inf x y
  have i := Bdl.inf x y
  have s := Bdl.sup x y
  refine (add_le_add le_rfl (cost_liouville_lintegral_le c (Δ := Δ) (fun ω p => ?_) fun ω n => ?_)).trans (le_of_eq ?_)
  · rw [ω.share_meet p]
  · exact mul_nonpos_of_nonpos_of_nonneg n (sub_nonneg.2 (ω.len_le_share _ X Y))
  · rw [GaussianFoundations.Flag.eht_eq_ofReal_of_finiteHeight x, GaussianFoundations.Flag.eht_eq_ofReal_of_finiteHeight y, GaussianFoundations.Flag.eht_eq_ofReal_of_finiteHeight i, GaussianFoundations.Flag.eht_eq_ofReal_of_finiteHeight s,
      ← ENNReal.ofReal_add (GaussianFoundations.ht_nonneg x) (GaussianFoundations.ht_nonneg y), ← ENNReal.ofReal_add (GaussianFoundations.ht_nonneg i) (GaussianFoundations.ht_nonneg s),
      ← ENNReal.ofReal_add (add_nonneg (GaussianFoundations.ht_nonneg i) (GaussianFoundations.ht_nonneg s)) c.nonneg]
    congr 1; ring

theorem share_liouville (X Y : L.Sub Unit) (Δ : Site S → ℝ) :
    ∫⁻ ω, .ofReal (Δ ω * (ω.share (Δ ω) (.inf (.var X) (.var Y)) - GaussianFoundations.rk (X ⊓ Y))) ≤ extendedHeight X + extendedHeight Y :=
  le_add_self.trans (share_det X Y Δ)

theorem measurable_v : Measurable (v : Site S → L.Place) := measurable_snd.comp measurableEmbedding_x.measurable

theorem meas_expr {Ω : Type} [MeasurableSpace Ω] (ω : Ω → Site S) (Δ : Ω → ℝ) (p) :
    Meas (fun x => (ω x).v) (fun x => Δ x * (ω x).ord) fun x => (ω x).expr (Δ x) p := by
  induction p with
  | var X => exact Meas.redAt X
  | inf p q h k => exact (Meas _ _).inf h k
  | sup p q h k => exact (Meas _ _).sup h k

theorem share_measurable_pos (p) : Measurable fun x : Site S × ℝ => if 0 < x.2 then x.1.share x.2 p else 0 := by
  convert Meas.measurable_rk_ite (meas_expr (Prod.fst : Site S × ℝ → _) Prod.snd p) (measurable_v.comp measurable_fst)
    (measurable_snd.mul (measurable_ord.comp measurable_fst)) using 2 with x
  by_cases h : 0 < x.2
  · rw [ite_eq_left h, ite_eq_left (mul_pos h x.1.ord_pos), share_of_pos _ h]
  · rw [ite_eq_right h, ite_eq_right fun k => h ((mul_pos_iff_of_pos_right x.1.ord_pos).1 k)]

theorem share_measurable (p) (t : ∀ ω : Site S, Tendsto (fun d => ω.share d p) (𝓝[>] 0) (𝓝 (ω.share 0 p))) :
    Measurable fun x : Site S × ℝ => x.1.share x.2 p := by
  have z : Measurable fun ω : Site S => ω.share 0 p := by
    obtain ⟨u, -, P, l⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    refine measurable_of_tendsto_metrizable (f := fun n ω => ω.share (u n) p) (fun n => ?_)
      (tendsto_pi_nhds.2 fun ω => (t ω).comp (tendsto_nhdsWithin_iff.2 ⟨l, .of_forall P⟩))
    simpa only [Function.comp_def, P n, ite_true] using (share_measurable_pos p).comp (measurable_prodMk_right (y := u n))
  have m : Measurable fun x : Site S × ℝ => if 0 < x.2 then (if 0 < x.2 then x.1.share x.2 p else 0) else x.1.share 0 p :=
    .ite (measurableSet_lt measurable_const measurable_snd) (share_measurable_pos p) (z.comp measurable_fst)
  convert m using 2 with x
  by_cases h : 0 < x.2
  · simp only [h, ite_true]
  · simp only [h, ite_false]; exact share_of_nonpos _ (not_lt.1 h) p

end Site
end ShtukaTheory.ModelOverPrimes
