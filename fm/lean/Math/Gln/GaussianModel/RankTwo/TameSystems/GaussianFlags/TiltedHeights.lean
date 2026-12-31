import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.HeightRobustness

namespace Maass.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Set Filter Topology Varieties.Printed.Counting
noncomputable section

section World
variable {L : Lin} [World L] {X : L.Sub Unit} {u : Label L ℝ} {A : ℝ → L.Sub Unit} {c Λ : ℝ}

theorem bdl_and_ht_le_of_tiltHt_le₂ (h : ∀ n : ℕ, tiltHt n X ≤ c) : Bdl X ∧ ht X ≤ c := bdl_and_height_le_of_approximation fun ε e => by
  obtain ⟨n, l⟩ := exists_nat_gt (c / ε)
  have := (move_eq n.cast_nonneg X).trans_le (h n)
  have p : (0 : ℝ) ≤ n := n.cast_nonneg
  exact ⟨_, bdl_move_slope n X, by nlinarith [ht_nonneg (bdl_move_slope n X), (div_lt_iff₀ e).1 l], by nlinarith [dist_nonneg (x := move n X) (y := X)]⟩

theorem tendsto_tilt (b : Bdl X) : Tendsto (tiltHt · X) atTop (𝓝 (ht X)) := by
  refine tendsto_order.2 ⟨fun c l => ?_, fun c l => (eventually_ge_atTop 0).mono fun _ p => (tiltHt_le_ht p b).trans_lt l⟩
  obtain ⟨n, h⟩ : ∃ n : ℕ, c < tiltHt n X := by contrapose! l; exact (bdl_and_ht_le_of_tiltHt_le₂ l).2
  exact (eventually_ge_atTop (n : ℝ)).mono fun _ p => h.trans_le (tiltHt_mono n.cast_nonneg p X)

def extendedHeight₂ (X : L.Sub Unit) : ENNReal := ⨆ n : ℕ, .ofReal (tiltHt n X)

theorem monotone_tilt (X : L.Sub Unit) : Monotone fun n : ℕ => ENNReal.ofReal (tiltHt n X) :=
  fun m _ l => ENNReal.ofReal_le_ofReal (tiltHt_mono m.cast_nonneg (mod_cast l) X)

theorem eht_eq_ofReal_ht (b : Bdl X) : extendedHeight₂ X = .ofReal (ht X) :=
  iSup_eq_of_tendsto (monotone_tilt X) (ENNReal.tendsto_ofReal ((tendsto_tilt b).comp tendsto_natCast_atTop_atTop))

theorem bdl_of_eht_lt_top (h : extendedHeight₂ X < ⊤) : Bdl X :=
  (bdl_and_ht_le_of_tiltHt_le₂ fun n => (ENNReal.ofReal_le_iff_le_toReal h.ne).1 (le_iSup (fun n : ℕ => ENNReal.ofReal (tiltHt n X)) n)).1

variable (h : u.HasIntegral A X) (n : u.In Neutral)
include h n

theorem tilt_integral (l : 0 ≤ Λ) : tiltHt Λ X = ∫ t, tiltHt Λ (A t) ∂u.law := by
  have lip (Y Z : L.Sub Unit) : |tiltHt Λ Y - tiltHt Λ Z| ≤ Λ * dist Y Z := by
    have := tiltHt_le_add l Y Z; have := dist_comm Z Y ▸ tiltHt_le_add l Z Y; grind
  refine eq_of_abs_sub_nonpos (Degree.le_of_small (fun ε => Λ * ε + Λ * ε) fun ε e => ?_)
  obtain ⟨N, f, m, s, p, q⟩ := h.exists_mix e
  have g : Measurable f := measurable_to_countable' m
  have k := Label.hasIntegral_mix f m fun a => h.off (s a)
  have : tiltHt Λ ((u.partition f m).mix fun a => A (s a)) = ∫ t, tiltHt Λ (A (s (f t))) ∂u.law := by
    rw [tiltHt_mix l (fun _ => n _) fun _ => Label.off_partition (h.off _),
      ← integral_map (f := fun a => tiltHt Λ (A (s a))) g.aemeasurable .of_discrete, integral_fintype .of_finite]
    simp [map_measureReal_apply g, u.rk_eq (m _)]
  refine (abs_sub_le _ _ _).trans (add_le_add ((lip ..).trans (mul_le_mul_of_nonneg_left q.le l)) ?_)
  grw [this, abs_sub_comm, ← integral_sub (integrable_tilt h.measurable l) (integrable_tilt k.measurable l), ← p, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (G := ℝ) ((integrable_dist h.measurable k.measurable).const_mul Λ) (.of_forall fun _ => lip ..)

theorem eht_eq_lintegral_law : extendedHeight₂ X = ∫⁻ t, extendedHeight₂ (A t) ∂u.law := by
  simp only [extendedHeight₂]
  rw [lintegral_iSup (fun k => ((continuous_tilt k.cast_nonneg).comp_stronglyMeasurable h.measurable).measurable.ennreal_ofReal) fun _ _ l _ => monotone_tilt _ l]
  congr! with k
  rw [tilt_integral h n k.cast_nonneg, ofReal_integral_eq_lintegral_ofReal (integrable_tilt h.measurable k.cast_nonneg) (.of_forall fun _ => tiltHt_nonneg k.cast_nonneg _)]

theorem bdl_of_integrable_ht (b : ∀ᵐ t ∂u.law, Bdl (A t)) (i : Integrable (fun t => ht (A t)) u.law) : Bdl X :=
  bdl_of_eht_lt_top (by rw [eht_eq_lintegral_law h n, lintegral_congr_ae (b.mono fun _ => eht_eq_ofReal_ht)]; exact i.lintegral_lt_top)

theorem ht_integral (b : Bdl X) : (∀ᵐ t ∂u.law, Bdl (A t)) ∧ Integrable (fun t => ht (A t)) u.law ∧ ht X = ∫ t, ht (A t) ∂u.law := by
  have m : Measurable fun t => extendedHeight₂ (A t) := .iSup fun k => ((continuous_tilt k.cast_nonneg).comp_stronglyMeasurable h.measurable).measurable.ennreal_ofReal
  have e := (eht_eq_lintegral_law h n).symm.trans (eht_eq_ofReal_ht b)
  have f := ae_lt_top m (e.trans_ne (by simp))
  have a : (fun t => (extendedHeight₂ (A t)).toReal) =ᵐ[u.law] fun t => ht (A t) := f.mono fun t l => by simp [eht_eq_ofReal_ht, ht_nonneg, bdl_of_eht_lt_top l]
  refine ⟨f.mono fun _ => bdl_of_eht_lt_top, (integrable_toReal_of_lintegral_ne_top m.aemeasurable (by simp [e])).congr a, ?_⟩
  rw [← integral_congr_ae a, integral_toReal m.aemeasurable f, e, ENNReal.toReal_ofReal (ht_nonneg b)]

end World

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} (H : Height k F) {x y : GaussianFoundations.Flag (Ω.Sub Unit)} {X : Ω.Sub Unit} {d : ℕ} {a b ε Λ : ℝ}

theorem exists_label {u : Label Ω ℝ} {A : ℝ → Ω.Sub Unit} (h : u.HasIntegral A X) (c : u.In k.toClass) (f : ∀ t, F (A t)) :
    ∃ v : Label H.L ℝ, v.law = u.law ∧ v.In Neutral ∧ v.HasIntegral (fun t => H.emb (A t)) (H.emb X) :=
  let ξ : GaussianFoundations.PPoint k.toClass F.toClass H.L :=
    ⟨fun X => H.emb X, H.le, H.emb.rk_eq, H.emb.toPPoint.le_comap, H.emb.map_perm, fun f _ h => H.emb.map_map f (H.le h)⟩
  ⟨u.value ξ c, by simp, fun V => H.neutral (c V), h.value ξ F.closed c f⟩

theorem _root_.Maass.IsStack.tilt_eq (s : IsStack k x a b X) (f : ∀ t, F (x t)) (l : 0 ≤ Λ) :
    (b - a) * tiltHt Λ (H.emb X) = ∫ t in a..b, tiltHt Λ (H.emb (x t)) := by
  obtain ⟨u, w, c, h⟩ := s
  obtain ⟨v, e, n, h⟩ := exists_label H h c fun _ => f _
  rw [tilt_integral h n l, e, w.integral_eq]
  simpa using intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (fun t => tiltHt Λ (H.emb (x t))) (b - a) a

def image (x : GaussianFoundations.Flag (Ω.Sub Unit)) (f : ∀ t, F (x t)) : GaussianFoundations.Flag (H.L.Sub Unit) :=
  ⟨fun t => H.emb (x t), fun s t l => H.emb.toPPoint.mono (f t) (f s) (x.antitone l), x.law, inferInstance, by simp, by simp [H.emb.rk_eq (f _)], x.memLp⟩

omit [Complete Ω] in
@[simp] theorem image_apply (f t) : image H x f t = H.emb (x t) := rfl

omit [Complete Ω] in
@[simp] theorem law_image (f) : (image H x f).law = x.law := Flag.law_eq _ (by simp [H.emb.rk_eq (f _)])

omit [Complete Ω] in
@[simp] theorem mean_image (f) : (image H x f).mean = x.mean := by simp [Flag.mean]

theorem copySum_image (c : IsCopySum x d y) (f : ∀ t, F (x t)) : IsCopySum (image H x f) d (image H y (c.mem f)) := by
  induction c with
  | zero => convert IsCopySum.zero (x := image H x f); exact GaussianFoundations.Flag.ext fun t => by by_cases h : t ≤ 0 <;> simp [Flag.zero_apply, h]
  | @succ d y g S c s t h =>
    have m := c.mem f
    have p r := F.perm_mem g (f r)
    convert h.succ g S (fun r => H.emb.toPPoint.on (m r) (s r)) fun r => by rw [image_apply, ← H.emb.map_perm g (f r)]; exact H.emb.toPPoint.on (p r) (t r)
    refine (Flag.add_eq (fun a b => ?_) (by simp)).symm
    simp only [Flag.map_apply, Flag.Map.ofEmb_apply, image_apply, ← H.emb.map_perm g (f b), ← H.emb.map_inf (m a) (p b)]
    exact H.emb.toPPoint.mono (F.inf (m a) (p b)) ((c.succ g S s t).mem f _) (Flag.inf_le_add y (copy g x) le_rfl)

theorem _root_.Maass.IsStack.eventually_window (s : IsStack k x 0 1 X) (b : x.LawSupportedIn (Icc 0 1)) (f : ∀ t, F (x t)) (n : Bdl (H.emb X)) (e : 0 < ε) :
    ∀ᶠ ρ : ℝ in atTop, ∀ᶠ Λ : ℝ in atTop, ∀ d > 0, ∀ y, IsCopySum x d y →
      d * (ht (H.emb X) - ε) ≤ ∫ r in (d * x.mean - ρ * √d)..d * x.mean + ρ * √d, tiltHt (Λ * √d) (H.emb (y r)) := by
  have e : 0 < ε / 3 := by positivity
  obtain ⟨T, t, l⟩ := ((eventually_gt_atTop 0).and (((((tendsto_tilt n).comp (tendsto_id.atTop_div_const two_pos)).const_mul 4).sub
    ((tendsto_tilt n).const_mul 3)).eventually_const_le (u := ht (H.emb X) - ε / 3) (by linarith))).exists
  have small (c : ℝ) : ∀ᶠ r : ℝ in atTop, c / r ≤ ε / 3 := (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const e
  filter_upwards [eventually_ge_atTop 1, small (384 * Real.pi * T)] with ρ r u
  filter_upwards [eventually_gt_atTop 0, small (2 * ρ * T ^ 2)] with Λ p v d q y c
  have := (copySum_image H c f).firm_le_tiltHt_add_near_mean (by simpa only [Flag.LawSupportedIn, law_image]) q t r p
  have h : 0 ≤ T / 2 := by positivity
  simp only [firm] at this
  rw [intervalIntegral.integral_sub ((intervalIntegrable_tilt _ h ..).const_mul _) ((intervalIntegrable_tilt _ t.le ..).const_mul _)] at this
  simp only [intervalIntegral.integral_const_mul, image_apply, mean_image, ← s.tilt_eq H f h, ← s.tilt_eq H f t.le, Function.comp, id] at this l
  replace q : (0 : ℝ) < d := by positivity
  linear_combination this + (d : ℝ) * (l + u + v)

end
end Maass.Gauss
