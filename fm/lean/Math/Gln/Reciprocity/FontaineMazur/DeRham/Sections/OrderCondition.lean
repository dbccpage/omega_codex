import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.StepHeight

noncomputable section

open Filter hiding map_sup map_inf map_top map_bot
open Topology MeasureTheory Set MetricLattice RealFiltration
open scoped NNReal ENNReal

namespace FontaineMazurTheory.DeRham

open Bundle

variable {Λ : DepthSpace} {E W B : Bundle Λ} (t : Tensor E W B) {A A' : ℝ → E.Sub}
  {y y' : RealFiltration W.Sub} {a c m s θ : ℝ} {δ : Λ} {X : B.Sub}

theorem le_obeying (A : ℝ → E.Sub) (y : RealFiltration W.Sub) (hs : 0 ≤ s) :
    t.left (A s) ⊓ t.right (y.step (-s)) ≤ obeying t A y :=
  le_iSup₂ (f := fun s (_ : 0 ≤ s) => t.left (A s) ⊓ t.right (y.step (-s))) s hs

theorem obeying_le_iff : obeying t A y ≤ X ↔ ∀ s, 0 ≤ s → t.left (A s) ⊓ t.right (y.step (-s)) ≤ X :=
  iSup₂_le_iff

theorem obeying_mono (hA : ∀ s, 0 ≤ s → A s ≤ A' s) (hy : y ≤ y') : obeying t A y ≤ obeying t A' y' :=
  iSup₂_mono fun s hs => inf_le_inf (t.left_mono (hA s hs)) (t.right_mono (le_def.1 hy _))

theorem obeying_congr (hA : ∀ s, 0 ≤ s → A s = A' s) (y : RealFiltration W.Sub) :
    obeying t A y = obeying t A' y :=
  iSup_congr fun s => iSup_congr fun hs => by rw [hA s hs]

theorem obeying_le_of_forall (anti : AntitoneOn A (Ici 0)) (hs : 0 ≤ s) {Y : W.Sub}
    (le : ∀ b, -s < b → y.step b ≤ Y) : obeying t A y ≤ t.left (A s) ⊔ t.right Y :=
  iSup₂_le fun s' hs' => (le_or_gt s s').elim
    (fun h => le_sup_of_le_left (inf_le_of_left_le (t.left_mono (anti hs hs' h))))
    fun h => le_sup_of_le_right (inf_le_of_right_le (t.right_mono (le _ (neg_lt_neg h))))

theorem obeying_le (anti : AntitoneOn A (Ici 0)) (hs : 0 ≤ s) (y : RealFiltration W.Sub) :
    obeying t A y ≤ t.left (A s) ⊔ t.right (y.step (-s)) :=
  obeying_le_of_forall t anti hs fun _ h => y.antitone_step h.le

theorem left_le_obeying (A : ℝ → E.Sub) (ha : 0 ≤ a) (ge : const (-a) ≤ y) : t.left (A a) ≤ obeying t A y := by
  simpa [const_le_iff.1 ge _ le_rfl] using le_obeying t A y ha

theorem obeying_le_left (anti : AntitoneOn A (Ici 0)) (ha : 0 ≤ a) (le : y ≤ const (-a)) :
    obeying t A y ≤ t.left (A a) := by
  simpa using obeying_le_of_forall t anti ha fun b h => (le_const_iff.1 le b h).le

theorem obeying_const (anti : AntitoneOn A (Ici 0)) (ha : 0 ≤ a) : obeying t A (const (-a)) = t.left (A a) :=
  (obeying_le_left t anti ha le_rfl).antisymm (left_le_obeying t A ha le_rfl)

@[simp] theorem obeying_inf_zero (A : ℝ → E.Sub) (y : RealFiltration W.Sub) :
    obeying t A (y ⊓ const 0) = obeying t A y :=
  iSup_congr fun s => iSup_congr fun hs => by rw [step_inf, step_const, if_pos (neg_nonpos.2 hs), inf_top_eq]

theorem obeying_sup (A : ℝ → E.Sub) (y y' : RealFiltration W.Sub) :
    obeying t A (y ⊔ y') = obeying t A y ⊔ obeying t A y' := by
  simp only [obeying, step_sup, t.left_inf_right_sup, iSup_sup_eq]

theorem obeying_smul {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ → E.Sub) (y : RealFiltration W.Sub) :
    obeying t A (c • y) = obeying t (fun s => A (s * c)) y := by
  have pos : (0 : ℝ) < c := by positivity
  rw [obeying, ← (mul_right_surjective₀ pos.ne').iSup_comp]
  simp only [obeying, step_smul hc, neg_div, mul_div_cancel_right₀ _ pos.ne', mul_nonneg_iff_of_pos_right pos]

theorem obeying_translate (A : ℝ → E.Sub) (hc : 0 ≤ c) (le : y ≤ const 0) :
    obeying t A (y.translate (-c)) = obeying t (fun s => A (c + s)) y := by
  refine le_antisymm (iSup₂_le fun s _ => ?_) (iSup₂_le fun s hs => ?_)
  · rw [step_translate, show -s - -c = -(s - c) by ring]
    obtain h | h := le_or_gt c s
    · simpa only [add_sub_cancel] using le_obeying t (fun s => A (c + s)) y (sub_nonneg.2 h)
    · rw [le_const_iff.1 le _ (by linarith)]; simp
  · have := le_obeying t A (y.translate (-c)) (add_nonneg hc hs)
    rwa [step_translate, show -(c + s) - -c = -s by ring] at this

theorem obeying_indicator (anti : AntitoneOn A (Ici 0)) (s : ℝ≥0) (Y : W.Sub) :
    obeying t A ((s • indicator Y).translate (-s)) = t.left (A s) ⊔ t.left (A 0) ⊓ t.right Y := by
  have step (b : ℝ) (hb : 0 ≤ b) : ((s • indicator Y).translate (-s)).step (-b) = if s ≤ b then ⊤ else Y := by
    rw [step_translate, step_smul_indicator]
    split_ifs <;> first | rfl | (exfalso; linarith)
  refine le_antisymm (iSup₂_le fun b hb => ?_) (sup_le (le_trans ?_ (le_obeying t A _ s.coe_nonneg))
    (le_trans ?_ (le_obeying t A _ le_rfl)))
  · rw [step b hb]
    split_ifs with h
    · exact le_sup_of_le_left (inf_le_of_left_le (t.left_mono (anti s.coe_nonneg hb h)))
    · exact le_sup_of_le_right (inf_le_inf_right _ (t.left_mono (anti self_mem_Ici hb hb)))
  · rw [step _ s.coe_nonneg]; simp
  · rw [step _ le_rfl]; split_ifs <;> simp

theorem map_obeying {W' B' : Bundle Λ} {t' : Tensor E W' B'} {e : Embedding B B'} {f : Embedding W W'}
    (left : ∀ X, e.sub (t.left X) = t'.left X) (right : ∀ Y, e.sub (t.right Y) = t'.right (f.sub Y))
    (A : ℝ → E.Sub) (y : RealFiltration W.Sub) : e.sub (obeying t A y) = obeying t' A (f.filt y) := by
  simp only [obeying, e.sub_iSup, map_inf, left, right, f.step_filt]

theorem le_obeying_of_grid (hθ : 0 ≤ θ) {n : ℕ} (ge : const (-(n * θ)) ≤ y) (top : X ≤ t.left (A 0))
    (le : ∀ k < n, X ≤ t.left (A ((k + 1) * θ)) ⊔ t.right (y.step (-((k + 1) * θ)))) :
    X ≤ obeying t A (y.translate θ) := by
  have term (k : ℕ) : t.left (A (k * θ)) ⊓ t.right (y.step (-((k + 1) * θ))) ≤ obeying t A (y.translate θ) := by
    have := le_obeying t A (y.translate θ) (s := k * θ) (by positivity)
    rwa [step_translate, show -(k * θ) - θ = -((k + 1) * θ) by ring] at this
  have key : ∀ k ≤ n, X ≤ obeying t A (y.translate θ) ⊓ t.right (y.step (-(k * θ))) ⊔ t.left (A (k * θ)) := by
    intro k hk
    induction k with
    | zero => exact le_sup_of_le_right (by simpa using top)
    | succ k ih =>
      have up := t.right_mono (y.antitone_step (show -((k + 1) * θ) ≤ -(k * θ) by linarith))
      refine (le_inf (ih (by omega)) (le k hk)).trans ?_
      rw [sup_inf_assoc_of_le _ (le_sup_of_le_right (inf_le_of_right_le up)), t.left_inf_sup]
      push_cast
      exact sup_le (le_sup_of_le_left (inf_le_inf_left _ up))
        (sup_le (le_sup_of_le_right (t.left_mono inf_le_right)) (le_sup_of_le_left (le_inf (term k) inf_le_right)))
  refine (key n le_rfl).trans (sup_le inf_le_left (le_trans ?_ (term n)))
  rw [const_le_iff.1 ge _ (by linarith)]; simp

theorem obeying_eq_along (A : ℝ → E.Sub) (y : RealFiltration W.Sub) :
    obeying t A y = t.along y fun b => A (max (-b) 0) := by
  refine le_antisymm (iSup₂_le fun s hs => le_trans (by simp [hs]) (t.le_along _ _ (-s)))
    (iSup_le fun b => le_trans ?_ (le_obeying t A y (le_max_right (-b) 0)))
  exact inf_le_inf_left _ (t.right_mono (y.antitone_step (neg_le.1 (le_max_left ..))))

theorem monotone_of_antitoneOn (anti : AntitoneOn A (Ici 0)) : Monotone fun b => A (max (-b) 0) :=
  fun _ _ h => anti (mem_Ici.2 (le_max_right ..)) (mem_Ici.2 (le_max_right ..)) (by gcongr)

theorem obeying_inf_obeying (anti : AntitoneOn A (Ici 0)) (anti' : AntitoneOn A' (Ici 0))
    (y : RealFiltration W.Sub) : obeying t A y ⊓ obeying t A' y = obeying t (fun s => A s ⊓ A' s) y := by
  simp only [obeying_eq_along]
  exact (t.along_inf y (monotone_of_antitoneOn anti) (monotone_of_antitoneOn anti')).symm

theorem left_inf_obeying (anti : AntitoneOn A (Ici 0)) (Z : E.Sub) (y : RealFiltration W.Sub) :
    t.left Z ⊓ obeying t A y = obeying t (fun s => Z ⊓ A s) y := by
  rw [← obeying_inf_obeying t antitoneOn_const anti, obeying_eq_along t fun _ => Z, t.along_const]

theorem left_sup_obeying (A : ℝ → E.Sub) (Z : E.Sub) (y : RealFiltration W.Sub) :
    t.left Z ⊔ obeying t A y = obeying t (fun s => Z ⊔ A s) y := by
  rw [obeying_eq_along, obeying_eq_along, t.along_sup, t.along_const]

theorem ae_le_of_const_le (ge : const c ≤ y) : ∀ᵐ b ∂y.law, c ≤ b := by
  have : y.law.real (Iio c) = 0 := by rw [law_real_Iio, const_le_iff.1 ge _ le_rfl]; exact sub_self _
  simpa using measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 this)

theorem ae_le_of_le_const (le : y ≤ const c) : ∀ᵐ b ∂y.law, b ≤ c := by
  have : y.law.real (Ioi c) = 0 := by
    rw [law_real_Ioi, iSup₂_eq_bot.2 fun b (hb : b ∈ Ioi c) => le_const_iff.1 le b hb]
    exact CompleteMetricLattice.val_bot
  simpa using measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 this)

theorem integral_orders_le {f : ℝ → ℝ} (nonneg : ∀ s, 0 ≤ f s) (ha : 0 ≤ a) (ge : const (-a) ≤ y)
    (le : ∀ s ∈ Icc 0 a, f s ≤ c) : ∫ b, f (max (-b) 0) ∂y.law ≤ W.dim * c := by
  refine (integral_mono_of_nonneg (.of_forall fun _ => nonneg _) (integrable_const c)
    ((ae_le_of_const_le ge).mono fun b hb => le _ ⟨le_max_right .., max_le (neg_le.1 hb) ha⟩)).trans_eq ?_
  rw [integral_const, law_real_univ]; rfl

theorem relVal_obeying_le (anti : AntitoneOn A (Ici 0)) (anti' : AntitoneOn A' (Ici 0)) (ha : 0 ≤ a)
    (ge : const (-a) ≤ y) (le : ∀ s ∈ Icc 0 a, relVal (A s) (A' s) ≤ c) :
    relVal (obeying t A y) (obeying t A' y) ≤ W.dim * c := by
  rw [obeying_eq_along, obeying_eq_along,
    t.relVal_along y (monotone_of_antitoneOn anti) (monotone_of_antitoneOn anti')]
  exact integral_orders_le (f := fun s => relVal (A s) (A' s)) (fun _ => relVal_nonneg ..) ha ge le

theorem lengthMod_obeying_le (hδ : 0 ≤ δ) (anti : AntitoneOn A (Ici 0)) (anti' : AntitoneOn A' (Ici 0))
    (ha : 0 ≤ a) (ge : const (-a) ≤ y) (le : ∀ s ∈ Icc 0 a, lengthMod δ (A s) (A' s) ≤ c) :
    lengthMod δ (obeying t A y) (obeying t A' y) ≤ W.dim * c := by
  rw [obeying_eq_along, obeying_eq_along,
    t.lengthMod_along y hδ (monotone_of_antitoneOn anti) (monotone_of_antitoneOn anti')]
  exact integral_orders_le (f := fun s => lengthMod δ (A s) (A' s)) (fun _ => lengthMod_nonneg ..) ha ge le

structure IsRuler (A : ℝ → E.Sub) (m a : ℝ) : Prop where
  anti : AntitoneOn A (Ici 0)
  rate_nonneg : 0 ≤ m
  nonneg : 0 ≤ a
  val_eq : ∀ s ∈ Icc 0 a, val (A s) = val (A 0) - m * s

theorem const_le_const' (le : a ≤ c) : (const a : RealFiltration W.Sub) ≤ const c :=
  const_le_iff.2 fun _ h => by rw [step_const, if_pos (h.trans le)]

theorem mean_const' (c : ℝ) : (const c : RealFiltration W.Sub).mean = c * W.dim := by
  rw [const, mean_translate, mean_zero, zero_add]; rfl

namespace IsRuler

variable (h : IsRuler A m a)
include h

theorem val_max (le : s ≤ a) : val (A (max s 0)) = val (A 0) - m * max s 0 :=
  h.val_eq _ ⟨le_max_right .., max_le le h.nonneg⟩

theorem antitone_max : Antitone fun s => A (max s 0) :=
  fun _ _ le => h.anti (mem_Ici.2 (le_max_right ..)) (mem_Ici.2 (le_max_right ..)) (by gcongr)

theorem antitone_steps : Antitone fun s => if s ≤ -1 then ⊤ else if s ≤ a then A (max s 0) else ⊥ := by
  intro s s' le
  dsimp only
  split_ifs <;> first | exact le_top | exact bot_le | exact h.antitone_max le | (exfalso; linarith)

def order : RealFiltration E.Sub where
  step s := if s ≤ -1 then ⊤ else if s ≤ a then A (max s 0) else ⊥
  antitone_step := h.antitone_steps
  iInf_le_step s := by
    have := h.nonneg
    split_ifs with low le
    · exact le_top
    · have lim : Tendsto (fun b => m * (max s 0 - max b 0)) (𝓝[<] s) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      refine relVal_nonpos_iff.1 (ge_of_tendsto lim ?_)
      filter_upwards [Ioo_mem_nhdsLT (not_le.1 low)] with b hb
      refine (relVal_mono (iInf₂_le b hb.2) le_rfl).trans_eq ?_
      rw [if_neg hb.1.not_ge, if_pos (hb.2.le.trans le), relVal_of_ge (h.antitone_max hb.2.le)]
      simp only [h.val_max le, h.val_max (hb.2.le.trans le)]
      ring
    · obtain ⟨b, hb, hb'⟩ := exists_between (not_le.1 le)
      exact (iInf₂_le b hb').trans (by rw [if_neg (by linarith), if_neg hb.not_ge])
  integrable_mul := h.antitone_steps.integrable_mul_of_mem_uIcc (const (-1)) (const a) fun s => by
    simp only [step_const]
    split_ifs <;> simp [uIcc]

theorem step_order (gt : -1 < s) (le : s ≤ a) : h.order.step s = A (max s 0) :=
  (if_neg gt.not_ge).trans (if_pos le)

theorem order_mem : h.order ∈ Icc (const (-1)) (const a) :=
  ⟨const_le_iff.2 fun _ le => if_pos le,
    le_const_iff.2 fun _ lt => (if_neg (by linarith [h.nonneg])).trans (if_neg (not_le.2 lt))⟩

theorem law_order {s s' : ℝ} (gt : -1 < s) (le : s ≤ s') (le' : s' ≤ a) :
    h.order.law (Ico s s') = .ofReal (m * (max s' 0 - max s 0)) := by
  rw [← ofReal_measureReal, law_real_Ico _ le, h.step_order gt (le.trans le'),
    h.step_order (gt.trans_le le) le', h.val_max le', h.val_max (le.trans le')]
  congr 1; ring

theorem integral_order {f : ℝ → ℝ} (zero : ∀ s ∉ Ico 0 a, f s = 0) : ∫ s, f s ∂h.order.law = m * ∫ s, f s := by
  have : h.order.law.restrict (Ico 0 a) = ENNReal.ofReal m • volume.restrict (Ico 0 a) := by
    refine Measure.ext_of_Ici _ _ fun c => ?_
    have eq : Ici c ∩ Ico 0 a = Ico (max c 0) a := by ext; simp [and_assoc]
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Ici, Measure.restrict_apply measurableSet_Ici, eq]
    obtain le | le := le_total (max c 0) a
    · rw [h.law_order (by linarith [le_max_right c 0]) le le_rfl, ENNReal.ofReal_mul h.rate_nonneg]
      simp [h.nonneg]
    · simp [Ico_eq_empty_of_le le]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero, this, integral_smul_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero zero, ENNReal.toReal_ofReal h.rate_nonneg, smul_eq_mul]

variable (hy : y ∈ Icc (const (-a)) (const 0)) (hy' : y' ∈ Icc (const (-a)) (const 0))
include hy

theorem obeying_eq : obeying t A y = t.swap.along h.order fun s => y.step (-s) := by
  have eq {s} (h0 : 0 ≤ s) (le : s ≤ a) : t.swap.left (y.step (-s)) ⊓ t.swap.right (h.order.step s) =
      t.left (A s) ⊓ t.right (y.step (-s)) := by
    rw [h.step_order (by linarith) le, max_eq_left h0, inf_comm]; rfl
  refine le_antisymm (iSup₂_le fun s hs => ?_) (iSup_le fun s => ?_)
  · obtain le | le := le_total s a
    · exact (eq hs le).ge.trans (t.swap.le_along h.order (fun s => y.step (-s)) s)
    · refine le_trans ?_ ((eq h.nonneg le_rfl).ge.trans (t.swap.le_along h.order (fun s => y.step (-s)) a))
      exact inf_le_inf (t.left_mono (h.anti h.nonneg hs le))
        (t.right_mono (le_top.trans (const_le_iff.1 hy.1 _ le_rfl).ge))
  · obtain lt | hs := lt_or_ge s 0
    · simp [le_const_iff.1 hy.2 _ (neg_pos.2 lt)]
    obtain le | lt := le_or_gt s a
    · exact (eq hs le).le.trans (le_obeying t A y hs)
    · simp [le_const_iff.1 h.order_mem.2 _ lt]

theorem obeying_eq_step : obeying t A y = (t.sum h.order y).step 0 := by
  rw [← t.swap_sum, t.swap.step_sum_eq_along, h.obeying_eq t hy]
  simp only [zero_sub]

include hy'

theorem integral_steps {f : W.Sub → W.Sub → ℝ} (zero : ∀ Y, f Y Y = 0) :
    ∫ s, f (y.step (-s)) (y'.step (-s)) ∂h.order.law = m * ∫ b, f (y.step b) (y'.step b) := by
  rw [h.integral_order fun s hs => ?_, integral_neg_eq_self fun b => f (y.step b) (y'.step b)]
  obtain lt | le := lt_or_ge s 0
  · rw [le_const_iff.1 hy.2 _ (neg_pos.2 lt), le_const_iff.1 hy'.2 _ (neg_pos.2 lt), zero]
  · have := neg_le_neg (not_lt.1 fun lt => hs ⟨le, lt⟩)
    rw [const_le_iff.1 hy.1 _ this, const_le_iff.1 hy'.1 _ this, zero]

omit h hy hy' in
theorem monotone_step_neg (y : RealFiltration W.Sub) : Monotone fun s => y.step (-s) :=
  fun _ _ le => y.antitone_step (neg_le_neg le)

theorem obeying_inf : obeying t A (y ⊓ y') = obeying t A y ⊓ obeying t A y' := by
  rw [h.obeying_eq t hy, h.obeying_eq t hy', h.obeying_eq t ⟨le_inf hy.1 hy'.1, inf_le_of_left_le hy.2⟩]
  exact t.swap.along_inf _ (monotone_step_neg y) (monotone_step_neg y')

theorem relVal_obeying : relVal (obeying t A y) (obeying t A y') = m * relVal y y' := by
  rw [h.obeying_eq t hy, h.obeying_eq t hy', t.swap.relVal_along _ (monotone_step_neg y) (monotone_step_neg y'),
    h.integral_steps hy hy' fun _ => relVal_eq_zero_iff.2 le_rfl]
  exact congrArg _ (mean_sub_mean_eq_integral y (y ⊓ y')).symm

theorem lengthMod_obeying (hδ : 0 ≤ δ) :
    lengthMod δ (obeying t A y) (obeying t A y') = m * ∫ b, lengthMod δ (y.step b) (y'.step b) := by
  rw [h.obeying_eq t hy, h.obeying_eq t hy',
    t.swap.lengthMod_along _ hδ (monotone_step_neg y) (monotone_step_neg y'),
    h.integral_steps hy hy' (lengthMod_self δ)]

omit hy'

theorem val_obeying : val (obeying t A y) = val (A 0) * W.dim + m * y.mean := by
  have := h.relVal_obeying t ⟨hy.1.trans hy.2, le_rfl⟩ hy
  have top := obeying_const t h.anti le_rfl
  rw [neg_zero] at top
  rw [relVal_of_ge (obeying_mono t (fun _ _ => le_rfl) hy.2), relVal_of_ge hy.2, top, t.val_left,
    val_eq_mean, val_eq_mean, mean_const'] at this
  linarith

theorem relVal_translate_le (hθ : 0 ≤ θ) :
    relVal (obeying t A (y.translate θ)) (obeying t A y) ≤ m * (θ * W.dim) := by
  have le : y ≤ y.translate θ := le_def.2 fun _ => y.antitone_step (by linarith)
  rw [← obeying_inf_zero, h.relVal_obeying t ⟨hy.1.trans (le_inf le hy.2), inf_le_right⟩ hy]
  refine mul_le_mul_of_nonneg_left ((relVal_mono inf_le_left le_rfl).trans_eq ?_) h.rate_nonneg
  rw [relVal_of_ge le, val_eq_mean, val_eq_mean, mean_translate, add_sub_cancel_left]; rfl

theorem le_obeying_of_forall (top : X ≤ t.left (A 0))
    (le : ∀ s ∈ Ioc 0 a, X ≤ t.left (A s) ⊔ t.right (y.step (-s))) : X ≤ obeying t A y := by
  obtain rfl | pos := h.nonneg.eq_or_lt
  · exact top.trans (left_le_obeying t A le_rfl hy.1)
  have lim : Tendsto (fun n : ℕ => m * (a / n * W.dim)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat a).mul_const W.dim).const_mul m
  refine relVal_nonpos_iff.1 (ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_))
  have eq : n * (a / n) = a := by field_simp
  refine (relVal_mono ?_ le_rfl).trans (h.relVal_translate_le t hy (by positivity))
  refine le_obeying_of_grid t (n := n) (by positivity) (by rw [eq]; exact hy.1) top
    fun k hk => le _ ⟨by positivity, le_trans ?_ eq.le⟩
  gcongr
  exact_mod_cast hk

theorem degGE_obeying [E.IsNeutral] [Cover.IsSpace W] {H c₀ c₁ c₂ : ℝ} (ht : HtLE y H) (hc : 0 ≤ c₂)
    (hA : ∀ s ∈ Icc 0 a, (A s).DegGE (-(c₀ + c₁ * s + c₂ * s ^ 2))) :
    (obeying t A y).DegGE (-(c₀ - c₁ * y.mean + c₂ * ‖y‖ ^ 2 + m * H)) := by
  have ha := h.nonneg
  have hm := h.rate_nonneg
  have hH := ht.nonneg
  have : IsProbabilityMeasure y.law := y.isProbabilityMeasure_law Cover.IsSpace.dim_eq
  set g : ℝ → ℝ → ℝ := fun ε b => c₀ + |c₁| * ε - c₁ * b + c₂ * b ^ 2
  have near {ε b s : ℝ} (hb : b ∈ Icc (-a) 0) (gt : -1 < s) (hs : s ∈ Icc (-ε - b) (-b)) :
      (h.order.step s).DegGE (-g ε b) := by
    have le : max s 0 ≤ -b := max_le hs.2 (by linarith [hb.2])
    rw [h.step_order gt (by linarith [hb.1, hs.2])]
    obtain ⟨fin, deg⟩ := hA (max s 0) ⟨le_max_right .., by linarith [hb.1]⟩
    have h₁ : c₂ * max s 0 ^ 2 ≤ c₂ * (-b) ^ 2 := by gcongr
    have h₂ : -c₁ * (-b - max s 0) ≤ |c₁| * ε :=
      mul_le_mul (neg_le_abs _) (by linarith [le_max_left s 0, hs.1]) (by linarith) (abs_nonneg _)
    exact ⟨fin, by simp only [g]; linarith⟩
  have g₀ {ε b : ℝ} (hε : 0 ≤ ε) (hb : b ∈ Icc (-a) 0) : 0 ≤ g ε b := by
    have := near (ε := ε) hb (s := -b) (by linarith [hb.2]) ⟨by linarith, le_rfl⟩
    linarith [this.2, IsNeutral.deg_nonpos this.1]
  have hx := HtLE.of_bounded (h := g (a + 1) (-a)) (by linarith) h.order_mem.1 h.order_mem.2 fun s => by
    have pos := g₀ (ε := a + 1) (b := -a) (by linarith) ⟨le_rfl, by linarith⟩
    obtain le | gt := le_or_gt s (-1)
    · rw [const_le_iff.1 h.order_mem.1 _ le, ← Sub.height_le_iff pos]; simp
    obtain le | lt := le_or_gt s a
    · exact near ⟨le_rfl, by linarith⟩ gt ⟨by linarith, by linarith⟩
    · rw [le_const_iff.1 h.order_mem.2 _ lt, ← Sub.height_le_iff pos]; simp
  have ae : ∀ᵐ b ∂y.law, b ∈ Icc (-a) 0 := (ae_le_of_const_le hy.1).and (ae_le_of_le_const hy.2)
  have i₁ : Integrable (fun b => c₁ * b) y.law := (y.memLp_law.integrable one_le_two).const_mul _
  have i₂ : Integrable (fun b => c₂ * b ^ 2) y.law := y.memLp_law.integrable_sq.const_mul _
  have i₃ (ε) : Integrable (fun b => c₀ + |c₁| * ε - c₁ * b) y.law := (integrable_const _).sub i₁
  have total (ε) : ∫ b, g ε b ∂y.law = c₀ + |c₁| * ε - c₁ * y.mean + c₂ * ‖y‖ ^ 2 := by
    simp only [g]
    rw [integral_add (i₃ ε) i₂, integral_sub (integrable_const _) i₁, integral_const_mul, integral_const_mul,
      integral_law, integral_sq_law]
    simp
  have main : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ c ∈ Ioo (-ε) 0,
      ((t.sum h.order y).step c).DegGE (-(∫ b, g ε b ∂y.law + m * H)) := by
    rintro ε ⟨pos, lt⟩
    have pos' : 0 ≤ ∫ b, g ε b ∂y.law := integral_nonneg_of_ae (ae.mono fun _ => g₀ pos.le)
    have conv (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
        μ.conv ν (Ioo (-ε) 0) = ∫⁻ b, μ (Ioo (-ε - b) (-b)) ∂ν := by
      rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Ioo,
        Measure.prod_apply_symm (measurableSet_Ioo.preimage (by fun_prop))]
      simp [preimage_preimage]
    have : SFinite (heightMeasure h.order) := by unfold heightMeasure; infer_instance
    have : SFinite (heightMeasure y) := by unfold heightMeasure; infer_instance
    have first : (heightMeasure h.order).conv y.law (Ioo (-ε) 0) ≤ .ofReal (∫ b, g ε b ∂y.law) * .ofReal ε := by
      rw [conv, ofReal_integral_eq_lintegral_ofReal (f := g ε) ((i₃ ε).add i₂) (ae.mono fun _ => g₀ pos.le),
        ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (ae.mono fun b hb => ?_)
      rw [heightMeasure_apply]
      refine (setLIntegral_mono' measurableSet_Ioo fun s hs => (Sub.height_le_iff (g₀ pos.le hb)).2
        (near hb (by linarith [hs.1, hb.2]) (Ioo_subset_Icc_self hs))).trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioo]
      congr 2; ring
    have second : h.order.law.conv (heightMeasure y) (Ioo (-ε) 0) ≤ .ofReal (m * ε) * .ofReal H := by
      rw [conv]
      refine (lintegral_mono_ae (g := fun _ => .ofReal (m * ε)) ?_).trans ?_
      · refine (ae_withDensity_iff (measurable_height_step y)).2 (.of_forall fun b hb => ?_)
        have h₁ : -a ≤ b := not_lt.1 fun lt => hb (by simp [const_le_iff.1 hy.1 _ lt.le])
        have h₂ : b ≤ 0 := not_lt.1 fun lt => hb (by simp [le_const_iff.1 hy.2 _ lt])
        refine (measure_mono Ioo_subset_Ico_self).trans ?_
        rw [h.law_order (by linarith) (by linarith) (by linarith), max_eq_left (by linarith)]
        gcongr
        linarith [le_max_left (-ε - b) 0]
      · rw [lintegral_const, heightMeasure_apply, Measure.restrict_univ]
        gcongr
        exact ht.le
    have := exists_step_of_heightMeasure_le (x := t.sum h.order y) (h := (∫ b, g ε b ∂y.law + m * H) * ε)
      (neg_lt_zero.2 pos) (by positivity) ((t.heightMeasure_sum_le hx ht _).trans
        ((add_le_add first second).trans_eq (by
          rw [← ENNReal.ofReal_mul pos', ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring)))
    simpa only [zero_sub, neg_neg, mul_div_cancel_right₀ _ pos.ne'] using this
  choose! c mem deg using main
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have lim : Tendsto c (𝓝[>] 0) (𝓝[<] 0) := tendsto_nhdsWithin_iff.2
    ⟨squeeze_zero_norm' (small.mono fun ε hε => abs_le.2 ⟨(mem ε hε).1.le, (mem ε hε).2.le.trans hε.1.le⟩)
      nhdsWithin_le_nhds, small.mono fun ε hε => (mem ε hε).2⟩
  rw [h.obeying_eq_step t hy]
  refine Sub.DegGE.of_tendsto (((t.sum h.order y).tendsto_step_nhdsLT 0).comp lim) ?_ (small.mono deg)
  simp only [total]
  exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds

end IsRuler

end FontaineMazurTheory.DeRham
