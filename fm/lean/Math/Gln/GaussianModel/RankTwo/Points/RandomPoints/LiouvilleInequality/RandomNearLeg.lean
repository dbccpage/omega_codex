import Gln.GaussianModel.RankTwo.Points.RandomPoints.DyadicLegs
import Gln.GaussianModel.RankTwo.Foundations.Weights.Integral

noncomputable section
namespace RankTwoForms.Points.RandomLegLoss
open GaussianFoundations Maass Planes Filter Topology MeasureTheory Set Real
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {ν : Weight (Far W)} {c : ℝ}

abbrev nearBox : Set LogLeg := Ioc 0 1 ×ˢ Metric.closedBall 0 2⁻¹ ×ˢ {0}
abbrev farBox : Set LogLeg := Icc 0 2 ×ˢ Metric.closedBall 0 1 ×ˢ {e | IsBoundedSheet e}

abbrev logHaar : Measure LogLeg := volume.prod (volume.prod .count)

instance : IsProbabilityMeasure (logHaar.restrict nearBox) := ⟨by simp [Real.volume_pi_closedBall]⟩
instance : IsFiniteMeasure (logHaar.restrict farBox) := ⟨by
  simpa [Real.volume_pi_closedBall] using ENNReal.mul_lt_top (a := 2) (by simp) (ENNReal.mul_lt_top (a := 2 ^ datum.d) (by simp) (Measure.count_apply_lt_top.2 finite_isBoundedSheet))⟩

def nearLog : Weight LogLeg := .ofMeasure (logHaar.restrict nearBox)

instance : nearLog.IsMean := inferInstanceAs (Weight.ofMeasure _).IsMean

theorem ae_nearLog : ∀ᶠ x in nearLog.ae, x ∈ nearBox := Weight.ae_ofMeasure_le (ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_closedBall.prod .of_discrete)))

structure Gentle (E : ℕ → RayPrime → L.Place → LogLeg → ℝ) : Prop where
  mem : ∃ C, ∀ P p v y, E P p v y ∈ Icc 0 C
  measurable (P p y) : Measurable (E P p · y)
  holder : ∃ C, ∀ P p v x y, dist (E P p v x) (E P p v y) ≤ C * √(dist x y)

variable {E : ℕ → RayPrime → L.Place → LogLeg → ℝ}

def along (E : ℕ → RayPrime → L.Place → LogLeg → ℝ) (x : LogLeg) (F : Far W) : ℝ := ultrafilterLimitMean F.𝒰 fun i => E (dyadicBase (F.p i)) (F.p i) (F.v i) (x + (F.p i).leg.log)

theorem Gentle.bdd (e : Gentle E) {T : Type*} (x : T → LogLeg) (F : T → Far W) : Bdd fun t => along E (x t) (F t) :=
  e.mem.elim fun _ m => .of_mem fun _ => Weight.mem_Icc _ fun _ => m ..

theorem equicontinuous_of_sqrt {T X : Type*} [PseudoMetricSpace X] {f : T → X → ℝ} (h : ∀ x y t, dist (f t x) (f t y) ≤ c * √(dist x y)) : Equicontinuous f :=
  Metric.equicontinuous_of_continuity_modulus (c * √·) (Continuous.tendsto' (by fun_prop) _ _ (by simp)) f h

theorem Gentle.mean_le (e : Gentle E) (h : IsFarLaw ν) (k : ∀ᶠ P in atTop, ∀ y ∈ farBox, dyadicMean W P (E P · · (y + (Leg.real P).log)) ≤ c) :
    (nearLog fun x => ν (along E x)) ≤ 6 * classDeg * logHaar.real farBox * c := by
  obtain ⟨⟨C, mem⟩, meas, D, d⟩ := e
  have := h.isMean
  let w : Weight (PrimePlace L) := ν.bind fun F => (ultrafilterLimitMean F.𝒰).map fun i => (F.p i, F.v i)
  let f (o : PrimePlace L) (x) := E (dyadicBase o.1) o.1 o.2 (x + o.1.leg.log)
  let g (P p v) := ∫ y in farBox, E P p v (y + (Leg.real P).log) ∂logHaar
  have near x y o : dist (f o x) (f o y) ≤ D * √(dist x y) := (d ..).trans (by simp)
  have cont P p v : Continuous (E P p v) := (equicontinuous_of_sqrt fun x y v => d P p v x y).continuous v
  have le P p v y : |E P p v y| ≤ C := (abs_of_nonneg (mem ..).1).trans_le (mem ..).2
  have joint P p : Measurable fun a : L.Place × LogLeg => E P p a.1 (a.2 + (Leg.real P).log) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun y v => E P p v y) (cont P p) (meas P p)).comp ((measurable_snd.add_const _).prodMk measurable_fst)
  have err : IsError fun p => g (dyadicBase p) p := ⟨fun _ _ => integral_nonneg fun _ => (mem ..).1,
    ⟨_, fun _ => norm_integral_le_of_norm_le_const (G := ℝ) (.of_forall fun _ => le ..)⟩, fun _ => (joint ..).stronglyMeasurable.integral_prod_right'.measurable⟩
  calc
    _ = ∫ x in nearBox, w (f · x) ∂logHaar := Weight.ofMeasure_apply <| Bdd.integrable ⟨C, fun _ => w.abs_le_const fun _ => le ..⟩
      ((equicontinuous_of_sqrt (f := fun _ x => w (f · x)) fun x y _ => w.abs_sub_le_const (near x y)).continuous ()).aestronglyMeasurable
    _ = w fun o => ∫ x in nearBox, f o x ∂logHaar := .symm <| (w.controlled_of_equicontinuous (equicontinuous_of_sqrt near) fun _ => ⟨C, fun _ => le ..⟩).integral
      (fun o => ((equicontinuous_of_sqrt near).continuous o).aestronglyMeasurable) (integrable_const C) (.of_forall fun _ => ⟨trivial, fun _ => le ..⟩)
    _ ≤ w fun o => g (dyadicBase o.1) o.1 o.2 := by
      refine w.mono (fun o => ?_) ⟨_, fun _ => norm_integral_le_of_norm_le_const (G := ℝ) (.of_forall fun _ => le ..)⟩ err.bdd
      obtain ⟨a, b⟩ := offset_fst (mem_dyadicBase o.1)
      have m : MeasurePreserving (· + offset o.1 (dyadicBase o.1)) logHaar logHaar := (measurePreserving_add_right _ _).prod ((measurePreserving_add_right _ _).prod (measurePreserving_add_right _ _))
      refine le_of_eq_of_le (.trans (by simp [f, offset, add_assoc])
        (m.setIntegral_image_emb (measurableEmbedding_addRight _) (fun y => E (dyadicBase o.1) o.1 o.2 (y + (Leg.real (dyadicBase o.1)).log)) nearBox).symm) <|
        setIntegral_mono_set (Bdd.integrable ⟨C, fun _ => le ..⟩ ((cont ..).comp (continuous_add_const _)).aestronglyMeasurable) (.of_forall fun _ => (mem ..).1) (.of_forall ?_)
      rintro _ ⟨x, ⟨⟨c, d⟩, e, (z : _ = _)⟩, rfl⟩
      exact ⟨⟨add_nonneg c.le a, (add_le_add d b).trans_eq one_add_one_eq_two⟩,
        mem_closedBall_zero_iff.2 ((norm_add_le_of_le (mem_closedBall_zero_iff.1 e) offset_snd).trans (by norm_num)), by simpa [z, offset_cls] using isBoundedSheet_cls o.1⟩
    _ ≤ 6 * classDeg * (logHaar.real farBox * c) := by
      refine h.apply_le err (err.bdd.imp fun _ b F => (ultrafilterLimitMean F.𝒰).abs_le_const fun _ => b _) (.of_forall fun F => tendsto_ultrafilterLimitMean _ _ (err.bdd.comp fun i => (F.p i, F.v i)))
        (err.integral_le (k.mono fun P k => ?_))
      have int p : Integrable (fun a : L.Place × LogLeg => E P p a.1 (a.2 + (Leg.real P).log)) ((places W p).prod (logHaar.restrict farBox)) :=
        Bdd.integrable ⟨C, fun _ => le ..⟩ (joint P p).aestronglyMeasurable
      have one (p : RayPrime) (_ : p ∈ dyadic P) := (int p).integral_prod_right.const_mul (log p / classDeg)
      have := setIntegral_mono_on ((integrable_finsetSum _ one).div_const P) (integrable_const c) (measurableSet_Icc.prod (measurableSet_closedBall.prod .of_discrete)) k
      rw [integral_div, integral_finsetSum _ one] at this
      simpa [-Leg.log_real, dyadicMean, g, integral_const_mul, fun p => integral_integral_swap (f := fun v y => E P p v (y + (Leg.real P).log)) (int p)] using this
    _ = _ := by ring

end RankTwoForms.Points.RandomLegLoss
