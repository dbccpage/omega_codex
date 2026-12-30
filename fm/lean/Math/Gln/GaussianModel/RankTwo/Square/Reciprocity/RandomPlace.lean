import Gln.GaussianModel.RankTwo.Square.Reciprocity.CongruentSubspaces
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.PlacesOfPeriod
import Gln.GaussianModel.RankTwo.Square.Kernels.SharpLiouville
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions
import Gln.GaussianModel.RankTwo.Foundations.Weights.Measure
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.MeanOverPlaces

noncomputable section
namespace RankTwoForms.Square.Mirror
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Set Real MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)

def primeSum (t : ℝ) (f : RayPrime → ℝ) : ℝ := ∑ p ∈ primesIn 1 t, log p / p * f p

variable {t a b c C ε δ : ℝ}

theorem primeSum_le {f g : RayPrime → ℝ} (p : 0 ≤ a) (q : ∀ p, 0 ≤ g p) (h : ∀ p ∈ primesIn 1 t, f p ≤ a + g p / log p) :
    primeSum t f ≤ 9 * classDeg * a + exp (-t) * ∑ p ∈ primesIn 1 t, g p := by
  have : classDeg * log 4 * exp 1 ≤ 9 * classDeg := by grw [log_le_sub_one_of_pos four_pos, exp_one_lt_three]; linarith
  grw [← this, ← sum_primesIn_le 1 t, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p m => ?_
  have := log_prime_pos p; have := prime_pos p; have := q p
  grw [h p m, (mem_primesIn.1 m).1, exp_neg, exp_log ‹_›]; field_simp; rfl

theorem primeSum_le_const {f : RayPrime → ℝ} (p : 0 ≤ a) (h : ∀ p ∈ primesIn 1 t, f p ≤ a) : primeSum t f ≤ 9 * classDeg * a := by
  simpa using primeSum_le (t := t) (f := f) (g := 0) p (by simp) (by simpa using h)

theorem eventually_primeSum_one : ∃ m > 0, ∀ᶠ t in atTop, m ≤ primeSum t fun _ => 1 := by
  obtain ⟨c, p, h⟩ := rayPrimes.exists_window (r := 1 / 3) (by positivity)
  refine ⟨c, p, ((Probe.tendsto_real.comp (tendsto_atTop_add_const_right _ (1 / 2) tendsto_id)).eventually h).mono fun P ⟨s, near, le⟩ => ?_⟩
  simp [Primes.weight, exp_log (prime_pos _)] at le
  simp only [primeSum, mul_one]
  refine le.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p m => ?_) fun p _ _ => (weight_pos p).le)
  have := abs_le.1 (show |log p - (P + 1 / 2)| ≤ _ from (le_max_left ..).trans (near p m))
  exact mem_primesIn.2 ⟨by linarith, by linarith⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]

theorem integrable_div_order (D : PrimeDivisors L RayPrime) {f : L.Place → ℝ} (i : Integrable f) (p) : Integrable (fun v => f v / order (D.div p) v) (placesOver D p) := by
  rw [placesOver, integrable_withDensity_iff (measurable_order _).ennreal_ofReal (by simp)]
  refine (i.indicator (measurable_order (D.div p) (measurableSet_singleton 0).compl)).congr (.of_forall fun v => ?_)
  by_cases z : order (D.div p) v = 0 <;> simp [z, order_nonneg]

theorem sum_integral_div_order_le (D : PrimeDivisors L RayPrime) {f : L.Place → ℝ} (i : Integrable f) (z : 0 ≤ᵐ[volume] f) (S : Finset RayPrime) :
    ∑ p ∈ S, ∫ v, f v / order (D.div p) v ∂placesOver D p ≤ ∫ v, f v := by
  have j (p) : Integrable fun v => order (D.div p) v * (f v / order (D.div p) v) := by
    simpa [order_nonneg, mul_comm] using (integrable_withDensity_iff (measurable_order _).ennreal_ofReal (by simp)).1 (integrable_div_order D i p)
  simp only [integral_placesOver]
  rw [← integral_finsetSum _ fun p _ => j p]
  refine integral_mono_ae (integrable_finsetSum _ fun p _ => j p) i ?_
  filter_upwards [z, ae_all_iff.2 fun p => Motives.ae_hasOrder (D.div_nonneg p)] with v z o
  by_cases! e : ∃ p ∈ S, order (D.div p) v ≠ 0
  · obtain ⟨p, m, n⟩ := e
    rw [Finset.sum_eq_single_of_mem p m fun q _ k => ?_, mul_div_cancel₀ _ n]
    have := Motives.ordAt_inf (D.div_nonneg q) (D.div_nonneg p) v
    rw [D.div_inf k, (Motives.HasOrder.zero v).ordAt, (o p).ordAt, eq_comm] at this
    exact mul_eq_zero_of_left ((o q).unique (Motives.hasOrder_iff.2 ⟨D.div_nonneg q, le_rfl, by simpa [((o p).2.lt_of_ne' n).not_ge] using this⟩)) _
  · rwa [Finset.sum_eq_zero fun p m => by simp [e p m]]

structure Comparable (c : ℝ) (x : PrimePlace L) : Prop extends Q.Regular x where
  order_pos : 0 < order (Θ.primes.div x.1) x.2
  ord_eq : ord (Θ.primes.div x.1) x.2 = order (Θ.primes.div x.1) x.2
  le_unit : c * (log x.1 * order (Θ.primes.div x.1) x.2) ≤ Q.unit x
  unit_le : c * Q.unit x ≤ log x.1 / classDeg * order (Θ.primes.div x.1) x.2

structure InWindow (c C t : ℝ) (w : Weight (PrimePlace L)) : Prop where
  pos : 0 < c
  nonneg : 0 ≤ C
  mass_eq : w.mass = 1
  comparable : ∀ᶠ x in w.ae, Comparable Q c x
  le {f : PrimePlace L → ℝ} (g : RayPrime → L.Place → ℝ) : Bdd f → (∀ p, Integrable (g p) (placesOver Θ.primes p)) → 0 ≤ g →
    (∀ᵐ v, ∀ p, Comparable Q c (p, v) → f (p, v) ≤ g p v) → w f ≤ C * primeSum t fun p => ∫ v, g p v ∂placesOver Θ.primes p

theorem exists_inWindow (e : 0 < ε) : ∃ c > 0, ∃ C > 0, ∀ᶠ t in atTop, ∃ w, InWindow Q c C t w ∧
    ∀ s, (∀ p, MeasurableSet {v | (p, v) ∈ s}) → window Θ.primes 1 t s ≤ .ofReal (ε + 9 * classDeg * w.prob s) := by
  obtain ⟨m, pos, heavy⟩ := eventually_primeSum_one
  have one : (1 : ℝ) ≤ classDeg := mod_cast classDeg_pos
  obtain ⟨c, c0, comp⟩ := Crossings.comparable (Q := Q) (.ofReal (min ε (m / 2) / (9 * classDeg))) (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨c / classDeg, by positivity, (m / 2)⁻¹, by positivity, ?_⟩
  filter_upwards [heavy, eventually_primesIn comp 1] with t heavy comp
  let w : Weight (PrimePlace L) := ∑ p ∈ primesIn 1 t, ((Weight.ofMeasure (placesOver Θ.primes p)).map (p, ·)).scale _ (weight_pos p).le
  have sum f : w f = primeSum t fun p => Weight.ofMeasure (placesOver Θ.primes p) (f ⟨p, ·⟩) := by simp [w, primeSum]
  have prob s : w.prob s = primeSum t fun p => (Weight.ofMeasure (placesOver Θ.primes p)).prob {v | (p, v) ∈ s} := sum _
  have same {s} (h : ∀ p, MeasurableSet {v | (p, v) ∈ s}) : window Θ.primes 1 t s = .ofReal (w.prob s) := by
    rw [window_apply, prob, primeSum, ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (weight_pos p).le (by simp)]
    simp [ENNReal.ofReal_mul (weight_pos _).le, Weight.prob_ofMeasure (h _)]
  have total : w.prob univ ≤ 9 * classDeg * 1 := prob _ ▸ primeSum_le_const zero_le_one (by simp)
  let E := {x | Comparable Q (c / classDeg) x}
  have out : w.prob Eᶜ ≤ 9 * classDeg * (min ε (m / 2) / (9 * classDeg)) := prob _ ▸ primeSum_le_const (by positivity) fun p m => by
    refine (Weight.prob_ofMeasure_le _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono_ae ?_).trans (comp p m)))
    filter_upwards [ae_order_pos Θ.primes p, (placesOver_ac Θ.primes p).ae_le (Motives.ae_hasOrder (Θ.primes.div_nonneg p)),
      (placesOver_ac Θ.primes p).ae_le (ae_ord_eq_order (Θ.primes.div p))] with v o r eq n k
    have z := mul_pos (log_prime_pos p) o
    have l := (le_div_iff₀ z).1 k.1
    refine n ⟨⟨r.regular o, (mul_pos c0 z).trans_le l⟩, o, eq, le_trans (by grw [div_le_self c0.le one]) l, ?_⟩
    simp only [div_mul_eq_mul_div]; gcongr ?_ / _; exact (le_inv_mul_iff₀ c0).1 ((div_le_iff₀ z).1 k.2)
  rw [mul_div_cancel₀ _ (by positivity)] at out
  replace heavy : m ≤ w.mass := by simpa [← w.prob_univ, prob] using heavy
  have big : m / 2 ≤ w.prob E := by linarith [w.prob_compl E, min_le_right ε (m / 2)]
  have z : 0 < w.prob E := by linarith
  refine ⟨w.cond E, ⟨by positivity, by positivity, (w.isMean_cond z).1, (w.ae_cond_iff z).2 (.of_forall fun _ => id), fun {f} g b i n l => ?_⟩, fun s h => ?_⟩
  · obtain ⟨B, B0, le⟩ := b.exists_pos
    have k : w (E.indicator f) ≤ primeSum t fun p => ∫ v, g p v ∂placesOver Θ.primes p := by
      rw [sum]; refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (weight_pos p).le
      have j := (i p).inf (integrable_const B)
      refine le_trans ((Weight.mono_ae _ (Weight.ae_ofMeasure_le ?_) ((b.indicator E).comp _) (.of_mem fun v => ⟨le_min (n p v) B0.le, min_le_right ..⟩)).trans_eq
        (Weight.ofMeasure_apply j)) (integral_mono j (i p) inf_le_left)
      filter_upwards [(placesOver_ac Θ.primes p).ae_le l] with v l
      exact indicator_apply_le' (fun m => le_min (l p m) (le_of_abs_le (le _))) fun _ => le_min (n p v) B0.le
    have : 0 ≤ primeSum t fun p => ∫ v, g p v ∂placesOver Θ.primes p := Finset.sum_nonneg fun p _ => mul_nonneg (weight_pos p).le (integral_nonneg (n p))
    grw [Weight.cond_apply, Weight.restrict_apply, k, ← big, div_eq_inv_mul]
  rw [same h, Weight.prob_cond, ← w.prob_inter_add_diff s E, inter_comm]; apply ENNReal.ofReal_le_ofReal
  have : w.prob (E ∩ s) / (9 * classDeg) ≤ w.prob (E ∩ s) / w.prob E := div_le_div_of_nonneg_left (by simp) z (by linarith [w.prob_mono (subset_univ E)])
  rw [div_le_iff₀' (by positivity)] at this
  linarith [w.prob_mono (show s \ E ⊆ Eᶜ from fun _ => And.right), min_le_left ε (m / 2)]

namespace InWindow
variable {Q} {w : Weight (PrimePlace L)} (h : InWindow Q c C t w)
include h

theorem prime_le {f : RayPrime → ℝ} (b : Bdd f) (p : 0 ≤ f) : w (f ·.1) ≤ C * primeSum t f := by
  simpa using h.le (fun p _ => f p) (b.comp Prod.fst) (by simp) (fun _ _ => p _) (by simp)

theorem reductionRankModulo_le (p : 0 < δ) (X Y : RayPrime → L.Sub ι) : w (fun x => Q.reductionRankModulo x (c * δ) (Y x.1) (X x.1)) ≤
    C * primeSum t fun p => distAt ((δ * log p / classDeg) • Θ.primes.div p) (X p) (Y p) := by
  convert h.le (f := fun x => Q.reductionRankModulo x (c * δ) (Y x.1) (X x.1)) (fun p v => locDist v (δ * log p / classDeg * order (Θ.primes.div p) v) (X p) (Y p)) (by fun_prop)
    (fun p => (Bdd.of_mem fun _ => ⟨locDist_nonneg .., locDist_le_card ..⟩).integrable (measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _)).aestronglyMeasurable)
    (fun _ _ => locDist_nonneg ..) (.of_forall fun v q k => ?_) with q
  · rw [integral_placesOver, integral_locDist_mul _ _ (Θ.primes.div_nonneg q) (by positivity [log_prime_pos q, classDeg_pos]), Θ.primes.divisorDegree_div, one_mul]
  refine ((le_add_of_nonneg_left (Q.reductionRankModulo_nonneg ..)).trans_eq (Orbit.reductionRankModulo_add Q k.pos (mul_pos h.pos p) (X q) (Y q))).trans (monotone_locDist _ _ _ ?_)
  linear_combination δ * k.unit_le

theorem loss_le (p : 0 < δ) {X Y : L.Sub ι} (x : Bdl X) (y : Bdl Y) : w (Q.loss · δ X Y) ≤ C * exp (-t) / (c * δ) * (ht X + ht Y - ht (X ⊓ Y)) := by
  have := h.pos; have := h.nonneg
  have n p v : 0 ≤ colength X Y v / order (Θ.primes.div p) v := div_nonneg (by simp) (order_nonneg ..)
  grw [h.le (f := (Q.loss · δ X Y)) (fun p v => colength X Y v / order (Θ.primes.div p) v / (c * δ) / log p) (by fun_prop)
    (fun p => ((integrable_div_order _ (integrable_colength X Y) p).div_const _).div_const _) (fun q v => show 0 ≤ _ / _ by positivity [n q v])]
  · simp only [integral_div]
    grw [primeSum_le le_rfl (g := fun p => (∫ v, colength X Y v / order (Θ.primes.div p) v ∂placesOver Θ.primes p) / (c * δ))
      (fun q => div_nonneg (integral_nonneg (n q)) (by positivity)) fun _ _ => (zero_add _).ge, ← Finset.sum_div,
      sum_integral_div_order_le _ (integrable_colength X Y) (.of_forall (by simp)), integral_colength_le x y, ← ht_nonneg (Bdl.sup x y)]
    exact le_of_eq (by ring)
  filter_upwards [ae_le_excTo x y] with v l q k
  have u := k.pos; have := k.order_pos; have := log_prime_pos q
  specialize l (δ * Q.unit (q, v)) (by positivity)
  rw [Q.excTo_eq_reductionRankModulo (q, v)] at l
  rw [div_div, div_div, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left k.le_unit (mul_nonneg p.le (Q.loss_nonneg (q, v) δ X Y))
  unfold loss at this ⊢; linarith

end InWindow
end RankTwoForms.Square.Mirror
