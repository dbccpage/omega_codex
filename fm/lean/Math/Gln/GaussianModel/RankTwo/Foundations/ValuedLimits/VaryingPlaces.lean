import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Foundations.Mean
import Gln.GaussianModel.Foundations.Graphs.Excess
import Gln.GaussianModel.Foundations.Motives.Reductions.TypicalPlaces

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Sheaf Lin.Sub Filter Topology MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {α : Type*} (f : Mat ι κ)

theorem excTo_eq_testAt (V : L.Div) (v) {θ} (p : 0 ≤ θ) (X Y : L.Sub ι) :
    Graphs.excessUpToDepth X Y v (ord V v * θ) = ord V v * θ * (testAt V v).exc θ X Y := by
  have q := mul_nonneg (ord_place_nonneg V v) p
  induction X using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h X x
  induction Y using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h Y y
  rw [Graphs.excTo_eq x y v q, testAt_excess_eq_sheafTest_sub_rk _ _ _ x y, ← mul_sheafTest q]; ring

theorem continuousAt_testAt_place {V : L.Div} {v θ} (o : 0 < ord V v) (p : 0 < θ) (X : L.Sub ι) : ContinuousAt (fun v => testAt V v θ f X) v := by
  have c : ContinuousAt (ord V · * θ) v := .mul ((ENNReal.continuousAt_toReal (ENNReal.toReal_pos_iff.1 o).2.ne).comp (by fun_prop)) (by fun_prop)
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u m => ?_
  obtain ⟨ε, e, m⟩ := Metric.mem_uniformity_dist.1 m
  obtain ⟨B, b : Bdl B, d⟩ := Degrees.dense.exists_dist_lt X e
  refine ⟨_, univ_mem, fun v => testAt V v θ f B, ?_, fun w _ => m ((abs_testAt_sub_le ..).trans_lt d)⟩
  refine (((continuous_lenTo_place ((sheaf B).map f) continuous_fst continuous_snd).continuousAt.comp (continuousAt_id.prodMk c)).div c
    (by positivity)).congr ((c.eventually_const_lt (mul_pos o p)).mono fun w q => ?_)
  simp only [Pi.div_apply, Function.comp, id, ← mul_sheafTest q.le, mul_div_cancel_left₀ _ q.ne', testAt_eq_sheafTest _ _ _ _ b]

section
variable (V : α → L.Div) (v : α → L.Place) (θ : α → ℝ) (X Y : α → L.Sub ι)

@[fun_prop] theorem bdd_testAt (f : α → Mat ι κ) : Bdd fun z => testAt (V z) (v z) (θ z) (f z) (X z) := ⟨Nat.card κ, by simp⟩
@[fun_prop] theorem bdd_testAt_dist : Bdd fun z => (testAt (V z) (v z)).dist (θ z) (X z) (Y z) := ⟨Nat.card ι, by simp [abs_of_nonneg]⟩

@[fun_prop] theorem bdd_testAt_excess : Bdd fun z => (testAt (V z) (v z)).exc (θ z) (X z) (Y z) :=
  .of_mem fun _ => ⟨testAt_excess_nonneg .., (testAt_excess_le_rk ..).trans (rk_le_card _)⟩

end

section
variable [MeasurableSpace α] (V : RayPrime → L.Div) {p : α → RayPrime} {v : α → L.Place} {θ : α → ℝ} {X Y : α → L.Sub ι}

theorem measurable_testAt_prime (x : StronglyMeasurable X) (hp : Measurable p := by fun_prop) (hv : Measurable v := by fun_prop)
    (hθ : Measurable θ := by fun_prop) : Measurable fun z => testAt (V (p z)) (v z) (θ z) f (X z) := by
  refine measurable_of_tendsto_metrizable (fun n => (x.approx n).measurable_bind (fun X z => testAt (V (p z)) (v z) (θ z) f X) fun X => ?_)
    (tendsto_pi_nhds.2 fun z => ((lipschitz_testAt (V (p z)) (v z) (θ z) f).continuous.tendsto _).comp (x.tendsto_approx z))
  have : Measurable fun y : RayPrime × α => testAt (V y.1) (v y.2) (θ y.2) f X :=
    measurable_from_prod_countable_right fun q => by simpa only using measurable_testAt (V q) f X hv hθ
  simpa only [id] using this.fun_comp (hp.prodMk measurable_id)

theorem measurable_testAt_excess_prime (x : StronglyMeasurable X) (y : StronglyMeasurable Y) (hp : Measurable p := by fun_prop)
    (hv : Measurable v := by fun_prop) (hθ : Measurable θ := by fun_prop) : Measurable fun z => (testAt (V (p z)) (v z)).exc (θ z) (X z) (Y z) :=
  have c : Continuous fun P : L.Sub ι × L.Sub ι => P.1.prod P.2 := by fun_prop
  (measurable_testAt_prime _ V (c.comp_stronglyMeasurable (x.prodMk y))).sub (continuous_rk.comp_stronglyMeasurable y).measurable

theorem measurable_testAt_dist_prime (x : StronglyMeasurable X) (y : StronglyMeasurable Y) (hp : Measurable p := by fun_prop)
    (hv : Measurable v := by fun_prop) (hθ : Measurable θ := by fun_prop) : Measurable fun z => (testAt (V (p z)) (v z)).dist (θ z) (X z) (Y z) :=
  (measurable_testAt_excess_prime V x y).add (measurable_testAt_excess_prime V y x)

end

variable (D : PrimeDivisors L RayPrime) {w θ : RayPrime → ℝ} {c ε : ℝ}

def primePlaces (w : RayPrime → ℝ) : Measure (PrimePlace L) := .sum fun p => ENNReal.ofReal (w p) • (placesOver D p).map (Prod.mk p)

theorem primePlaces_apply (w S) : primePlaces D w S = ∑' p, .ofReal (w p) * placesOver D p {v | (p, v) ∈ S} := by
  simp only [primePlaces, Measure.sum_apply_of_countable, Measure.smul_apply, (measurableEmbedding_prodMk_left _).map_apply]; rfl

open Classical in
theorem window_eq_primePlaces (ℓ P) : window D ℓ P = primePlaces D fun p => if p ∈ primesIn ℓ P then Real.log p / p else 0 := by
  ext S; rw [window_apply, primePlaces_apply, tsum_eq_sum (s := primesIn ℓ P) fun p n => by simp only [n]; simp]
  exact Finset.sum_congr rfl fun p m => by simp only [m, ite_true]

theorem ae_primePlaces {P : PrimePlace L → Prop} : (∀ᵐ x ∂primePlaces D w, P x) ↔ ∀ p, 0 < w p → ∀ᵐ v ∂placesOver D p, P (p, v) := by
  simp [ae_iff, primePlaces_apply, or_iff_not_imp_left]

theorem ae_primePlaces_ord_pos : ∀ᵐ x ∂primePlaces D w, 0 < ord (D.div x.1) x.2 := (ae_primePlaces D).2 fun p _ => (placeLaw D p).ae_ord_pos

theorem likely_ord_pos : ∀ᶠ x in likely D, 0 < ord (D.div x.1) x.2 := likely_of_ae (.of_forall fun p => (placeLaw D p).ae_ord_pos)

theorem primePlaces_le {S} (h : ∀ s : Finset RayPrime, (∀ p ∈ s, 0 < w p) → ∑ p ∈ s, w p * (placesOver D p).real {v | (p, v) ∈ S} ≤ c) :
    primePlaces D w S ≤ .ofReal c := by
  rw [primePlaces_apply]
  refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  grw [← h {p ∈ s | 0 < w p} (by simp), Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun p _ => by split_ifs <;> positivity]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with l
  exacts [by simp [ENNReal.ofReal_mul l.le], by simp [not_lt.1 l]]

theorem primePlaces_dist_le {X Y : RayPrime → L.Sub ι} (pos : ∀ p, 0 < w p → 0 < θ p) (e : 0 < ε)
    (h : ∀ s : Finset RayPrime, (∀ p ∈ s, 0 < w p) → ∑ p ∈ s, w p * distAt (θ p • D.div p) (X p) (Y p) ≤ c) :
    primePlaces D w {x | ε ≤ (testAt (D.div x.1) x.2).dist (θ x.1) (X x.1) (Y x.1)} ≤ .ofReal (c / ε) := primePlaces_le D fun s q => by
  grw [← h s q, Finset.sum_div]
  refine Finset.sum_le_sum fun p m => ?_
  simpa only [mul_div_assoc, Set.mem_ofPred_eq] using
    mul_le_mul_of_nonneg_left ((placeLaw D p).measure_le_dist_le (pos p (q p m)) (X p) (Y p) e) (q p m).le

theorem primePlaces_loss_le {X : L.Sub ι} (b : Bdl X) (pos : 0 < c) (h : ∀ p, 0 < w p → w p ≤ c * θ p) (e : 0 < ε) :
    primePlaces D w {x | ε ≤ rk (X.map f) - testAt (D.div x.1) x.2 (θ x.1) f X} ≤ .ofReal (c * ht X / ε) := primePlaces_le D fun s q => by
  grw [← sum_integral_loss_le f D s θ b, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun p m => ?_
  have k := (le_div_iff₀' e).2 (mul_meas_ge_le_integral_of_nonneg (μ := placesOver D p) (f := fun v => rk (X.map f) - testAt (D.div p) v (θ p) f X)
    (.of_forall fun _ => by simp) ((integrable_const _).sub (integrable_testAt ..)) ε)
  rw [← mul_assoc, mul_div_assoc]
  simpa only [Set.mem_ofPred_eq] using mul_le_mul (h p (q p m)) k measureReal_nonneg ((q p m).le.trans (h p (q p m)))

end RankTwoForms
