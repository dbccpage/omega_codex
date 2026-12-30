import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Notation
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.LipschitzAverages
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window primesIn weight_pos)
open scoped ENNReal
variable {L : Lin} [World L] {Z : Flow} {f g : Z → ℝ} {m m' : Z → L.SubspaceFlag} {B ξ a b : ℝ}

theorem band_measurableSet (Z : Flow) (ξ) : MeasurableSet (unitBand Z ξ) := Z.measurable_pos measurableSet_Ico
@[simp] theorem volume_band_eq_one (Z : Flow) (ξ) : volume (unitBand Z ξ) = 1 := by simp [unitBand, Z.volume_preimage_pos]
instance : IsProbabilityMeasure (volume.restrict (unitBand Z ξ)) := ⟨by simp⟩

theorem tendsto_zero_of_band_mean (n : ∀ z, 0 ≤ f z) (i : ∀ ξ, IntegrableOn f (unitBand Z ξ)) (t : Tendsto (fun ξ => ∫ z in unitBand Z ξ, f z) atTop (𝓝 0))
    (c : ∀ ε > 0, ∃ δ > 0, ∀ᶠ z in comap Z.pos atTop, ∀ z', dist z z' ≤ δ → f z ≤ f z' + ε) : Tendsto f (comap Z.pos atTop) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun z => l.trans_le (n z), fun ε p => ?_⟩
  obtain ⟨δ, q, c⟩ := c _ (half_pos p)
  have v : 0 < volume.real (Metric.ball (1 : Z) (min δ 2⁻¹)) := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by positivity)).ne' measure_ball_lt_top.ne
  filter_upwards [c, (t.comp (tendsto_atTop_add_const_right _ (-2⁻¹) tendsto_comap)).eventually_lt_const (mul_pos (half_pos p) v)] with z c l
  have s : Metric.ball z (min δ 2⁻¹) ⊆ unitBand Z (Z.pos z + -2⁻¹) := fun x h => by
    have := abs_lt.1 ((Z.abs_pos_sub_le x z).trans_lt (lt_min_iff.1 h).2)
    constructor <;> linarith
  have e : volume (Metric.ball z (min δ 2⁻¹)) = volume (Metric.ball (1 : Z) (min δ 2⁻¹)) := by
    rw [← measure_preimage_mul _ z, Metric.preimage_mul_left_ball, inv_mul_cancel]
  have := ((setIntegral_ge_of_const_le_real (c := f z - ε / 2) measurableSet_ball measure_ball_lt_top.ne
    (fun x h => sub_le_iff_le_add.2 (c x (lt_min_iff.1 (Metric.mem_ball'.1 h)).1.le)) ((i _).mono_set s)).trans
      (setIntegral_mono_set (i _) (.of_forall n) s.eventuallyLE)).trans_lt l
  rw [measureReal_def, e, ← measureReal_def] at this; nlinarith

private theorem support₂ {P Q R : Z → Prop} (h : ∃ ξ, ∀ ζ, ¬P ζ → |Z.pos ζ| ≤ ξ) (k : ∃ ξ, ∀ ζ, ¬Q ζ → |Z.pos ζ| ≤ ξ)
    (l : ∀ ζ, P ζ → Q ζ → R ζ := by simp +contextual) : ∃ ξ, ∀ ζ, ¬R ζ → |Z.pos ζ| ≤ ξ :=
  let ⟨a, h⟩ := h; let ⟨b, k⟩ := k; ⟨max a b, by grind⟩

namespace Confined

theorem of_zero (h : Confined f) (k : BddReal g) (l : ∀ ζ, f ζ = 0 → g ζ = 0) : Confined g := ⟨k, support₂ h.2 h.2 fun ζ _ => l ζ⟩

@[fun_prop] theorem zero : Confined fun _ : Z => 0 := ⟨.const 0, by simp⟩
@[fun_prop] theorem add (h : Confined f) (k : Confined g) : Confined fun ζ => f ζ + g ζ := ⟨h.1.add k.1, support₂ h.2 k.2⟩
@[fun_prop] theorem sub (h : Confined f) (k : Confined g) : Confined fun ζ => f ζ - g ζ := ⟨h.1.sub k.1, support₂ h.2 k.2⟩
@[fun_prop] theorem mul (h : Confined f) (k : BddReal g) : Confined fun ζ => f ζ * g ζ := ⟨h.1.mul k, support₂ h.2 h.2⟩
@[fun_prop] theorem mul_left (h : Confined f) (k : BddReal g) : Confined fun ζ => g ζ * f ζ := ⟨k.mul h.1, support₂ h.2 h.2⟩
@[fun_prop] protected theorem abs (h : Confined f) : Confined fun ζ => |f ζ| := ⟨h.1.abs, support₂ h.2 h.2⟩
theorem indicator {U : Set Z} (h : Confined f) (u : MeasurableSet U) : Confined (U.indicator f) := ⟨h.1.indicator u, support₂ h.2 h.2⟩

theorem hasCompactSupport (h : Confined f) : HasCompactSupport f :=
  h.2.elim fun ξ l => .of_support_subset_isCompact (Z.isCompact_setOf_pos_mem_Icc (-ξ) ξ) fun ζ n => abs_le.1 (l ζ n)

theorem integrable_volume (h : Confined f) : Integrable f :=
  have := isFiniteMeasure_restrict.2 (h.hasCompactSupport.measure_ne_top (μ := volume))
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 h.1.integrable

theorem of_continuous (c : Continuous f) (h : HasCompactSupport f) : Confined f := ⟨⟨c.measurable, h.exists_bound_of_continuous c⟩,
  (h.exists_bound_of_continuousOn Z.continuous_pos.continuousOn).imp fun _ l ζ n => l ζ (subset_tsupport f n)⟩

end Confined

@[fun_prop] theorem Confined.marked (h : Confined f) (k : BddFlags m) : Marked fun ζ => f ζ • m ζ := ⟨k.smul h.1, support₂ h.2 h.2⟩

theorem IsNarrow.confined {ℓ} {δ : Z → Controls ℓ → UnitAddCircle} (h : IsNarrow f δ) : Confined f :=
  h.bounded.elim fun B b => ⟨⟨h.measurable_strength, B, fun ζ => (abs_of_nonneg (h.nonneg ζ)).trans_le (b ζ).1⟩, B, fun ζ => (b ζ).2⟩

theorem Averages.sq_norm_le {y : L.SubspaceFlag} (h : y.MomentLE B) : ‖y‖ ^ 2 ≤ max B 0 + 1 := by
  have : IsProbabilityMeasure y.law := isProbabilityMeasure_iff_real.2 (by simp)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← d2_zero, ← cost_diffMean_sq, cost_differenceMean_zero _ (by fun_prop), ENNReal.ofReal_add (by simp) (by simp)]
  refine (lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (show x ^ 2 ≤ x ^ 4 + 1 by nlinarith [sq_nonneg (x ^ 2 - 1)])).trans ENNReal.ofReal_add_le).trans ?_
  rw [lintegral_add_right _ measurable_const]; exact add_le_add (le_trans h (by simp)) (by simp)

theorem IsMarking.marked (h : IsMarking B ξ m) : Marked m :=
  ⟨⟨h.measurable, _, fun ζ => le_sqrt_of_sq_le (Averages.sq_norm_le (h.moment ζ))⟩, ξ, fun _ => h.support⟩

namespace Marked

theorem confined (h : Marked m) (k : BddReal g) (l : ∀ ζ, m ζ = 0 → g ζ = 0) : Confined g := ⟨k, support₂ h.2 h.2 fun ζ _ => l ζ⟩

theorem map {F : L.SubspaceFlag → L.SubspaceFlag} (h : Marked m) (l : ∀ y z, d2 (F y) (F z) ≤ d2 y z) (e : F 0 = 0) : Marked fun ζ => F (m ζ) :=
  ⟨.of_le (h.measurable.map l) (fun ζ => by simpa [e] using l (m ζ) 0) h.1.norm, support₂ h.2 h.2 (by simp +contextual [e])⟩

@[fun_prop] theorem zero : Marked fun _ : Z => (0 : L.SubspaceFlag) := ⟨.const 0, by simp⟩
@[fun_prop] theorem add (h : Marked m) (k : Marked m') : Marked fun ζ => m ζ + m' ζ := ⟨h.1.add k.1, support₂ h.2 k.2⟩
@[fun_prop] theorem smul (h : Marked m) (k : BddReal f) : Marked fun ζ => f ζ • m ζ := ⟨h.1.smul k, support₂ h.2 h.2⟩
@[fun_prop] theorem aut (h : Marked m) (τ : Aut L) : Marked fun ζ => τ • m ζ := ⟨h.1.aut τ, support₂ h.2 h.2⟩
theorem indicator {U : Set Z} (h : Marked m) (u : MeasurableSet U) : Marked (U.indicator m) := ⟨h.1.indicator u, support₂ h.2 h.2⟩

theorem translate (h : Marked m) (u : Z) : Marked fun ζ => m (ζ * u) :=
  ⟨h.1.comp (by fun_prop), h.2.elim fun ξ l => ⟨ξ + |Z.pos u|, fun ζ n => by have := l _ n; rw [Z.pos_mul] at this; grind⟩⟩

@[fun_prop] theorem norm (h : Marked m) : Confined fun ζ => ‖m ζ‖ := ⟨h.1.norm, support₂ h.2 h.2⟩
@[fun_prop] theorem mean (h : Marked m) : Confined fun ζ => (m ζ).mean := ⟨h.1.mean, support₂ h.2 h.2⟩
@[fun_prop] protected theorem d2 (h : Marked m) (k : Marked m') : Confined fun ζ => d2 (m ζ) (m' ζ) := ⟨h.1.d2 k.1, support₂ h.2 k.2⟩
@[fun_prop] protected theorem dist (h : Marked m) (k : Marked m') : Confined fun ζ => dist (m ζ) (m' ζ) := ⟨h.1.dist k.1, support₂ h.2 k.2⟩
@[fun_prop] protected theorem pair (h : Marked m) (k : BddFlags m') : Confined fun ζ => pair (m ζ) (m' ζ) := ⟨h.1.pair k, support₂ h.2 h.2⟩

end Marked

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {α : Type*} [MeasurableSpace α]

@[fun_prop] theorem measurable_primeCast {p : α → Nat.Primes} (h : Measurable p) : Measurable fun x => ((p x : ℕ) : ℝ) :=
  (Measurable.of_discrete (f := fun p : Nat.Primes => ((p : ℕ) : ℝ))).comp h

@[fun_prop] theorem measurable_ord_comp {p : α → Nat.Primes} {v : α → L.Place} (h : Measurable p) (k : Measurable v) : Measurable fun x => D.ord (p x) (v x) :=
  (measurable_from_prod_countable_right (f := fun ω : PrimePlace L => D.ord ω.1 ω.2) fun p => Places.measurable_order (D.div p)).comp (h.prodMk k)

@[fun_prop] theorem measurable_thick_comp {h ξ : α → ℝ} {ω : α → PrimePlace L} (a : Measurable h) (b : Measurable ξ) (c : Measurable ω) :
    Measurable fun x => D.thick (h x) (ξ x) (ω x) := ((a.mul (measurable_primeCast c.fst).log).mul b.exp).mul (measurable_ord_comp c.fst c.snd)

theorem measurableSet_prime (P : Nat.Primes → Prop) : MeasurableSet {ω : PrimePlace L | P ω.1} := measurable_fst (MeasurableSet.of_discrete (s := {p | P p}))

theorem lintegral_weights (f : PrimePlace L → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂weights D = ∑' p : Nat.Primes, .ofReal (log p / p) * ∫⁻ v, f (p, v) ∂placesOver D p := by
  simp [weights, (measurableEmbedding_prodMk_left _).lintegral_map]

theorem weights_apply (S) : weights D S = ∑' p : Nat.Primes, .ofReal (log p / p) * placesOver D p {v | (p, v) ∈ S} := by
  simp [weights, Measure.sum_apply_of_countable, (measurableEmbedding_prodMk_left _).map_apply, preimage]

theorem ae_weights {P : PrimePlace L → Prop} : (∀ᵐ ω ∂weights D, P ω) ↔ ∀ p, ∀ᵐ v ∂placesOver D p, P (p, v) := by
  simp [ae_iff, weights_apply, (weight_pos _).not_ge]

theorem window_eq_restrict (D : PrimeDivisors L Nat.Primes) (ι P) : window D ι P = (weights D).restrict {ω | log ω.1 ∈ Ico P (P + ι)} := by
  ext S s
  rw [Measure.restrict_apply s, weights_apply, Integers.window_apply, tsum_eq_sum (s := primesIn ι P) fun p h => by
    simp [-mem_Ico, Integers.mem_primesIn.not.1 h]]
  exact Finset.sum_congr rfl fun p h => by simp [-mem_Ico, Integers.mem_primesIn.1 h]

theorem window_eq_loads (D : PrimeDivisors L Nat.Primes) (ι P) : window D ι P = loads D (Marks.weights ι P) := by
  ext S
  rw [Integers.window_apply, loads, Marks.support_weights, Measure.finsetSum_apply]
  exact Finset.sum_congr rfl fun p h => by rw [Marks.weights_of_mem h, Measure.smul_apply, (measurableEmbedding_prodMk_left _).map_apply]; rfl

theorem weights_Ico (a b : ℝ) : weights D {ω | log ω.1 ∈ Ico a b} = window D (b - a) a univ := by simp [window_eq_restrict]

theorem window_one_le (D : PrimeDivisors L Nat.Primes) (P) : window D 1 P univ ≤ 4 := by
  grw [PrimeWeights.window_univ, ENNReal.ofReal_le_ofNat, Integers.sum_primesIn_le, show log 4 = log (2 ^ 2) by norm_num, log_pow, log_two_lt_d9, exp_one_lt_d9]
  norm_num

theorem weights_Icc_le (a b : ℝ) : weights D {ω | log ω.1 ∈ Icc a b} ≤ .ofReal (4 * (b - a) + 4) := by
  obtain l | l := lt_or_ge b a
  · simp [-mem_Icc, l]
  refine (measure_mono (t := ⋃ n ∈ Finset.range (⌊b - a⌋₊ + 1), {ω : PrimePlace L | log ω.1 ∈ Ico (a + n) (a + n + 1)}) fun ω h =>
    mem_biUnion (x := ⌊log ω.1 - a⌋₊) (Finset.mem_range_succ_iff.2 (by gcongr; exact h.2))
      ⟨by linarith [Nat.floor_le (sub_nonneg.2 h.1)], by linarith [Nat.lt_floor_add_one (log ω.1 - a)]⟩).trans ?_
  grw [measure_biUnion_finset_le, Finset.sum_le_card_nsmul _ _ 4 fun n _ => by rw [weights_Ico, add_sub_cancel_left]; exact window_one_le ..]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_nsmul]
  exact ENNReal.ofReal_le_ofReal (by simp; linarith [Nat.floor_le (sub_nonneg.2 l)])

theorem weights_ne_top {S : Set (PrimePlace L)} (h : ∀ ω ∈ S, log ω.1 ≤ b) : weights D S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono fun ω m => by exact ⟨(Integers.log_prime_pos _).le, h ω m⟩).trans (weights_Icc_le 0 b))

instance : SigmaFinite (weights D) := Measure.FiniteSpanningSetsIn.sigmaFinite (C := univ) ⟨fun n => {ω | log ω.1 ≤ n}, fun _ => trivial,
  fun _ => (weights_ne_top fun _ => id).lt_top, iUnion_eq_univ_iff.2 fun ω => exists_nat_ge (log ω.1)⟩

instance : IsFiniteMeasure ((weights D).restrict {ω | |log ω.1 - a| ≤ b}) :=
  isFiniteMeasure_restrict.2 (weights_ne_top fun _ h => sub_le_iff_le_add.1 (le_of_abs_le h))

theorem weights_interval (D : PrimeDivisors L Nat.Primes) : ∃ C > 0, ∀ a b S, a ≤ b → Ioo a b ⊆ S → S ⊆ Icc a b →
    |(weights D).real {ω | log ω.1 ∈ S} - (b - a)| ≤ C * exp (-a / 4) := by
  refine (PrimeWeights.window_real D).imp fun C ⟨p, h⟩ => ⟨p, fun a b S l i j => ?_⟩
  have c : Continuous fun ε => ε + C * exp (-a / 4) := by fun_prop
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (c.tendsto' 0 _ (zero_add _))) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_)
  have k (a b) (l : a ≤ b) : |(weights D).real {ω | log ω.1 ∈ Ico a b} - (b - a)| ≤ C * exp (-a / 4) := by
    rw [measureReal_def, weights_Ico]; exact h _ (sub_nonneg.2 l) a
  have up : (weights D).real {ω | log ω.1 ∈ S} ≤ (weights D).real {ω | log ω.1 ∈ Ico a (b + ε)} :=
    measureReal_mono (fun _ m => ⟨(j m).1, by linarith [(j m).2]⟩) (weights_ne_top fun _ m => m.2.le)
  refine abs_le.2 ⟨?_, by linarith [le_of_abs_le (k a (b + ε) (by linarith))]⟩
  obtain s | s := le_total b (a + ε)
  · linarith [measureReal_nonneg (μ := weights D) (s := {ω | log ω.1 ∈ S}), mul_pos p (exp_pos (-a / 4))]
  have down : (weights D).real {ω | log ω.1 ∈ Ico (a + ε) b} ≤ (weights D).real {ω | log ω.1 ∈ S} :=
    measureReal_mono (fun _ m => i ⟨by linarith [m.1], m.2⟩) (weights_ne_top fun _ m => (j m).2)
  linarith [neg_le_of_abs_le (k _ _ s), show C * exp (-(a + ε) / 4) ≤ C * exp (-a / 4) by gcongr; linarith]

namespace Frobenius
variable (T : Frobenius D Z) (z : Z)

@[fun_prop] theorem measurable_θ_comp {ω : α → PrimePlace L} (h : Measurable ω) : Measurable fun x => T.θ (ω x) := T.measurable_θ.comp h

theorem pos_θ_mul_inv (ω) : Z.pos (T.θ ω * z⁻¹) = log ω.1 - Z.pos z := by simp [T.pos_θ, sub_eq_add_neg]

theorem integrable_of_zero {F : PrimePlace L → ℝ} (h : Confined f) (k : BddReal F) (e : ∀ ω, f (T.θ ω * z⁻¹) = 0 → F ω = 0) : Integrable F (weights D) :=
  h.2.elim fun ξ l => (integrableOn_iff_integrable_of_support_subset (s := {ω : PrimePlace L | |log ω.1 - Z.pos z| ≤ ξ}) fun ω n => by
    simpa only [pos_θ_mul_inv] using! l _ (mt (e ω) n)).1 k.integrable

theorem integrable_total (h : Confined f) (z : Z) : Integrable (fun ω => f (T.θ ω * z⁻¹)) (weights D) :=
  T.integrable_of_zero z h (h.1.comp (by fun_prop)) fun _ => id

theorem integrable_resp (h : Marked m) (z : Z) (y : L.SubspaceFlag) {a : PrimePlace L → ℝ} (k : Measurable a := by fun_prop) :
    Integrable (fun ω => response ω.2 (a ω) (m (T.θ ω * z⁻¹)) y) (weights D) :=
  T.integrable_of_zero z h.norm (by fun_prop) (by simp +contextual)

theorem total_nonneg (n : ∀ ζ, 0 ≤ f ζ) (z) : 0 ≤ T.total f z := integral_nonneg fun _ => n _
@[simp] theorem total_zero : T.total (fun _ => 0) z = 0 := integral_zero ..
theorem total_const_mul (c : ℝ) : T.total (fun ζ => c * f ζ) z = c * T.total f z := integral_const_mul ..
theorem total_mul_const (c : ℝ) : T.total (fun ζ => f ζ * c) z = T.total f z * c := integral_mul_const ..
theorem abs_total_le : |T.total f z| ≤ T.total (|f ·|) z := abs_integral_le_integral_abs

theorem total_add (h : Confined f) (k : Confined g) (z) : T.total (fun ζ => f ζ + g ζ) z = T.total f z + T.total g z :=
  integral_add (T.integrable_total h z) (T.integrable_total k z)

theorem total_sub (h : Confined f) (k : Confined g) (z) : T.total (fun ζ => f ζ - g ζ) z = T.total f z - T.total g z :=
  integral_sub (T.integrable_total h z) (T.integrable_total k z)

theorem total_mono (h : Confined f) (k : Confined g) (l : ∀ ζ, f ζ ≤ g ζ) (z) : T.total f z ≤ T.total g z :=
  integral_mono (T.integrable_total h z) (T.integrable_total k z) fun _ => l _

theorem total_le_weights (l : ∀ ζ, |f ζ| ≤ B) (s : ∀ ζ, f ζ ≠ 0 → Z.pos ζ ∈ Icc a b) (z) :
    T.total f z ≤ B * (weights D).real {ω | log ω.1 ∈ Icc (Z.pos z + a) (Z.pos z + b)} := by
  rw [total, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ω : PrimePlace L | log ω.1 ∈ Icc (Z.pos z + a) (Z.pos z + b)})
    fun ω => not_imp_comm.1 fun n => by have := s _ n; rw [pos_θ_mul_inv] at this; grind]
  exact le_of_abs_le (norm_setIntegral_le_of_norm_le_const (E := ℝ) (weights_ne_top fun _ h => h.2).lt_top fun _ _ => l _)

theorem total_le (l : ∀ ζ, |f ζ| ≤ B) (p : 0 ≤ ξ) (s : ∀ ζ, f ζ ≠ 0 → |Z.pos ζ| ≤ ξ) (z) : T.total f z ≤ B * (8 * ξ + 4) :=
  (T.total_le_weights l (fun ζ n => abs_le.1 (s ζ n)) z).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ((weights_Icc_le ..).trans_eq (by ring_nf))) ((abs_nonneg _).trans (l 1)))

@[fun_prop] theorem bddReal_total {z : α → Z} (h : Confined f) (k : Measurable z) : BddReal fun x => T.total f (z x) := by
  obtain ⟨⟨m, B, b⟩, ξ, s⟩ := h
  exact ⟨(show Measurable fun x : α × PrimePlace L => f (T.θ x.2 * (z x.1)⁻¹) by fun_prop).stronglyMeasurable.integral_prod_right'.measurable, _,
    fun _ => (T.abs_total_le _).trans (T.total_le (B := B) (by simpa) (abs_nonneg ξ) (fun ζ n => (s ζ (abs_ne_zero.1 n)).trans (le_abs_self ξ)) _)⟩

theorem lintegral_band_eq_lintegral_mul_window {f : Z → ℝ≥0∞} (h : Measurable f) (ξ) :
    ∫⁻ z in unitBand Z ξ, ∫⁻ ω, f (T.θ ω * z⁻¹) ∂weights D = ∫⁻ ζ, f ζ * window D 1 (ξ + Z.pos ζ) univ := by
  let S := {x : PrimePlace L × Z | log x.1.1 - Z.pos x.2 ∈ Ico ξ (ξ + 1)}
  have s : MeasurableSet S := measurableSet_Ico.preimage (by fun_prop)
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine Eq.trans (lintegral_congr fun ω => ?_) ((lintegral_lintegral_swap (μ := weights D) (f := fun ω ζ => S.indicator (f ·.2) (ω, ζ))
    ((h.comp measurable_snd).indicator s).aemeasurable).trans (lintegral_congr fun ζ => ?_))
  · rw [← lintegral_mul_left_eq_self (μ := volume) _ (T.θ ω), ← lintegral_inv_eq_self (μ := volume), ← lintegral_indicator (band_measurableSet ..)]
    exact lintegral_congr fun z => by simp [indicator, S, unitBand, T.pos_θ]
  · rw [window_eq_restrict, Measure.restrict_apply_univ, ← lintegral_indicator_const (measurableSet_prime (log · ∈ _))]
    exact lintegral_congr fun ω => by simp only [indicator, S]; grind

theorem mean_total_le (i : Integrable f) (m : Measurable f) (n : ∀ ζ, 0 ≤ f ζ) (ξ) : ∫ z in unitBand Z ξ, T.total f z ≤ 4 * ∫ ζ, f ζ := by
  have : 0 ≤ ∫ ζ, f ζ := integral_nonneg n
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm, ENNReal.ofReal_mul this, ofReal_integral_eq_lintegral_ofReal i (.of_forall n),
    ← lintegral_mul_const _ m.ennreal_ofReal]
  refine (ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _).trans ?_))
  exact (T.lintegral_band_eq_lintegral_mul_window m.enorm ξ).trans_le (lintegral_mono fun ζ => by grw [window_one_le, enorm_of_nonneg (n ζ), ENNReal.ofReal_ofNat])

theorem avg_translate (m : Z → L.SubspaceFlag) (u : Z) (t z) : T.avg (fun ζ => m (ζ * u)) t z = T.avg m (t - Z.pos u) (u⁻¹ * z) := by
  simp only [avg, mul_inv_rev, inv_inv, mul_assoc, Z.pos_mul, Z.pos_inv]; congr 2; ring

end GaussianFoundations.SlidingFunctions.Frobenius
