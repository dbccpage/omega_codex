import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.PlaceWeights
import Gln.GaussianModel.RankTwo.BaseField.Covers.Periods

namespace RankTwoForms.Arithmetic.Stepanov
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers Maass Square Filter Topology MeasureTheory Real Set
open scoped ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] {c σ : ℝ} {ε : ℝ≥0∞}

structure HasBoundedDensityAt (c σ : ℝ) (x : PrimePlace L) : Prop where
  mem : x.1 ∈ primesIn 2 (σ - 2)
  regular : Motives.RegularPlace x.2
  pos : 0 < Q.unit x
  le : c * (log x.1 * order (Θ.primes.div x.1) x.2) ≤ Q.unit x

theorem window_single_le (D : PrimeDivisors L RayPrime) (ℓ t σ) : window D ℓ t {x | log x.1 = σ} ≤ fldDeg * .ofReal (σ / exp σ) := by
  classical
  have one : {p ∈ primesIn ℓ t | log (p : RayPrime) = σ}.card ≤ fldDeg := by
    obtain e | ⟨q, b⟩ := {p ∈ primesIn ℓ t | log (p : RayPrime) = σ}.eq_empty_or_nonempty
    · simp [e]
    exact RayPrime.card_over_le _ q.rat fun p a =>
      Subtype.ext (Nat.cast_injective (log_injOn_pos (prime_pos p) (prime_pos q) ((Finset.mem_filter.1 a).2.trans (Finset.mem_filter.1 b).2.symm)))
  rw [window_apply, ← Finset.sum_filter_of_ne (p := fun p : RayPrime => log p = σ) fun p _ => not_imp_comm.1 fun n => by simp [n]]
  grw [Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (σ / exp σ)) fun p m => ?_, nsmul_eq_mul, one]
  grw [← (Finset.mem_filter.1 m).2, exp_log (prime_pos p), prob_le_one, mul_one]

theorem exists_window_not_hasBoundedDensityAt_le (ℓ) (e : 0 < ε) : ∃ c > 0, ∀ᶠ σ in atTop, ∀ t, window Θ.primes ℓ t {x | σ - log x.1 ∈ Icc 0 2 ∧ ¬HasBoundedDensityAt Q c σ x} ≤ ε := by
  have half := ENNReal.half_pos e.ne'
  obtain ⟨c, pos, h⟩ := Crossings.comparable (Q := Q) (ε / 2 / .ofReal (fldDeg * log 4 * exp ℓ)) (ENNReal.div_pos half.ne' ENNReal.ofReal_ne_top)
  have small : Tendsto (fun σ => fldDeg * ENNReal.ofReal (σ / exp σ)) atTop (𝓝 0) := by
    simpa [exp_neg, div_eq_mul_inv] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)) (.inr (ENNReal.natCast_ne_top fldDeg))
  refine ⟨c, pos, ?_⟩
  filter_upwards [(map_sub_atTop_eq (2 : ℝ)).le (eventually_primesIn h 2), small.eventually_le_const half] with σ h s t
  grw [measure_mono (t := {x | log x.1 = σ} ∪ {x | x.1 ∈ primesIn 2 (σ - 2) ∧ ¬HasBoundedDensityAt Q c σ x}) (by simp only [mem_primesIn]; grind),
    measure_union_le, window_single_le, s, window_le (c := ε / 2 / .ofReal (fldDeg * log 4 * exp ℓ)), ENNReal.mul_div_le, ENNReal.add_halves]
  intro p _
  by_cases m : p ∈ primesIn 2 (σ - 2)
  · refine le_trans (measure_mono_ae ?_) (h p m)
    filter_upwards [Remote.ae_regular Θ.primes p] with v ⟨r, o⟩ n k
    have q := mul_pos (log_prime_pos p) o
    have l := (le_div_iff₀ q).1 k.1
    exact n.2 ⟨m, r, (mul_pos pos q).trans_le l, l⟩
  · simp [-mem_primesIn, m]

theorem withDensity_le {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {S : Set X} (a : Measurable f) (b : Measurable g) (n : 0 ≤ c)
    (s : S ⊆ {x | c * f x ≤ g x}) : .ofReal c * μ.withDensity (fun x => .ofReal (f x)) S ≤ μ.withDensity (fun x => .ofReal (g x)) S := by
  have m := measurableSet_le (a.const_mul c) b
  rw [← smul_eq_mul, ← Measure.smul_apply, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← Measure.restrict_eq_self _ s, restrict_withDensity m,
    ← withDensity_indicator m]
  exact withDensity_mono (.of_forall (indicator_le fun _ l => (ENNReal.ofReal_mul n).ge.trans (ENNReal.ofReal_le_ofReal l))) S

variable {Q} in
theorem le_weights {S : Set (PrimePlace L)} (ℓ t) (n : 0 ≤ c) (f : ∀ x ∈ S, HasBoundedDensityAt Q c σ x) : .ofReal (c / 2) * window Θ.primes ℓ t S ≤ weights Q σ S := by
  rw [window_apply, Finset.mul_sum, weights, Measure.coe_finsetSum, Finset.sum_apply]
  refine le_trans (Finset.sum_le_sum_of_ne_zero (t := primesIn 2 (σ - 2)) fun p _ z => ?_) (Finset.sum_le_sum fun p _ => ?_)
  · obtain ⟨v, m⟩ := nonempty_of_measure_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul z))
    exact (f (p, v) m).mem
  have := weight_pos p
  rw [(measurableEmbedding_prodMk_left _).map_apply, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), placesOver]
  refine withDensity_le (measurable_order _) ((Crossings.measurable_unit (Q := Q) p).div_const _) (by positivity) fun v m => ?_
  exact le_of_eq_of_le (by ring) (div_le_div_of_nonneg_right (f (p, v) m).le (by positivity))

theorem window_le_liouville_bound {H a η : ℝ} {f : L.Place → ℝ → ℝ} (k : Motives.HasTotalLengthLeCost H f) (pos : 0 < c) (p : 0 < a) (e : 0 < η) (ℓ t) :
    window Θ.primes ℓ t {x | HasBoundedDensityAt Q c σ x ∧ ¬f x.2 (a * Q.unit x) ≤ η} ≤ .ofReal (H / (a * η * c * exp (σ - 2))) := by
  obtain ⟨δ, i, z, b, h⟩ := k
  obtain ⟨g, m, eq⟩ := i.aemeasurable
  let ν : Measure L.Place := volume.withDensity fun v => .ofReal (g v / (a * η * c * exp (σ - 2)))
  rw [window_apply]
  refine (Finset.sum_le_sum (g := fun q => ν {v | 0 < Q.unit (q, v)}) fun q _ => ?_).trans ?_
  · refine le_trans ?_ ((withDensity_le (measurable_order (Θ.primes.div q)) (m.div_const _) (weight_pos q).le inter_subset_left).trans (measure_mono inter_subset_right))
    refine mul_le_mul' le_rfl (measure_mono_ae (μ := placesOver Θ.primes q) ((placesOver_ac Θ.primes q).ae_le ?_))
    filter_upwards [h, eq] with v h eq ⟨x, l⟩
    refine ⟨?_, x.pos⟩
    have := log_prime_pos q; have := order_nonneg (Θ.primes.div q) v; have := x.pos; have := prime_pos q
    grw [mem_ofPred, ← eq, ← h x.regular _ (mul_pos p x.pos), ← (not_le.1 l).le, ← x.le]
    rw [le_div_iff₀ (by positivity)]
    grw [(mem_primesIn.1 x.mem).1, exp_log ‹_›]; field_simp; rfl
  · rw [← measure_biUnion_finset (f := fun q => {v | 0 < Q.unit (q, v)}) (fun p _ q _ e => disjoint_left.2 fun v a b => e (Crossings.prime_eq (Q := Q) a b))
      fun p _ => measurableSet_lt measurable_const (Crossings.measurable_unit p)]
    grw [measure_mono (subset_univ _), withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal ((i.congr eq).div_const _),
      integral_div, ← integral_congr_ae eq, b]
    filter_upwards [z, eq] with v z eq using div_nonneg (eq ▸ z) (by positivity)

theorem exists_share (ℓ) (e : 0 < ε) : ∃ a > 0, ∀ᶠ σ in atTop, ∀ t (S : Set (PrimePlace L)),
    ε ≤ window Θ.primes ℓ t {x ∈ S | σ - log x.1 ∈ Icc 0 2} → a ≤ (weights Q σ).real S := by
  obtain ⟨r, -, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 e
  rw [ENNReal.ofReal_pos] at p
  obtain ⟨c, pos, h⟩ := exists_window_not_hasBoundedDensityAt_le Q ℓ (ENNReal.ofReal_pos.2 (half_pos p))
  refine ⟨c / 2 * (r / 2), by positivity, h.mono fun σ h t S k => (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 ?_⟩
  grw [← measure_mono (sep_subset S (HasBoundedDensityAt Q c σ)), ← le_weights ℓ t pos.le fun _ m => m.2, ENNReal.ofReal_mul (by positivity)]
  gcongr
  refine ENNReal.le_of_add_le_add_right (a := .ofReal (r / 2)) ENNReal.ofReal_ne_top ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  grw [← h t, ← measure_union_le, l, k]
  exact measure_mono (by grind)

end RankTwoForms.Arithmetic.Stepanov
