import Gln.GaussianModel.RankTwo.Lattices.RayClasses
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Filter Topology MeasureTheory Places Set
open scoped ENNReal

namespace RayPrime

@[simps] def rat (p : RayPrime) : Nat.Primes := ⟨p.1, p.2⟩

theorem finite_val_le (n : ℕ) : {p : RayPrime | p.1 ≤ n}.Finite := by
  simpa using (Ideal.finite_setOfPred_absNorm_le n).preimage (f := fun p : RayPrime => p.ideal.asIdeal)
    fun _ _ _ _ h => ideal_injective (IsDedekindDomain.HeightOneSpectrum.ext h)

theorem tendsto_rat : Tendsto rat cofinite cofinite :=
  .cofinite_of_finite_preimage_singleton fun q => (finite_val_le q).subset fun _ h => (congrArg Subtype.val h).le

open NumberField in
theorem card_over_le (s : Finset RayPrime) (q : Nat.Primes) (h : ∀ p ∈ s, p.rat = q) : s.card ≤ fldDeg := by
  have e p (m : p ∈ s) : p.ideal.asIdeal.absNorm = q := p.absNorm_ideal.trans (congrArg Subtype.val (h p m))
  have : ∏ p ∈ s, p.ideal.asIdeal ∣ Ideal.span {algebraMap ℤ (𝓞 Fld) (q : ℕ)} := Finset.prod_dvd_of_coprime
    (fun p _ r _ n => IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne _ _ (ideal_injective.ne n))
    fun p m => Ideal.dvd_span_singleton.2 (by simpa [← e p m] using p.ideal.asIdeal.absNorm_mem)
  have := map_dvd Ideal.absNorm this
  rw [map_prod, Finset.prod_eq_pow_card e, Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow] at this
  exact (Nat.pow_dvd_pow_iff_le_right q.2.one_lt).1 this

end RayPrime

theorem log_prime_pos (p : RayPrime) : 0 < Real.log p := Real.log_pos (mod_cast p.2.one_lt)
theorem prime_pos (p : RayPrime) : (0 : ℝ) < p := mod_cast p.2.pos
theorem weight_pos (p : RayPrime) : 0 < Real.log p / p := div_pos (log_prime_pos p) (prime_pos p)

theorem tendsto_log_prime : Tendsto (fun p : RayPrime => Real.log p) cofinite atTop := GaussianFoundations.Integers.tendsto_log_prime.comp RayPrime.tendsto_rat

def primesIn (ℓ P : ℝ) : Finset RayPrime :=
  Set.Finite.toFinset (s := {p | Real.log p ∈ Ico P (P + ℓ)}) ((eventually_cofinite.1 (tendsto_log_prime.eventually_ge_atTop (P + ℓ))).subset
    fun _ h => h.2.not_ge)

@[simp] theorem mem_primesIn {ℓ P p} : p ∈ primesIn ℓ P ↔ Real.log p ∈ Ico P (P + ℓ) := Set.Finite.mem_toFinset _

theorem eventually_primesIn {Q : RayPrime → Prop} (h : ∀ᶠ p in cofinite, Q p) (ℓ) : ∀ᶠ P in atTop, ∀ p ∈ primesIn ℓ P, Q p := by
  filter_upwards [(eventually_cofinite.1 h).eventually_all.2 fun p _ => eventually_gt_atTop (Real.log p)] with P k p m
  exact by_contra fun n => (k p n).not_ge (mem_primesIn.1 m).1

theorem sum_rat_le {s : Finset RayPrime} {t : Finset Nat.Primes} (m : ∀ p ∈ s, p.rat ∈ t) (f : Nat.Primes → ℝ) (h : ∀ q ∈ t, 0 ≤ f q) :
    ∑ p ∈ s, f p.rat ≤ fldDeg * ∑ q ∈ t, f q := by
  rw [← Finset.sum_fiberwise_of_maps_to' m, Finset.mul_sum]
  refine Finset.sum_le_sum fun q m => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (mod_cast RayPrime.card_over_le _ q (by simp)) (h q m)

theorem sum_primesIn_le (ℓ P : ℝ) : ∑ p ∈ primesIn ℓ P, Real.log p / p ≤ fldDeg * Real.log 4 * Real.exp ℓ := by
  grw [mul_assoc, ← GaussianFoundations.Integers.sum_primesIn_le ℓ P]
  exact sum_rat_le (by simp) (fun q => Real.log q / q) fun q _ => (GaussianFoundations.Integers.weight_pos q).le

variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L RayPrime) (p : RayPrime) (ℓ P : ℝ)

abbrev PrimePlace (L : Lin) [World L] [Sheaves L] [Places L] := RayPrime × L.Place

def placesOver : Measure L.Place := volume.withDensity fun v => .ofReal (order (D.div p) v)

def window : Measure (PrimePlace L) :=
  .sum fun p : {p : RayPrime // Real.log p ∈ Set.Ico P (P + ℓ)} => ENNReal.ofReal (Real.log p.1 / p.1) • (placesOver D p).map (Prod.mk p.1)

def thickenedDistance {ι : Type} [Finite ι] (x : PrimePlace L) (h : ℝ) (X Y : L.Sub ι) : ℝ :=
  locDist x.2 (h * (Real.log x.1 / x.1 * order (D.div x.1) x.2)) X Y

def Most (Q : PrimePlace L → Prop) : Prop := ∀ ℓ, Tendsto (fun P => window D ℓ P {x | ¬Q x}) atTop (𝓝 0)

instance : IsProbabilityMeasure (placesOver D p) := ⟨by
  rw [placesOver, withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_order _) (.of_forall (order_nonneg _)),
    integral_order (D.div_nonneg p), D.divisorDegree_div, ENNReal.ofReal_one]⟩

theorem integral_placesOver (f : L.Place → ℝ) : ∫ v, f v ∂placesOver D p = ∫ v, order (D.div p) v * f v := by
  rw [placesOver, integral_withDensity_eq_integral_toReal_smul (measurable_order _).ennreal_ofReal (by simp)]; simp [order_nonneg]

theorem placesOver_ac : placesOver D p ≪ volume := withDensity_absolutelyContinuous ..

theorem ae_order_pos : ∀ᵐ v ∂placesOver D p, 0 < order (D.div p) v := (ae_withDensity_iff (measurable_order _).ennreal_ofReal).2 (by simp)

instance RayPrime.discreteMeasurable : DiscreteMeasurableSpace RayPrime := ⟨fun _ => trivial⟩
instance RayPrime.countable_primes : Countable RayPrime :=
  countable_univ_iff.1 ((countable_iUnion fun n => (RayPrime.finite_val_le n).countable).mono fun p _ => mem_iUnion.2 ⟨p.1, le_refl p.1⟩)

theorem window_apply (S) : window D ℓ P S = ∑ p ∈ primesIn ℓ P, .ofReal (Real.log p / p) * placesOver D p {v | (p, v) ∈ S} := by
  rw [window, Measure.sum_apply_of_countable, ← Finset.tsum_subtype, ← (Equiv.subtypeEquivRight fun _ => mem_primesIn).tsum_eq]
  exact tsum_congr fun p => by rw [Measure.smul_apply, (measurableEmbedding_prodMk_left _).map_apply]; rfl

variable {D ℓ P}

theorem window_le {S} {c : ℝ≥0∞} (h : ∀ p ∈ primesIn ℓ P, placesOver D p {v | (p, v) ∈ S} ≤ c) :
    window D ℓ P S ≤ .ofReal (fldDeg * Real.log 4 * Real.exp ℓ) * c := by
  grw [← sum_primesIn_le ℓ P, window_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le, Finset.sum_mul]
  exact Finset.sum_le_sum fun p m => by grw [h p m]

instance : IsFiniteMeasure (window D ℓ P) := ⟨(window_le fun _ _ => prob_le_one).trans_lt (by simp)⟩

variable (D)

def most : Filter (PrimePlace L) := ⨆ ℓ, inMeasure atTop (window D ℓ)

def likely : Filter (PrimePlace L) := inMeasure cofinite fun p => (placesOver D p).map (Prod.mk p)

variable {D} {Q : PrimePlace L → Prop}

theorem most_iff : Most D Q ↔ ∀ᶠ x in most D, Q x := by rw [most, eventually_iSup]; rfl

theorem likely_iff : (∀ᶠ x in likely D, Q x) ↔ Tendsto (fun p => placesOver D p {v | ¬Q (p, v)}) cofinite (𝓝 0) :=
  tendsto_congr fun p => (measurableEmbedding_prodMk_left p).map_apply ..

theorem most_le_likely : most D ≤ likely D := iSup_le fun ℓ S h => ENNReal.tendsto_nhds_zero.2 fun ε e => by
  obtain ⟨c, p, l⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := .ofReal (fldDeg * Real.log 4 * Real.exp ℓ)) ENNReal.ofReal_ne_top e.ne'
  filter_upwards [eventually_primesIn (ENNReal.tendsto_nhds_zero.1 (likely_iff.1 h) c (mod_cast p)) ℓ] with P k
  exact (window_le k).trans (mul_comm (c : ℝ≥0∞) _ ▸ l.le)

theorem likely_of_ae (h : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, Q (p, v)) : ∀ᶠ x in likely D, Q x :=
  likely_iff.2 (tendsto_nhds_of_eventually_eq h)

theorem likely_order_pos : ∀ᶠ x in likely D, 0 < order (D.div x.1) x.2 := likely_of_ae (.of_forall (ae_order_pos D))

theorem exists_of_likely (h : ∀ᶠ x in likely D, Q x) : ∀ᶠ p in cofinite, ∃ v, Q (p, v) :=
  ((likely_iff.1 h).eventually_lt_const one_pos).mono fun p l => by by_contra! n; simp [n] at l

theorem placesOver_lt_le {f : L.Place → ℝ} {p} (i : Integrable f (placesOver D p)) (h : 0 ≤ f) {ε : ℝ} (e : 0 < ε) :
    placesOver D p {v | ε ≤ f v} ≤ .ofReal ((∫ v, f v ∂placesOver D p) / ε) := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' e).2 (mul_meas_ge_le_integral_of_nonneg (.of_forall h) i ε))

theorem tendsto_likely {f : PrimePlace L → ℝ} (i : ∀ p, Integrable (fun v => f (p, v)) (placesOver D p)) (h : ∀ x, 0 ≤ f x)
    (l : Tendsto (fun p => ∫ v, f (p, v) ∂placesOver D p) cofinite (𝓝 0)) : Tendsto f (likely D) (𝓝 0) :=
  tendsto_order.2 ⟨fun _ n => .of_forall fun x => n.trans_le (h x), fun ε e => likely_iff.2 <|
    tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal (l.div_const ε)) fun p => by simpa using placesOver_lt_le (i p) (fun _ => h _) e⟩

theorem integrable_dist_val {ι : Type} [Finite ι] (X Y : L.Sub ι) (μ : Measure L.Place) [IsFiniteMeasure μ] :
    Integrable (fun v => dist (val v X) (val v Y)) μ :=
  .of_bound (continuous_dist_val X Y).aestronglyMeasurable (dist X Y) (.of_forall fun v => by simpa using (val v).dist_le X Y)

@[fun_prop] theorem measurable_depth : Measurable fun x : PrimePlace L => Real.log x.1 / x.1 * order (D.div x.1) x.2 :=
  measurable_from_prod_countable_right fun p => (measurable_order (D.div p)).const_mul (Real.log p / p)

end RankTwoForms

namespace RankTwoForms.Integers
export _root_.RankTwoForms (PrimePlace placesOver window primesIn Most most likely)
end RankTwoForms.Integers
