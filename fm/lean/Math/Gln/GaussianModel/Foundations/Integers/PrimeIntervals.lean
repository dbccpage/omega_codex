import Gln.GaussianModel.Foundations.Statement.Codes

noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology MeasureTheory Places Set
open scoped ENNReal

theorem log_prime_pos (p : Nat.Primes) : 0 < Real.log p := Real.log_pos (mod_cast p.2.one_lt)
theorem prime_pos (p : Nat.Primes) : (0 : ℝ) < p := mod_cast p.2.pos
theorem weight_pos (p : Nat.Primes) : 0 < Real.log p / p := div_pos (log_prime_pos p) (prime_pos p)

theorem tendsto_log_prime : Tendsto (fun p : Nat.Primes => Real.log p) cofinite atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite))

def primesIn (ℓ P : ℝ) : Finset Nat.Primes :=
  Set.Finite.toFinset (s := {p | Real.log p ∈ Ico P (P + ℓ)}) ((eventually_cofinite.1 (tendsto_log_prime.eventually_ge_atTop (P + ℓ))).subset
    fun _ h => h.2.not_ge)

@[simp] theorem mem_primesIn {ℓ P p} : p ∈ primesIn ℓ P ↔ Real.log p ∈ Ico P (P + ℓ) := Set.Finite.mem_toFinset _

theorem eventually_primesIn {Q : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, Q p) (ℓ) : ∀ᶠ P in atTop, ∀ p ∈ primesIn ℓ P, Q p := by
  filter_upwards [(eventually_cofinite.1 h).eventually_all.2 fun p _ => eventually_gt_atTop (Real.log p)] with P k p m
  exact by_contra fun n => (k p n).not_ge (mem_primesIn.1 m).1

theorem sum_primesIn_le (ℓ P : ℝ) : ∑ p ∈ primesIn ℓ P, Real.log p / p ≤ Real.log 4 * Real.exp ℓ := calc
  _ ≤ ∑ p ∈ primesIn ℓ P, Real.log p / Real.exp P := Finset.sum_le_sum fun p m =>
    div_le_div_of_nonneg_left (log_prime_pos p).le (Real.exp_pos _) ((Real.le_log_iff_exp_le (prime_pos p)).1 (mem_primesIn.1 m).1)
  _ ≤ Chebyshev.theta (Real.exp (P + ℓ)) / Real.exp P := by
    rw [← Finset.sum_div]; gcongr
    refine (Finset.sum_map _ ⟨_, Nat.Primes.coe_nat_injective⟩ fun n : ℕ => Real.log n).ge.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.forall_mem_map.2 fun p m => ?_) fun _ _ _ => Real.log_natCast_nonneg _)
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨p.2.pos, Nat.le_floor ((Real.log_le_iff_le_exp (prime_pos p)).1 (mem_primesIn.1 m).2.le)⟩, p.2⟩
  _ ≤ _ := by grw [Chebyshev.theta_le_log4_mul_x (Real.exp_pos _).le, Real.exp_add]; field_simp; rfl

variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (ℓ P : ℝ)

instance : IsProbabilityMeasure (placesOver D p) := ⟨by
  rw [placesOver, withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_order _) (.of_forall (order_nonneg _)),
    integral_order (D.div_nonneg p), D.divisorDegree_div, ENNReal.ofReal_one]⟩

theorem integral_placesOver (f : L.Place → ℝ) : ∫ v, f v ∂placesOver D p = ∫ v, order (D.div p) v * f v := by
  rw [placesOver, integral_withDensity_eq_integral_toReal_smul (measurable_order _).ennreal_ofReal (by simp)]; simp [order_nonneg]

theorem placesOver_ac : placesOver D p ≪ volume := withDensity_absolutelyContinuous ..

theorem ae_order_pos : ∀ᵐ v ∂placesOver D p, 0 < order (D.div p) v := (ae_withDensity_iff (measurable_order _).ennreal_ofReal).2 (by simp)

instance instDiscreteMeasurableSpacePrimes : DiscreteMeasurableSpace Nat.Primes := ⟨fun _ => trivial⟩
instance instCountablePrimes : Countable Nat.Primes := Nat.Primes.coe_nat_injective.countable

theorem window_apply (S) : window D ℓ P S = ∑ p ∈ primesIn ℓ P, .ofReal (Real.log p / p) * placesOver D p {v | (p, v) ∈ S} := by
  rw [window, Measure.sum_apply_of_countable, ← Finset.tsum_subtype, ← (Equiv.subtypeEquivRight fun _ => mem_primesIn).tsum_eq]
  exact tsum_congr fun p => by rw [Measure.smul_apply, (measurableEmbedding_prodMk_left _).map_apply]; rfl

variable {D ℓ P}

theorem window_le {S} {c : ℝ≥0∞} (h : ∀ p ∈ primesIn ℓ P, placesOver D p {v | (p, v) ∈ S} ≤ c) :
    window D ℓ P S ≤ .ofReal (Real.log 4 * Real.exp ℓ) * c := by
  grw [← sum_primesIn_le ℓ P, window_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le, Finset.sum_mul]
  exact Finset.sum_le_sum fun p m => by grw [h p m]

instance : IsFiniteMeasure (window D ℓ P) := ⟨(window_le fun _ _ => prob_le_one).trans_lt (by simp)⟩

def inMeasure {I α : Type*} [MeasurableSpace α] (l : Filter I) (μ : I → Measure α) : Filter α :=
  .comk (fun S => Tendsto (μ · S) l (𝓝 0)) (by simpa using tendsto_const_nhds)
    (fun _ h _ s => tendsto_nhds_bot_mono' h fun _ => measure_mono s)
    fun _ h _ k => tendsto_nhds_bot_mono' (by simpa using h.add k) fun _ => measure_union_le ..

variable (D)

def most : Filter (PrimePlace L) := ⨆ ℓ, inMeasure atTop (window D ℓ)

def likely : Filter (PrimePlace L) := inMeasure cofinite fun p => (placesOver D p).map (Prod.mk p)

variable {D} {Q : PrimePlace L → Prop}

theorem most_iff : HoldsForMostPlaces D Q ↔ ∀ᶠ x in most D, Q x := by rw [most, eventually_iSup]; rfl

theorem likely_iff : (∀ᶠ x in likely D, Q x) ↔ Tendsto (fun p => placesOver D p {v | ¬Q (p, v)}) cofinite (𝓝 0) :=
  tendsto_congr fun p => (measurableEmbedding_prodMk_left p).map_apply ..

theorem most_le_likely : most D ≤ likely D := iSup_le fun ℓ S h => ENNReal.tendsto_nhds_zero.2 fun ε e => by
  obtain ⟨c, p, l⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := .ofReal (Real.log 4 * Real.exp ℓ)) ENNReal.ofReal_ne_top e.ne'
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

end GaussianFoundations.Integers
