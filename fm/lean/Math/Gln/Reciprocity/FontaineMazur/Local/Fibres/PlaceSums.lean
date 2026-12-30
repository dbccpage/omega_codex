import Gln.Reciprocity.FontaineMazur.Local.Fibres.Gauge
import Gln.Reciprocity.FontaineMazur.Local.Fibres.Marking
import Gln.Reciprocity.FontaineMazur.Primes.Main
import Gln.Reciprocity.FontaineMazur.Primes.Sums
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {g : Gauge K} {D D' : Pt K → ℝ} {a b : ℝ}

theorem measurableSet_strip : MeasurableSet (strip a b : Set (Pt K)) := (isCompact_u_mem a b).measurableSet

theorem volume_strip : volume (strip a b : Set (Pt K)) = .ofReal (b - a) := by
  rw [← TowerGroup.measurePreserving.measure_preimage_equiv,
    show TowerGroup.measurableProd ⁻¹' (strip a b : Set (Pt K)) = Icc a b ×ˢ univ from prod_univ.symm,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem volume_strip_ne_top : volume (strip a b : Set (Pt K)) ≠ ⊤ := by simp [volume_strip]

theorem volume_real_strip (le : a ≤ b) : volume.real (strip a b : Set (Pt K)) = b - a := by
  simp [Measure.real, volume_strip, le]

theorem integrable_strip (a b : ℝ) : Integrable ((strip a b).indicator 1 : Pt K → ℝ) :=
  (integrableOn_const volume_strip_ne_top).integrable_indicator measurableSet_strip

theorem exists_subset_strip {B : Set (Pt K)} (h : IsCompact B) : ∃ a b, a ≤ b ∧ B ⊆ strip a b := by
  obtain ⟨R, hR⟩ := h.exists_bound_of_continuousOn TowerGroup.continuous_u.continuousOn
  exact ⟨-|R|, |R|, by simp, fun x hx => abs_le.1 ((hR x hx).trans (le_abs_self R))⟩

structure IsWeight (D : Pt K → ℝ) : Prop where
  measurable : Measurable D
  bounded : ∃ a b c : ℝ, ∀ x, |D x| ≤ c * (strip a b).indicator 1 x

theorem IsWeight.of_bound {c : ℝ} (m : Measurable D) (le : ∀ x, |D x| ≤ c) (mem : ∀ x, D x ≠ 0 → x.u ∈ Icc a b) :
    IsWeight D := ⟨m, a, b, c, fun x => by
  by_cases h : x ∈ strip a b
  · simpa [h] using le x
  · simpa [h] using not_imp_comm.1 (mem x) h⟩

theorem IsWeight.exists_bound (h : IsWeight D) : ∃ a b c : ℝ, (∀ x, |D x| ≤ c) ∧ ∀ x, D x ≠ 0 → x.u ∈ Icc a b := by
  obtain ⟨a, b, c, le⟩ := h.bounded
  refine ⟨a, b, |c|, fun x => (le x).trans ?_, fun x ne => by_contra fun (out : x ∉ strip a b) => ne ?_⟩
  · by_cases h : x ∈ strip a b <;> simp [h, le_abs_self]
  · simpa [out] using le x

theorem Gauge.IsDivisor.isWeight (h : g.IsDivisor D) : IsWeight D := by
  obtain ⟨a, b, -, sub⟩ := exists_subset_strip h.hasCompactSupport
  obtain ⟨c, le⟩ := h.continuous.bounded_above_of_compact_support h.hasCompactSupport
  exact .of_bound h.continuous.measurable le fun x ne => sub (subset_tsupport _ ne)

theorem isWeight_indicator {B : Set (Pt K)} (h : MeasurableSet B) (sub : B ⊆ strip a b) : IsWeight (B.indicator 1) :=
  .of_bound (c := 1) (measurable_one.indicator h) (fun x => by by_cases m : x ∈ B <;> simp [m])
    fun _ ne => sub (mem_of_indicator_ne_zero ne)

theorem isWeight_strip (a b : ℝ) : IsWeight ((strip a b).indicator 1 : Pt K → ℝ) :=
  isWeight_indicator measurableSet_strip le_rfl

theorem IsWeight.zero : IsWeight (0 : Pt K → ℝ) := ⟨measurable_zero, 0, 0, 0, by simp⟩

theorem IsWeight.add (h : IsWeight D) (h' : IsWeight D') : IsWeight (D + D') := by
  obtain ⟨a, b, c, le, mem⟩ := h.exists_bound
  obtain ⟨a', b', c', le', mem'⟩ := h'.exists_bound
  refine .of_bound (a := min a a') (b := max b b') (h.measurable.add h'.measurable)
    (fun x => (abs_add_le _ _).trans (add_le_add (le x) (le' x))) fun x (ne : D x + D' x ≠ 0) => ?_
  have := mem x; have := mem' x
  grind

theorem IsWeight.smul (h : IsWeight D) (a : ℝ) : IsWeight (a • D) := by
  obtain ⟨u, b, c, le⟩ := h.bounded
  exact ⟨h.measurable.const_smul a, u, b, |a| * c, fun x => by
    grw [Pi.smul_apply, smul_eq_mul, abs_mul, le x, mul_assoc]⟩

theorem IsWeight.sub (h : IsWeight D) (h' : IsWeight D') : IsWeight (D - D') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem IsWeight.sum {ι : Type*} {s : Finset ι} {D : ι → Pt K → ℝ} (h : ∀ i ∈ s, IsWeight (D i)) : IsWeight (∑ i ∈ s, D i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem IsWeight.integrable (h : IsWeight D) : Integrable D := by
  obtain ⟨a, b, c, le⟩ := h.bounded
  exact ((integrable_strip a b).const_mul c).mono' h.measurable.aestronglyMeasurable (.of_forall le)

variable (T : Sites K Λ) (X : Pt K)

namespace Sites

open Primes

variable {f N : ℝ → ℝ}

theorem measurable_frob_inv_mul : Measurable fun q : Pt K × T.Place => (T.frob q.2)⁻¹ * q.1 :=
  have : Measurable T.frob := TowerGroup.measurableProd.measurable.comp
    (((measurable_of_countable fun p : ℕ => log p).comp T.measurable_prime).prodMk T.measurable_sheet)
  (this.comp measurable_snd).inv.mul measurable_fst

theorem measurable_cast_prime : Measurable fun v => (T.prime v : ℝ) :=
  (measurable_of_countable _).comp T.measurable_prime

theorem u_frob_inv_mul (v : T.Place) : ((T.frob v)⁻¹ * X).u = X.u - log (T.prime v) := neg_add_eq_sub ..

theorem frequency_frob_inv_mul {v : T.Place} (h : T.prime v ≠ 0) : ((T.frob v)⁻¹ * X).freq = X.freq / T.prime v := by
  rw [Pt.freq, u_frob_inv_mul, exp_sub, exp_log (by positivity), Pt.freq]

theorem integral_div_prime (mem : ∀ u, f u ≠ 0 → u ∈ Icc a b) :
    (Integrable fun v => f (log (T.prime v)) / T.prime v) ∧
      ∫ v, f (log (T.prime v)) / T.prime v = ∑ p ∈ between (exp a) (exp b), log p / p * f (log p) := by
  have m (p : ℕ) : MeasurableSet {v | T.prime v = p} := T.measurable_prime (measurableSet_singleton p)
  have eq v : f (log (T.prime v)) / T.prime v =
      ∑ p ∈ between (exp a) (exp b), {v | T.prime v = p}.indicator (fun _ => f (log p) / p) v := by
    simp only [indicator_apply, mem_setOf_eq, Finset.sum_ite_eq, mem_between_exp]
    split_ifs with h
    · rfl
    · obtain e | p := T.prime_or v
      · simp [e]
      · rw [not_imp_comm.1 (mem _) fun m => h ⟨p, m⟩, zero_div]
  have int p (hp : p ∈ between (exp a) (exp b)) : Integrable ({v | T.prime v = p}.indicator fun _ => f (log p) / p) :=
    (integrableOn_const (by simp [T.volume_prime (mem_between.1 hp).1])).integrable_indicator (m p)
  simp only [eq]
  refine ⟨integrable_finsetSum _ int, (integral_finsetSum _ int).trans (Finset.sum_congr rfl fun p hp => ?_)⟩
  rw [integral_indicator_const _ (m p), Measure.real, T.volume_prime (mem_between.1 hp).1,
    ENNReal.toReal_ofReal (log_natCast_nonneg p), smul_eq_mul]
  ring

theorem integral_Icc_div_prime (a b : ℝ) :
    (Integrable fun v => (Icc a b).indicator 1 (log (T.prime v)) / (T.prime v : ℝ)) ∧
      ∫ v, (Icc a b).indicator 1 (log (T.prime v)) / (T.prime v : ℝ) = ∑ p ∈ between (exp a) (exp b), log p / p :=
  (T.integral_div_prime fun _ => mem_of_indicator_ne_zero).imp_right fun h => h.trans <|
    Finset.sum_congr rfl fun p hp => by
      rw [indicator_of_mem (s := Icc a b) (mem_between_exp.1 hp).2, Pi.one_apply, mul_one]

theorem integral_Icc_div_prime_le (le : a ≤ b) :
    ∫ v, (Icc a b).indicator 1 (log (T.prime v)) / (T.prime v : ℝ) ≤ 4 * (b - a + 1) :=
  (T.integral_Icc_div_prime a b).2.trans_le <| sum_weight_le (u := a) (sub_nonneg.2 le) fun p hp => by
    simpa using mem_between_exp.1 hp

theorem weight_strip (a b : ℝ) : T.weight ((strip a b).indicator 1) X =
    fun v => (Icc (X.u - b) (X.u - a)).indicator 1 (log (T.prime v)) / (T.prime v : ℝ) := by
  ext v
  simp only [weight, indicator, strip, mem_setOf_eq, u_frob_inv_mul, Pi.one_apply]
  congr 1; grind

theorem measurable_weight (h : Measurable D) : Measurable (Function.uncurry (T.weight D)) :=
  (h.comp T.measurable_frob_inv_mul).div (T.measurable_cast_prime.comp measurable_snd)

theorem measurable_integral_weight (h : Measurable D) : Measurable fun X => ∫ v, T.weight D X v :=
  (T.measurable_weight h).stronglyMeasurable.integral_prod_right.measurable

theorem _root_.FontaineMazurTheory.Local.IsWeight.integrable_weight (h : IsWeight D) : Integrable (T.weight D X) := by
  obtain ⟨a, b, c, le⟩ := h.bounded
  have : Integrable (T.weight ((strip a b).indicator 1) X) := T.weight_strip X a b ▸ (T.integral_Icc_div_prime ..).1
  refine (this.const_mul c).mono' (T.measurable_weight h.measurable).of_uncurry_left.aestronglyMeasurable
    (.of_forall fun v => ?_)
  grw [weight, weight, norm_div, norm_natCast, norm_eq_abs, le, mul_div_assoc]

theorem weight_add : T.weight (D + D') X = T.weight D X + T.weight D' X := funext fun _ => add_div ..

theorem weight_smul (a : ℝ) : T.weight (a • D) X = a • T.weight D X := funext fun _ => mul_div_assoc ..

theorem weight_sum {ι : Type*} (s : Finset ι) (D : ι → Pt K → ℝ) :
    T.weight (∑ i ∈ s, D i) X = ∑ i ∈ s, T.weight (D i) X := by ext; simp [weight, Finset.sum_div]

theorem weight_mono (le : D ≤ D') : T.weight D X ≤ T.weight D' X := fun _ =>
  div_le_div_of_nonneg_right (le _) (Nat.cast_nonneg _)

protected theorem weight_nonneg (h : 0 ≤ D) : 0 ≤ T.weight D X := fun _ => div_nonneg (h _) (Nat.cast_nonneg _)

theorem size_markDepth (h : IsWeight D) : size (T.markDepth D X) = X.freq * ∫ v, T.weight D X v := by
  simp [markDepth, T.chart.size_eq (h.integrable_weight T X)]

theorem markDepth_add (h : IsWeight D) (h' : IsWeight D') : T.markDepth (D + D') X = T.markDepth D X + T.markDepth D' X := by
  simp only [markDepth, weight_add, T.chart.map_add (h.integrable_weight T X) (h'.integrable_weight T X), smul_add]

theorem markDepth_smul (h : IsWeight D) (a : ℝ) : T.markDepth (a • D) X = a • T.markDepth D X := by
  rw [markDepth, weight_smul, T.chart.map_smul a (h.integrable_weight T X), smul_comm, markDepth]

theorem markDepth_sum {ι : Type*} {s : Finset ι} {D : ι → Pt K → ℝ} (h : ∀ i ∈ s, IsWeight (D i)) :
    T.markDepth (∑ i ∈ s, D i) X = ∑ i ∈ s, T.markDepth (D i) X := by
  simp only [markDepth, weight_sum, T.chart.map_sum fun i hi => (h i hi).integrable_weight T X, Finset.smul_sum]

theorem markDepth_mono (h : IsWeight D) (h' : IsWeight D') (le : D ≤ D') : T.markDepth D X ≤ T.markDepth D' X :=
  smul_le_smul_of_nonneg_left (T.chart.mono (h.integrable_weight T X) (h'.integrable_weight T X) (T.weight_mono X le))
    X.frequency_pos₂.le

theorem markDepth_nonneg (h : IsWeight D) (nonneg : 0 ≤ D) : 0 ≤ T.markDepth D X :=
  smul_nonneg X.frequency_pos₂.le (T.chart.nonneg (h.integrable_weight T X) (T.weight_nonneg X nonneg))

theorem markDepth_eq_chart (h : IsWeight D) : T.markDepth D X = T.chart fun v => X.freq * T.weight D X v :=
  (T.chart.fun_const_mul _ (h.integrable_weight T X)).symm

theorem apart_markDepth {ι : Type*} {s : Finset ι} {D : ι → Pt K → ℝ} (h : ∀ i ∈ s, IsWeight (D i)) (nonneg : ∀ i ∈ s, 0 ≤ D i)
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, D i x = 0 ∨ D j x = 0) : Depth.Apart s fun i => T.markDepth (D i) X := by
  refine ⟨fun i hi => T.markDepth_nonneg X (h i hi) (nonneg i hi), fun i hi j hj ne => ?_⟩
  rw [T.markDepth_eq_chart X (h i hi), T.markDepth_eq_chart X (h j hj)]
  refine (T.chart.apart (s := s) (fun i hi => ((h i hi).integrable_weight T X).const_mul X.freq)
    (fun i hi v => mul_nonneg X.frequency_pos₂.le (T.weight_nonneg X (nonneg i hi) v))
    fun i hi j hj ne v => ?_).disjoint i hi j hj ne
  obtain e | e := disj i hi j hj ne ((T.frob v)⁻¹ * X) <;> simp [weight, e]

theorem integral_weight_strip_le (le : a ≤ b) : ∫ v, T.weight ((strip a b).indicator 1) X v ≤ 10 * (b - a + 1) := by
  rw [weight_strip]
  linarith [T.integral_Icc_div_prime_le (sub_le_sub_left le X.u)]

theorem integrable_prod_div_prime {F : Pt K × T.Place → ℝ} {c a' b' : ℝ} (m : Measurable F) (le : ∀ q, |F q| ≤ c)
    (mem : ∀ q, F q ≠ 0 → q.1.u ∈ Icc a b ∧ log (T.prime q.2) ∈ Icc a' b') :
    Integrable (fun q => F q / T.prime q.2) (volume.prod volume) := by
  refine (((integrable_strip a b).const_mul c).mul_prod (T.integral_Icc_div_prime a' b').1).mono
    (m.div (T.measurable_cast_prime.comp measurable_snd)).aestronglyMeasurable (.of_forall fun q => ?_)
  by_cases e : F q = 0
  · rw [e, zero_div, norm_zero]; positivity
  · rw [indicator_of_mem (s := strip a b) (mem q e).1, indicator_of_mem (mem q e).2]
    simp only [Pi.one_apply, mul_one, mul_one_div, norm_div]
    gcongr
    exact (le q).trans (le_abs_self c)

theorem integral_mul_integral_weight {B : ℝ} (h : IsWeight D) (m : Measurable N) (le : ∀ u, |N u| ≤ B)
    (mem : ∀ u, N u ≠ 0 → u ∈ Icc a b) :
    (Integrable fun X : Pt K => N X.u * ∫ v, T.weight D X v) ∧
    (Integrable fun y => D y * ∫ v, N (log (T.prime v) + y.u) / T.prime v) ∧
    ∫ X, N X.u * ∫ v, T.weight D X v = ∫ y, D y * ∫ v, N (log (T.prime v) + y.u) / T.prime v := by
  obtain ⟨a', b', c, le', mem'⟩ := h.exists_bound
  have bound u x : |N u * D x| ≤ B * c := abs_mul (N u) (D x) ▸ mul_le_mul_of_nonneg (le u) (le' x) (abs_nonneg _)
    ((abs_nonneg _).trans (le' x))
  have mu : Measurable fun q : Pt K × T.Place => q.1.u := TowerGroup.continuous_u.measurable.comp measurable_fst
  have i₁ := T.integrable_prod_div_prime (F := fun q => N q.1.u * D ((T.frob q.2)⁻¹ * q.1)) (a := a) (b := b)
    (a' := a - b') (b' := b - a') ((m.comp mu).mul (h.measurable.comp T.measurable_frob_inv_mul)) (fun _ => bound _ _)
    fun q ne => by
      have h₁ := mem _ (left_ne_zero_of_mul ne)
      have h₂ := mem' _ (right_ne_zero_of_mul ne)
      rw [u_frob_inv_mul] at h₂
      exact ⟨h₁, by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  have i₂ := T.integrable_prod_div_prime (F := fun q => D q.1 * N (log (T.prime q.2) + q.1.u)) (a := a') (b := b')
    (a' := a - b') (b' := b - a') (c := B * c) ((h.measurable.comp measurable_fst).mul
      (m.comp ((T.measurable_cast_prime.comp measurable_snd).log.add mu))) (fun _ => by rw [mul_comm]; exact bound _ _)
    fun q ne => by
      have h₁ := mem _ (right_ne_zero_of_mul ne)
      have h₂ := mem' _ (left_ne_zero_of_mul ne)
      exact ⟨h₂, by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  simp only [← integral_const_mul, weight, ← mul_div_assoc]
  refine ⟨i₁.integral_prod_left, i₂.integral_prod_left, ?_⟩
  refine (integral_integral_swap i₁).trans (.trans ?_ (integral_integral_swap i₂).symm)
  congr 1; ext v
  rw [← integral_mul_left_eq_self _ (T.frob v)]
  congr 1; ext y
  rw [inv_mul_cancel_left, mul_comm]; rfl

theorem lintegral_integral_weight_le (h : IsWeight D) (nonneg : 0 ≤ D) (le : a ≤ b) :
    ∫⁻ X in strip a b, .ofReal (∫ v, T.weight D X v) ≤ .ofReal (10 * (b - a + 1) * ∫ x, D x) := by
  obtain ⟨i₁, i₂, eq⟩ := T.integral_mul_integral_weight (N := (Icc a b).indicator 1) (B := 1) h
    (measurable_one.indicator measurableSet_Icc) (fun u => by by_cases m : u ∈ Icc a b <;> simp [m])
    fun _ => mem_of_indicator_ne_zero
  have e (X : Pt K) : (Icc a b).indicator 1 X.u * ∫ v, T.weight D X v =
      (strip a b).indicator (fun X => ∫ v, T.weight D X v) X := by simp [indicator, strip]
  simp only [e] at i₁ eq
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_indicator_iff measurableSet_strip).1 i₁)
    (.of_forall fun X => integral_nonneg (T.weight_nonneg X nonneg)), ← integral_indicator measurableSet_strip, eq,
    mul_comm, ← integral_mul_const]
  refine ENNReal.ofReal_le_ofReal (integral_mono i₂ (h.integrable.mul_const _) fun y =>
    mul_le_mul_of_nonneg_left ?_ (nonneg y))
  have e (t : ℝ) : ((Icc a b).indicator 1 (t + y.u) : ℝ) = (Icc (a - y.u) (b - y.u)).indicator 1 t := by
    simp [indicator, le_sub_iff_add_le]
  simp only [e]
  linarith [T.integral_Icc_div_prime_le (sub_le_sub_right le y.u)]

end Sites

theorem abs_integral_weight_strip_sub_le : ∃ c > (0 : ℝ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace}
    (T : Sites K Λ) {a b : ℝ} (X : Pt K), a ≤ b →
    |(∫ v, T.weight ((strip a b).indicator 1) X v) - (b - a)| ≤ c * exp ((b - X.u) / 20) := by
  obtain ⟨c, pos, h⟩ := Primes.hasDensity_one.bound_exp
  refine ⟨c, pos, fun T a b X le => ?_⟩
  rw [T.weight_strip, (T.integral_Icc_div_prime ..).2, show (b - X.u) / 20 = -(1 / 20) * (X.u - b) by ring]
  simpa using h _ _ (sub_le_sub_left le X.u)

theorem abs_integral_mul_integral_weight_sub_le : ∃ c > (0 : ℝ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace}
    (T : Sites K Λ) {D : Pt K → ℝ} {N : ℝ → ℝ} {B V a b t : ℝ}, IsWeight D → 0 ≤ D → (∀ x, D x ≠ 0 → x.u ≤ t) →
    Measurable N → (∀ u, |N u| ≤ B) → (∀ u, N u ≠ 0 → u ∈ Icc a b) → Weil.VariationLE V N →
    |(∫ X, N X.u * ∫ v, T.weight D X v) - (∫ x, D x) * Weil.deg N| ≤ (∫ x, D x) * (c * V * exp ((t - a) / 20)) := by
  obtain ⟨c, pos, pnt⟩ := Primes.hasDensity_one.abs_primeSum_sub_le
  refine ⟨c, pos, fun T D N B V a b t h nonneg low m le mem var => ?_⟩
  obtain ⟨-, int, eq⟩ := T.integral_mul_integral_weight h m le mem
  rw [eq, ← integral_mul_const, ← integral_mul_const, ← integral_sub int (h.integrable.mul_const _), ← norm_eq_abs]
  refine norm_integral_le_of_norm_le (h.integrable.mul_const _) (.of_forall fun y => ?_)
  by_cases e : D y = 0
  · simp [e]
  have mem' u (ne : N (u + y.u) ≠ 0) : u ∈ Icc (a - t) (b - y.u) :=
    ⟨by linarith [(mem _ ne).1, low y e], by linarith [(mem _ ne).2]⟩
  rw [← mul_sub, norm_mul, norm_of_nonneg (nonneg y), (T.integral_div_prime mem').2,
    show (t - a) / 20 = -(1 / 20) * (a - t) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (nonneg y)
  have := pnt (fun u => N (u + y.u)) V _ _ (var.comp_monotone add_left_mono) fun u => not_imp_comm.1 (mem' u)
  rw [Primes.primeSum_eq_sum (fun p hp => (Primes.mem_between.1 hp).1)
    fun p hp _ ne => Primes.mem_between_exp.2 ⟨hp, mem' _ ne⟩, integral_add_right_eq_self] at this
  simpa [Weil.deg] using this

end FontaineMazurTheory.Local
