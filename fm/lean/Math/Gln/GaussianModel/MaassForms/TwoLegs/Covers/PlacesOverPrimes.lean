import Gln.GaussianModel.MaassForms.TwoLegs.Covers.Defs
import Gln.GaussianModel.Foundations.Ideles.BoxRadius
import Gln.GaussianModel.Foundations.CodesAndCurves.PurePlaces
import Gln.GaussianModel.Foundations.Integers.LocalDistance

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter Topology NumberField MeasureTheory
open GaussianFoundations.Ideles (Place pnorm)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {𝔭 𝔮 : Place F}

theorem exists_pnorm_eq_pow (h : (p.1 : 𝓞 F) ∈ 𝔭.asIdeal) : ∃ f, 0 < f ∧ f ≤ Module.finrank ℚ F ∧ pnorm 𝔭 = p.1 ^ f := by
  have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
  obtain ⟨f, l, e⟩ := (Nat.dvd_prime_pow p.2).1 this
  exact ⟨f, Nat.pos_of_ne_zero fun z => (Ideles.one_lt_pnorm 𝔭).ne' (by simpa only [z, pow_zero] using e), l, e⟩

variable (F p) in
def primesAbove : Finset (Place F) := Set.Finite.toFinset (s := {𝔭 | (p.1 : 𝓞 F) ∈ 𝔭.asIdeal}) <|
  (Ideles.finite_pnorm_le F (p.1 ^ Module.finrank ℚ F : ℕ)).subset fun _ h =>
    let ⟨_, _, l, e⟩ := exists_pnorm_eq_pow h; (Nat.cast_le (α := ℝ)).2 (e.trans_le (Nat.pow_le_pow_right p.2.pos l))

@[simp] theorem mem_primesAbove : 𝔭 ∈ primesAbove F p ↔ (p.1 : 𝓞 F) ∈ 𝔭.asIdeal := Set.Finite.mem_toFinset _

theorem mem_primesAbove_of_pow {f : ℕ} (h : pnorm 𝔭 = p.1 ^ f) : 𝔭 ∈ primesAbove F p :=
  mem_primesAbove.2 (𝔭.isPrime.mem_of_pow_mem f (by rw [← Nat.cast_pow, ← h]; exact Ideal.absNorm_mem _))

theorem mem_primesAbove_of_eq (h : pnorm 𝔭 = p) : 𝔭 ∈ primesAbove F p := mem_primesAbove_of_pow (h.trans (pow_one _).symm)

theorem le_pnorm (h : 𝔭 ∈ primesAbove F p) : p.1 ≤ pnorm 𝔭 :=
  let ⟨_, z, _, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 h); e ▸ Nat.le_self_pow z.ne' _

theorem exists_mem_primesAbove (𝔭 : Place F) : ∃ p, 𝔭 ∈ primesAbove F p := by
  let := Ideal.Quotient.field 𝔭.asIdeal
  have := Fintype.ofFinite (𝓞 F ⧸ 𝔭.asIdeal)
  obtain ⟨p, -, f, h, e⟩ := FiniteField.card' (𝓞 F ⧸ 𝔭.asIdeal)
  exact ⟨⟨p, h⟩, mem_primesAbove_of_pow (f := f) (by rw [pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, e])⟩

theorem eventually_primesAbove {Q : Place F → Prop} : (∀ᶠ p in cofinite, ∀ 𝔭 ∈ primesAbove F p, Q 𝔭) ↔ ∀ᶠ 𝔭 in cofinite, Q 𝔭 := by
  refine ⟨fun h => ((eventually_cofinite.1 h).biUnion fun p _ => (primesAbove F p).finite_toSet).subset fun 𝔭 n => ?_, fun h => ?_⟩
  · obtain ⟨p, m⟩ := exists_mem_primesAbove 𝔭
    exact Set.mem_biUnion (fun k => n (k 𝔭 m)) m
  obtain ⟨n, b⟩ := ((eventually_cofinite.1 h).image pnorm).bddAbove
  filter_upwards [(Nat.Primes.coe_nat_injective.tendsto_cofinite.mono_right Nat.cofinite_eq_atTop.le).eventually_gt_atTop n] with p l 𝔭 m
  exact by_contra fun k => l.not_ge ((le_pnorm m).trans (b ⟨𝔭, k, rfl⟩))

theorem logb_pnorm_mem (h : 𝔭 ∈ primesAbove F p) : Real.logb p (pnorm 𝔭) ∈ Set.Icc (1 : ℝ) (Module.finrank ℚ F) := by
  obtain ⟨f, z, l, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 h)
  rw [e, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one (mod_cast p.2.one_lt), mul_one]
  exact ⟨mod_cast z, mod_cast l⟩

theorem countable_place : Countable (Place F) := Set.countable_univ_iff.1 <|
  (Set.countable_iUnion fun p => (primesAbove F p).countable_toSet).mono fun 𝔭 _ => Set.mem_iUnion.2 (exists_mem_primesAbove 𝔭)

attribute [local instance] countable_place

variable {L : Lin} [World L] {D : PrimeDivisors L Nat.Primes} {div : Place F → L.Div} {ι : Type} [Finite ι]

theorem Factors.eventually_ddeg_abs_sub_eq_zero (h : Factors D div) : ∀ᶠ p in cofinite, ddeg |D.div p - ∑ 𝔭 ∈ primesAbove F p, Real.logb p (pnorm 𝔭) • div 𝔭| = 0 :=
  h.sum.mono fun p e => by rwa [finsum_cond_eq_sum_of_cond_iff (t := primesAbove F p) _ fun _ => mem_primesAbove.symm] at e

theorem Factors.sum_logb (h : Factors D div) : ∀ᶠ p : Nat.Primes in cofinite, ∑ 𝔭 ∈ primesAbove F p, Real.logb p (pnorm 𝔭) = Module.finrank ℚ F :=
  h.eventually_ddeg_abs_sub_eq_zero.mono fun p e => by
    have a := (divisor_degree_mono (le_abs_self _)).trans e.le
    have b := (divisor_degree_mono (neg_le_abs _)).trans e.le
    simp only [map_neg, map_sub, map_sum, map_smul, D.divisorDegree_div, h.divisorDegree_div, smul_eq_mul, ← Finset.sum_mul] at a b
    exact (mul_inv_eq_one₀ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')).1 (by linarith)

theorem Factors.split_or_inert (h : Factors D div) (two : Module.finrank ℚ F = 2) : ∀ᶠ p : Nat.Primes in cofinite,
    (Splits F p ∧ ∃ 𝔭 𝔮, 𝔭 ≠ 𝔮 ∧ pnorm 𝔭 = p ∧ pnorm 𝔮 = p ∧ primesAbove F p = {𝔭, 𝔮}) ∨
      ¬Splits F p ∧ ∃ 𝔭, pnorm 𝔭 = p.1 ^ 2 ∧ primesAbove F p = {𝔭} := h.sum_logb.mono fun p e => by
  have one : Real.logb p p = 1 := Real.logb_self_eq_one (mod_cast p.2.one_lt)
  have norm {𝔭 : Place F} (f : ℕ) (k : Real.logb p (pnorm 𝔭) = f) : pnorm 𝔭 = p.1 ^ f := by
    rw [Real.logb_eq_iff_rpow_eq (prime_pos p) (mod_cast p.2.ne_one) (Ideles.pnorm_pos _)] at k; exact_mod_cast k.symm
  have c := (primesAbove F p).card_nsmul_le_sum _ _ fun _ m => (logb_pnorm_mem m).1
  rw [two] at e; rw [e, nsmul_one, Nat.cast_le] at c
  interval_cases k : (primesAbove F p).card
  · simp [Finset.card_eq_zero.1 k] at e
  · obtain ⟨𝔭, k⟩ := Finset.card_eq_one.1 k
    refine .inr ⟨fun ⟨a, b, n, x, y⟩ => ?_, 𝔭, norm 2 (by simpa [k] using e), k⟩
    have := mem_primesAbove_of_eq x; have := mem_primesAbove_of_eq y; grind
  · obtain ⟨𝔭, 𝔮, n, k⟩ := Finset.card_eq_two.1 k
    rw [k, Finset.sum_pair n] at e
    have a := (logb_pnorm_mem (p := p) (𝔭 := 𝔭) (by rw [k]; simp)).1
    have b := (logb_pnorm_mem (p := p) (𝔭 := 𝔮) (by rw [k]; simp)).1
    have x := (norm (𝔭 := 𝔭) 1 (by push_cast at *; linarith)).trans (pow_one _)
    have y := (norm (𝔭 := 𝔮) 1 (by push_cast at *; linarith)).trans (pow_one _)
    exact .inl ⟨⟨𝔭, 𝔮, n, x, y⟩, 𝔭, 𝔮, n, x, y, k⟩

variable [Sheaves L] [Places L] {v : L.Place}

theorem ae_order_eq {U V : L.Div} (u : 0 ≤ U) (w : 0 ≤ V) (h : ddeg |U - V| = 0) : ∀ᵐ v : L.Place, order U v = order V v := by
  have key {U V : L.Div} (u : 0 ≤ U) (w : 0 ≤ V) (h : ddeg |U - V| = 0) : ∀ᵐ v : L.Place, order U v ≤ order V v := by
    have z := (integral_eq_zero_iff_of_nonneg (order_nonneg _) (integrable_order _)).1 ((integral_order (abs_nonneg _)).trans h)
    filter_upwards [z, order_add w (abs_nonneg (U - V)), order_inf u (add_nonneg w (abs_nonneg (U - V)))] with v z a i
    rw [inf_eq_left.2 (sub_le_iff_le_add'.1 (le_abs_self _)), a, z] at i
    simpa using i.le
  filter_upwards [key u w h, key w u (abs_sub_comm U V ▸ h)] with v using le_antisymm

variable (D div) in
structure Selects (p : Nat.Primes) (v : L.Place) (𝔭 : Place F) : Prop where
  mem : 𝔭 ∈ primesAbove F p
  pos : 0 < order (div 𝔭) v
  order_eq : order (D.div p) v = Real.logb p (pnorm 𝔭) * order (div 𝔭) v
  other (𝔮 : Place F) : 𝔮 ≠ 𝔭 → order (div 𝔮) v = 0

theorem Selects.unique {q} (h : Selects D div p v 𝔭) (k : Selects D div q v 𝔮) : 𝔭 = 𝔮 := by_contra fun n => h.pos.ne' (k.other _ n)

theorem Selects.log_mul (h : Selects D div p v 𝔭) : Real.log p * order (D.div p) v = Real.log (pnorm 𝔭) * order (div 𝔭) v := by
  have := log_prime_pos p
  rw [h.order_eq, Real.logb]; field

theorem measurableSet_selects : MeasurableSet {v | Selects D div p v 𝔭} := by
  have m := measurable_order (L := L)
  have e v : Selects D div p v 𝔭 ↔ _ := ⟨fun ⟨a, b, c, d⟩ => And.intro a (And.intro b (And.intro c d)), fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  simp only [e]; measurability

namespace Factors
variable (h : Factors D div)
include h

theorem ae_selects_iff : ∀ᶠ p in cofinite, ∀ᵐ v : L.Place, (∀ 𝔭 ∈ primesAbove F p, 0 < order (div 𝔭) v → Selects D div p v 𝔭) ∧
    (0 < order (D.div p) v → ∃ 𝔭, Selects D div p v 𝔭) := h.eventually_ddeg_abs_sub_eq_zero.mono fun p e => by
  have l (𝔭 : Place F) : 0 ≤ Real.logb p (pnorm 𝔭) := div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have n 𝔭 := smul_div_nonneg (l 𝔭) (h.nonneg 𝔭)
  filter_upwards [ae_order_eq (D.div_nonneg p) (Finset.sum_nonneg fun 𝔭 _ => n 𝔭) e, Probe.ae_order_sum (primesAbove F p) n,
    ae_all_iff.2 fun 𝔭 => order_smul (h.nonneg 𝔭) (l 𝔭), order_smul (L := L) (V := 0) le_rfl le_rfl,
    ae_all_iff.2 fun 𝔭 => ae_all_iff.2 fun 𝔮 => order_inf (h.nonneg 𝔭) (h.nonneg 𝔮)] with v e sum mul zero inf
  simp only [sum, mul] at e
  rw [smul_zero, zero_mul] at zero
  have k 𝔭 (m : 𝔭 ∈ primesAbove F p) (pos : 0 < order (div 𝔭) v) : Selects D div p v 𝔭 := by
    have z 𝔮 (d : 𝔮 ≠ 𝔭) : order (div 𝔮) v = 0 := by have := inf 𝔮 𝔭; rw [h.div_inf d, zero] at this; grind
    exact ⟨m, pos, e.trans (Finset.sum_eq_single_of_mem _ m fun 𝔮 _ d => by simp [z 𝔮 d]), z⟩
  refine ⟨k, fun pos => ?_⟩
  obtain ⟨𝔭, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ pos.ne')
  exact ⟨𝔭, k 𝔭 m ((order_nonneg _ _).lt_of_ne' (right_ne_zero_of_mul ne))⟩

theorem ae_selects : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, ∃ 𝔭, Selects D div p v 𝔭 := h.ae_selects_iff.mono fun p k => by
  filter_upwards [ae_order_pos D p, (placesOver_ac D p).ae_le k] with v a b using b.2 a

theorem likely_selects : ∀ᶠ x in likely D, ∃ 𝔭, Selects D div x.1 x.2 𝔭 := likely_of_ae h.ae_selects

theorem placesOver_selects : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 ∈ primesAbove F p,
    placesOver D p {v | Selects D div p v 𝔭} = .ofReal (Real.logb p (pnorm 𝔭) / Module.finrank ℚ F) := h.ae_selects_iff.mono fun p k 𝔭 m => by
  rw [← ofReal_measureReal, ← integral_indicator_one measurableSet_selects, integral_placesOver, div_eq_mul_inv, ← h.divisorDegree_div 𝔭,
    ← integral_order (h.nonneg 𝔭), ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (k.mono fun v k => ?_))
  by_cases s : Selects D div p v 𝔭
  · simp [s, s.order_eq]
  · simp [s, (order_nonneg _ _).antisymm' (not_lt.1 (mt (k.1 𝔭 m) s))]

theorem integral_locDist_le (X Y : L.Sub ι) {t : ℝ} (t0 : 0 < t) (p 𝔭) :
    ∫ v in {v | Selects D div p v 𝔭}, locDist v (t * (Real.log p * order (D.div p) v)) X Y ∂placesOver D p ≤
      distAt ((t * Real.log (pnorm 𝔭)) • div 𝔭) X Y := by
  have d : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have e := integral_locDist_mul X Y (h.nonneg 𝔭) (mul_pos t0 (Real.log_pos (Ideles.one_lt_pnorm' 𝔭)))
  rw [h.divisorDegree_div, eq_inv_mul_iff_mul_eq₀ d.ne', ← integral_const_mul] at e
  rw [← e, ← integral_indicator measurableSet_selects, integral_placesOver]
  refine integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (order_nonneg _ _) (Set.indicator_nonneg (fun _ _ => locDist_nonneg ..) _))
    ((integrable_locDist X Y (integrable_order _) ((measurable_order _).const_mul _)).const_mul _) (.of_forall fun v => ?_)
  have n a := mul_nonneg (order_nonneg (div 𝔭) v) (locDist_nonneg v a X Y)
  dsimp only
  by_cases s : Selects D div p v 𝔭
  · rw [Set.indicator_of_mem (by exact s), s.log_mul, s.order_eq, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (logb_pnorm_mem s.mem).2 (n _)
  · rw [Set.indicator_of_notMem (by exact s), mul_zero]; exact mul_nonneg d.le (n _)

theorem markov (X Y : L.Sub ι) {t ε : ℝ} (t0 : 0 < t) (e : 0 < ε) (p 𝔭) :
    placesOver D p {v | Selects D div p v 𝔭 ∧ ε ≤ locDist v (t * (Real.log p * order (D.div p) v)) X Y} ≤
      .ofReal (distAt ((t * Real.log (pnorm 𝔭)) • div 𝔭) X Y / ε) := by
  have i := integral_locDist_le h X Y t0 p 𝔭
  rw [← integral_indicator measurableSet_selects] at i
  grw [← i, ← placesOver_lt_le _ (fun _ => Set.indicator_nonneg (fun _ _ => locDist_nonneg ..) _) e]
  · exact measure_mono fun v k => k.2.trans_eq (Set.indicator_of_mem (s := {v | Selects D div p v 𝔭}) k.1 fun v => locDist v _ X Y).symm
  have := measurable_order (D.div p)
  refine .indicator (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (Nat.card ι) (.of_forall fun v => ?_)) measurableSet_selects
  rw [Real.norm_of_nonneg (locDist_nonneg ..)]; exact locDist_le_card ..

theorem markov_thickDist (X Y : L.Sub ι) {t ε : ℝ} (t0 : 0 < t) (e : 0 < ε) (p 𝔭) :
    placesOver D p {v | Selects D div p v 𝔭 ∧ ε ≤ thickDist D (p, v) t X Y} ≤ .ofReal (distAt ((t / p * Real.log (pnorm 𝔭)) • div 𝔭) X Y / ε) := by
  have k (x : ℝ) : t * (Real.log p / p * x) = t / p * (Real.log p * x) := by ring
  simpa only [thickDist, k] using h.markov X Y (div_pos t0 (prime_pos p)) e p 𝔭

theorem markov_val (X Y : L.Sub ι) {t ε : ℝ} (t0 : 0 < t) (e : 0 < ε) (p 𝔭) :
    placesOver D p {v | Selects D div p v 𝔭 ∧ ε ≤ dist (val v X) (val v Y)} ≤ .ofReal (distAt ((t * Real.log (pnorm 𝔭)) • div 𝔭) X Y / ε) :=
  (h.markov X Y t0 e p 𝔭).trans' (measure_mono fun _ k => ⟨k.1, k.2.trans (le_locDist ..)⟩)

end Factors

theorem Factors.exists_selects (h : Factors D div) {Q : PrimePlace L → Prop} (q : ∀ᶠ x in likely D, Q x) : ∀ᶠ p in cofinite, ∀ 𝔭 ∈ primesAbove F p,
    ∀ S, placesOver D p S ≤ .ofReal (1 / Module.finrank ℚ F / 2) → ∃ v ∉ S, Selects D div p v 𝔭 ∧ Q (p, v) := by
  have d : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have c : (0 : ℝ) < 1 / Module.finrank ℚ F / 2 := by positivity
  filter_upwards [h.placesOver_selects, (likely_iff.1 q).eventually_lt_const (ENNReal.ofReal_pos.2 c)] with p e l 𝔭 m S s
  by_contra! n
  refine (ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) s l).not_ge ?_
  grw [← ENNReal.ofReal_add c.le c.le, add_halves, (logb_pnorm_mem m).1, ← e 𝔭 m, ← measure_union_le]
  exact measure_mono fun v k => or_iff_not_imp_left.2 (n v · k)

end Maass.Legs
