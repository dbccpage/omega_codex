import Gln.Reciprocity.FontaineMazur.Primes.Density
import Gln.Reciprocity.FontaineMazur.WeilPairing.RegularFunctions
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Plateau

noncomputable section

open Real Filter Topology Finset MeasureTheory FontaineMazurTheory.Weil

namespace FontaineMazurTheory.Primes

def primeSum (a : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime then log p / p * a p * f (log p) else 0

variable {δ θ : ℝ} {a : ℕ → ℝ} {f D : ℝ → ℝ} {s : Finset ℕ}

theorem hasSum_of_finset (hs : ∀ p ∈ s, p.Prime)
    (mem : ∀ p : ℕ, p.Prime → a p ≠ 0 → f (log p) ≠ 0 → p ∈ s) :
    HasSum (fun p : ℕ => if p.Prime then log p / p * a p * f (log p) else 0)
      (∑ p ∈ s, log p / p * a p * f (log p)) := by
  rw [← sum_ite_of_true hs _ fun _ => 0]
  exact hasSum_sum_of_ne_finset_zero fun p hp => by have := mem p; grind

theorem primeSum_eq_sum (hs : ∀ p ∈ s, p.Prime)
    (mem : ∀ p : ℕ, p.Prime → a p ≠ 0 → f (log p) ≠ 0 → p ∈ s) :
    primeSum a f = ∑ p ∈ s, log p / p * a p * f (log p) := (hasSum_of_finset hs mem).tsum_eq

theorem primeSum_eq_tsum_primes (a : ℕ → ℝ) (f : ℝ → ℝ) :
    primeSum a f = ∑' p : Nat.Primes, log (p : ℕ) / (p : ℕ) * a p * f (log (p : ℕ)) := by
  refine (tsum_congr fun p => ?_).trans
    (_root_.tsum_subtype {p : ℕ | p.Prime} fun p => log p / p * a p * f (log p)).symm
  simp [Set.indicator_apply]

theorem hasSum_between (a : ℕ → ℝ) {u w : ℝ} (zero : ∀ v ∉ Set.Icc u w, D v = 0) (x : ℝ) :
    HasSum (fun p : ℕ => if p.Prime then log p / p * a p * D (x - log p) else 0)
      (∑ p ∈ between (exp (x - w)) (exp (x - u)), log p / p * a p * D (x - log p)) :=
  hasSum_of_finset (f := fun v => D (x - v)) (fun _ hp => (mem_between.1 hp).1) fun _ hp _ ne =>
    have mem := not_not.1 (mt (zero _) ne)
    mem_between_exp.2 ⟨hp, by linarith [mem.2], by linarith [mem.1]⟩

theorem primeSum_eq_sum_between (a : ℕ → ℝ) {u w : ℝ} (zero : ∀ v ∉ Set.Icc u w, D v = 0) (x : ℝ) :
    primeSum a (fun v => D (x - v)) =
      ∑ p ∈ between (exp (x - w)) (exp (x - u)), log p / p * a p * D (x - log p) :=
  (hasSum_between a zero x).tsum_eq

theorem exists_Icc_of_hasCompactSupport (hs : HasCompactSupport D) :
    ∃ R > 0, ∀ v ∉ Set.Icc (-R) R, D v = 0 := by
  obtain ⟨R, hR, zero⟩ := hs.exists_pos_le_norm
  exact ⟨R, hR, fun v hv => zero v (le_of_not_ge (mt abs_le.1 hv))⟩

theorem hasSum_of_hasCompactSupport (a : ℕ → ℝ) (hs : HasCompactSupport D) (x : ℝ) :
    HasSum (fun p : ℕ => if p.Prime then log p / p * a p * D (x - log p) else 0)
      (primeSum a fun v => D (x - v)) :=
  have ⟨_, _, zero⟩ := exists_Icc_of_hasCompactSupport hs
  (hasSum_between a zero x).summable.hasSum

theorem sum_weight_mul_exp_le {x R : ℝ} (hs : ∀ p ∈ s, p.Prime ∧ R ≤ |x - log p|) :
    ∑ p ∈ s, log p / p * exp (-|x - log p| / 2) ≤ 48 * exp (-R / 2) := by
  let cell (p : ℕ) := ⌊|x - log p| - R⌋₊
  have geometric := (hasSum_geometric_of_lt_one (r := 2 / 3) (by norm_num) (by norm_num)).mul_left
    (16 * exp (-R / 2))
  rw [← sum_fiberwise_of_maps_to fun _ => mem_image_of_mem cell]
  refine (sum_le_sum fun n _ => ?_).trans ((sum_le_hasSum _ (fun _ _ => by positivity) geometric).trans_eq
    (by ring))
  have mem (p) (hp : p ∈ {p ∈ s | cell p = n}) : p.Prime ∧ n ≤ |x - log p| - R ∧ |x - log p| - R < n + 1 :=
    have ⟨hp, eq⟩ := mem_filter.1 hp
    ⟨(hs p hp).1, (Nat.floor_eq_iff (sub_nonneg.2 (hs p hp).2)).1 eq⟩
  have unit (u : ℝ) := sum_weight_le (s := between (exp u) (exp (u + 1))) zero_le_one
    fun _ => mem_between_exp.1
  have weight := (sum_le_add_of_subset_union (s := {p ∈ s | cell p = n}) weight_nonneg fun p hp => by
    have := mem p hp
    simp only [mem_between_exp]
    grind).trans (add_le_add (unit (x + R + n)) (unit (x - R - n - 1)))
  have ratio : exp (-(1 / 2)) ≤ 2 / 3 := by
    grw [exp_neg, ← add_one_le_exp]
    norm_num
  calc _ ≤ ∑ p ∈ s with cell p = n, log p / p * (exp (-R / 2) * exp (-(1 / 2)) ^ n) := by
        rw [← exp_nat_mul, ← exp_add]
        refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (weight_nonneg p)
        linarith [(mem p hp).2.1]
    _ ≤ _ := by
        grw [← sum_mul, weight, ratio]
        linarith

theorem abs_le_exp_of_regularBy {A : ℝ} (hD : RegularBy A D) (v : ℝ) : |D v| ≤ A * exp (-|v| / 2) :=
  (hD.abs_le v).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [neg_le_abs v])) hD.nonneg)

theorem abs_integral_tail_le {A R : ℝ} (hA : 0 ≤ A) (le : ∀ v, |D v| ≤ A * exp (-|v| / 2))
    (zero : ∀ v, |v| < R → D v = 0) : |deg D| ≤ 4 * A * exp (-R / 2) := by
  let g := (Set.Ici R).indicator fun v => A * exp (-(1 / 2) * v)
  have int : Integrable g := (integrable_indicator_iff measurableSet_Ici).2
    ((integrableOn_Ici_iff_integrableOn_Ioi).2 ((integrableOn_exp_mul_Ioi (by norm_num) R).const_mul A))
  have nonneg (v) : 0 ≤ g v := Set.indicator_nonneg (fun _ _ => by positivity) v
  refine (norm_integral_le_of_norm_le (f := D) (int.fun_add int.comp_neg) (.of_forall fun v => ?_)).trans_eq ?_
  · have : |D v| ≤ g |v| := Set.le_indicator_apply (fun _ => (le v).trans_eq (by ring_nf))
      fun out => by simp [zero v (not_le.1 out)]
    obtain eq | eq := abs_choice v <;> rw [eq] at this <;> linarith [nonneg v, nonneg (-v), norm_eq_abs (D v)]
  · rw [integral_add int int.comp_neg, integral_neg_eq_self, integral_indicator measurableSet_Ici,
      integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
    ring_nf

theorem variationLE_indicator_of_regularBy {A : ℝ} (hD : RegularBy A D) (R w : ℝ) :
    VariationLE (4 * A * exp (R / 2)) ((Set.Icc (-R) w).indicator D) := by
  have small (v : ℝ) : exp (-max v (-R) / 2) ≤ exp (R / 2) := exp_le_exp.2 (by linarith [le_max_right v (-R)])
  have one : VariationLE (exp (R / 2) - 0) fun v => exp (-max v (-R) / 2) :=
    .of_antitone (fun _ _ _ => by gcongr) fun v => ⟨exp_nonneg _, small v⟩
  have bound (v : ℝ) : |exp (v / 2) * D v| ≤ A := by
    grw [abs_mul, abs_exp, hD.abs_le, mul_left_comm, exp_half_mul_envelope]
    exact mul_le_of_le_one_right hD.nonneg (by simp)
  have two := (hD.variation.mul one bound fun v => (abs_exp _).trans_le (small v)).mul
    (.indicator_one (Set.ordConnected_Icc (a := -R) (b := w))) (a := A * exp (R / 2)) (b := 1)
    (fun v => by grw [abs_mul, abs_exp, small, bound]) fun v => by
      simp only [Set.indicator_apply]; split_ifs <;> simp
  convert two using 1
  · ring
  ext v
  by_cases mem : v ∈ Set.Icc (-R) w
  · simp only [Set.indicator_of_mem mem, max_eq_left mem.1, neg_div, exp_neg, Pi.one_apply]
    field
  · simp [Set.indicator_of_notMem mem]

namespace HasDensity

variable (h : HasDensity a δ θ)
include h

open Classical in
theorem abs_sum_ordConnected_sub_le : ∃ C > 0, ∀ (S : Set ℝ) (u w : ℝ), S.OrdConnected →
    |∑ p ∈ between (exp u) (exp w) with log (p : ℕ) ∈ S, log p / p * a p -
      δ * volume.real (S ∩ Set.Icc u w)| ≤ C * exp (-θ * u) := by
  obtain ⟨C, hC, upper⟩ := h.sum_le
  obtain ⟨C', hC', lower⟩ := h.le_sum
  refine ⟨C + C', by positivity, fun S u w hS => ?_⟩
  set T := S ∩ Set.Icc u w
  set s := {p ∈ between (exp u) (exp w) | log (p : ℕ) ∈ S}
  have mem {p : ℕ} : p ∈ s ↔ p.Prime ∧ log p ∈ T := by
    simp only [s, T, mem_filter, mem_between_exp]
    grind
  obtain empty | some := T.eq_empty_or_nonempty
  · rw [show s = ∅ by simp [eq_empty_iff_forall_notMem, mem, empty], empty]
    simp only [sum_empty, measureReal_empty, mul_zero, sub_self, abs_zero]
    positivity
  have below : BddBelow T := bddBelow_Icc.inter_of_right
  have above : BddAbove T := bddAbove_Icc.inter_of_right
  have inner := IsConnected.Ioo_csInf_csSup_subset ⟨some, (hS.inter Set.ordConnected_Icc).isPreconnected⟩ below above
  have outer := subset_Icc_csInf_csSup below above
  have le : sInf T ≤ sSup T := Set.nonempty_Icc.1 (some.mono outer)
  have length : volume.real T = sSup T - sInf T := by
    rw [measureReal_def, le_antisymm ((measure_mono outer).trans_eq volume_Icc)
      (volume_Ioo.ge.trans (measure_mono inner)), ENNReal.toReal_ofReal (sub_nonneg.2 le)]
  have one := upper s _ _ (exp_pos _) (exp_le_exp.2 le) fun p hp =>
    mem_between_exp.2 ⟨(mem.1 hp).1, outer (mem.1 hp).2⟩
  have two := lower s _ _ (exp_pos _) (exp_le_exp.2 le) fun p hp h₁ h₂ =>
    have pos : (0 : ℝ) < p := mod_cast hp.pos
    mem.2 ⟨hp, inner ⟨(lt_log_iff_exp_lt pos).2 h₁, (log_lt_iff_lt_exp pos).2 h₂⟩⟩
  rw [← exp_sub, log_exp, ← exp_mul] at one two
  have : exp (sInf T * -θ) ≤ exp (-θ * u) :=
    exp_le_exp.2 (by nlinarith [h.saving_pos, le_csInf some fun _ hv => hv.2.1])
  rw [length, abs_le]
  constructor <;> nlinarith [exp_pos (-θ * u)]

theorem abs_sum_monotone_sub_le : ∃ C > 0, ∀ (g : ℝ → ℝ) (M u w : ℝ), Monotone g →
    (∀ v, g v ∈ Set.Icc 0 M) → |∑ p ∈ between (exp u) (exp w), log p / p * a p * g (log p) -
      δ * ∫ v in Set.Icc u w, g v| ≤ C * exp (-θ * u) * M := by
  obtain ⟨C, hC, bound⟩ := h.abs_sum_ordConnected_sub_le
  refine ⟨C, hC, fun g M u w mono mem => ?_⟩
  have hM : 0 ≤ M := (mem 0).1.trans (mem 0).2
  let k (p : ℕ) : ℝ → ℝ := Set.indicator {t | t ≤ g (log p)} fun _ => log p / p * a p
  have int (p) : IntervalIntegrable (k p) volume 0 M :=
    intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 intervalIntegrable_const).indicator measurableSet_Iic)
  have layers (p : ℕ) : log p / p * a p * g (log p) = ∫ t in 0..M, k p t := by
    rw [intervalIntegral.integral_indicator (mem _), intervalIntegral.integral_const, smul_eq_mul]
    ring
  have anti : Antitone fun t => (volume.restrict (Set.Icc u w)).real {v | t ≤ g v} :=
    fun _ _ le => measureReal_mono fun _ => le.trans
  simp only [layers]
  rw [Integrable.integral_eq_integral_Ioc_meas_le (mono.locallyIntegrable.integrableOn_isCompact isCompact_Icc)
    (.of_forall fun v => (mem v).1) (.of_forall fun v => (mem v).2), ← intervalIntegral.integral_of_le hM,
    ← intervalIntegral.integral_finsetSum fun p _ => int p, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      (by simpa [Finset.sum_fn] using IntervalIntegrable.sum (between (exp u) (exp w)) fun p _ => int p)
      (anti.intervalIntegrable.const_mul δ), ← norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * exp (-θ * u)) fun t _ => ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg hM])
  simpa [k, Set.indicator_apply, sum_filter, measureReal_restrict_apply' measurableSet_Icc] using
    bound {v | t ≤ g v} u w (Set.ordConnected_Ici.preimage_mono mono)

theorem abs_primeSum_sub_le : ∃ C > 0, ∀ (f : ℝ → ℝ) (V u w : ℝ), VariationLE V f →
    (∀ v ∉ Set.Icc u w, f v = 0) → |primeSum a f - δ * ∫ v, f v| ≤ C * V * exp (-θ * u) := by
  obtain ⟨C, hC, bound⟩ := h.abs_sum_monotone_sub_le
  refine ⟨6 * C, by positivity, fun f V u w hf zero => ?_⟩
  have small (v) : |f v| ≤ V := by simpa [zero (u - 1) (by simp)] using hf.abs_sub_le (u - 1) v
  obtain ⟨W, mem, le⟩ := hf
  have mono₁ : Monotone fun v => f v + (W v + V) := fun v v' h => by linarith [(abs_le.1 (le v v' h)).1]
  have mono₂ : Monotone fun v => W v + V := fun v v' h => by linarith [(abs_nonneg _).trans (le v v' h)]
  have one := bound _ (3 * V) u w mono₁ fun v => by have := mem v; have := small v; grind
  have two := bound _ (3 * V) u w mono₂ fun v => by have := mem v; grind
  have int := integral_sub (μ := volume.restrict (Set.Icc u w))
    (mono₁.locallyIntegrable.integrableOn_isCompact isCompact_Icc)
    (mono₂.locallyIntegrable.integrableOn_isCompact isCompact_Icc)
  simp only [add_sub_cancel_right, setIntegral_eq_integral_of_forall_compl_eq_zero zero] at int
  simp only [mul_add _ (f _), sum_add_distrib] at one
  rw [int, primeSum_eq_sum (s := between (exp u) (exp w)) (fun _ hp => (mem_between.1 hp).1)
    fun _ hp _ ne => mem_between_exp.2 ⟨hp, not_not.1 (mt (zero _) ne)⟩]
  rw [abs_le] at one two ⊢
  constructor <;> linarith [one.1, one.2, two.1, two.2]

theorem abs_primeSum_comp_sub_le : ∃ C > 0, ∀ (D : ℝ → ℝ) (V u w x : ℝ), VariationLE V D →
    (∀ v ∉ Set.Icc u w, D v = 0) →
    |primeSum a (fun v => D (x - v)) - δ * deg D| ≤ C * V * exp (-θ * (x - w)) := by
  obtain ⟨C, hC, bound⟩ := h.abs_primeSum_sub_le
  refine ⟨C, hC, fun D V u w x hD zero => ?_⟩
  rw [deg, ← integral_sub_left_eq_self D volume x]
  exact bound _ V _ (x - u) (hD.comp_antitone fun _ _ _ => by gcongr) fun v hv => zero _ (by grind)

theorem sum_abs_tail_le {A R : ℝ} (hA : 0 ≤ A) (le : ∀ v, |D v| ≤ A * exp (-|v| / 2))
    (zero : ∀ v, |v| < R → D v = 0) (x : ℝ) (s : Finset ℕ) :
    ∑ p ∈ s, |if p.Prime then log p / p * a p * D (x - log p) else 0| ≤ A * (48 * exp (-R / 2)) := by
  grw [← sum_weight_mul_exp_le (s := {p ∈ s | p.Prime ∧ R ≤ |x - log (p : ℕ)|})
    fun _ hp => (mem_filter.1 hp).2, mul_sum, sum_filter]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : p.Prime
  · obtain far | near := le_or_gt R |x - log p|
    · grw [if_pos hp, if_pos ⟨hp, far⟩, abs_mul, abs_of_nonneg (h.term_nonneg p), h.le_one, le]
      linarith
    · simp [zero _ near, near.not_ge]
  · simp [hp]

theorem hasSum_of_regular (hD : Regular D) (x : ℝ) :
    HasSum (fun p : ℕ => if p.Prime then log p / p * a p * D (x - log p) else 0)
      (primeSum a fun v => D (x - v)) :=
  have ⟨_, hD⟩ := hD
  (summable_of_sum_le (fun _ => abs_nonneg _) (h.sum_abs_tail_le (R := 0) hD.nonneg
    (abs_le_exp_of_regularBy hD) (fun v hv => absurd hv (abs_nonneg v).not_gt) x)).of_abs.hasSum

theorem abs_primeSum_regular_sub_le : ∃ C > 0, ∀ (D : ℝ → ℝ) (A x : ℝ), RegularBy A D →
    |primeSum a (fun v => D (x - v)) - δ * deg D| ≤ C * A * exp (-(θ / 4) * x) := by
  obtain ⟨C, hC, bound⟩ := h.abs_primeSum_comp_sub_le
  have hδ := h.density_pos
  refine ⟨4 * C + 48 + 4 * δ, by positivity, fun D A x hD => ?_⟩
  have main := bound _ _ _ _ x (variationLE_indicator_of_regularBy hD (θ * x / 2) (x / 2))
    fun v hv => Set.indicator_of_notMem hv D
  set E := (Set.Icc (-(θ * x / 2)) (x / 2)).indicator D
  have hE : Regular E := hD.regular.indicator Set.ordConnected_Icc
  have le (v) : |(D - E) v| ≤ A * exp (-|v| / 2) := by
    rw [← Set.indicator_compl]
    exact (norm_indicator_le_norm_self D v).trans (abs_le_exp_of_regularBy hD v)
  have zero (v) (hv : |v| < θ * x / 2) : (D - E) v = 0 := by
    have hx : 0 < x := pos_of_mul_pos_right (by linarith [abs_nonneg v]) h.saving_pos.le
    exact sub_eq_zero.2 (Set.indicator_of_mem (Set.mem_Icc.2
      ⟨(abs_lt.1 hv).1.le, by nlinarith [h.saving_le, le_abs_self v]⟩) D).symm
  have one : |primeSum a (fun v => D (x - v)) - primeSum a fun v => E (x - v)| ≤
      A * (48 * exp (-(θ * x / 2) / 2)) := by
    refine le_of_tendsto' (Tendsto.abs ((h.hasSum_of_regular hD.regular x).sub (h.hasSum_of_regular hE x)))
      fun s => (abs_sum_le_sum_abs ..).trans ?_
    simpa only [ite_sub_ite, sub_self, Pi.sub_apply, mul_sub] using h.sum_abs_tail_le hD.nonneg le zero x s
  have two := abs_integral_tail_le hD.nonneg le zero
  rw [deg_sub hD.regular hE] at two
  rw [show -(θ * x / 2) / 2 = -(θ / 4) * x by ring] at one two
  rw [← mul_assoc, mul_assoc _ (exp _), ← exp_add,
    show θ * x / 2 / 2 + -θ * (x - x / 2) = -(θ / 4) * x by ring] at main
  rw [abs_le] at main one two ⊢
  constructor <;> nlinarith [main.1, main.2, one.1, one.2, two.1, two.2]

theorem tendsto_primeSum_of_regular (hD : Regular D) :
    Tendsto (fun x => primeSum a fun v => D (x - v)) atTop (𝓝 (δ * deg D)) := by
  obtain ⟨C, -, bound⟩ := h.abs_primeSum_regular_sub_le
  obtain ⟨A, hD⟩ := hD
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (bound D A · hD) ?_)
  simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (by linarith [h.saving_pos] : -(θ / 4) < 0))).const_mul (C * A)

theorem tendsto_primeSum (hD : Continuous D) (hs : HasCompactSupport D) :
    Tendsto (fun x => primeSum a fun v => D (x - v)) atTop (𝓝 (δ * deg D)) := by
  obtain ⟨R, hR, zero⟩ := exists_Icc_of_hasCompactSupport hs
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (4 * (2 * R + 1) + δ * (2 * R) + 1)
  obtain ⟨E, smooth, near, support⟩ := hD.exists_contDiff_approx ⊤ continuous_const fun _ => hη
  have hE : IsTest E := ⟨smooth, hs.mono support⟩
  have zero' (v) (hv : v ∉ Set.Icc (-R) R) : E v = 0 := not_not.1 fun ne => support ne (zero v hv)
  filter_upwards [Metric.tendsto_nhds.1 (h.tendsto_primeSum_of_regular hE.regular) η hη] with x main
  have one : |primeSum a (fun v => E (x - v)) - primeSum a fun v => D (x - v)| ≤ 4 * (2 * R + 1) * η := by
    grw [primeSum_eq_sum_between a zero, primeSum_eq_sum_between a zero', ← sum_sub_distrib,
      abs_sum_le_sum_abs, ← sum_weight_le (s := between (exp (x - R)) (exp (x - -R))) (u := x - R)
      (w := 2 * R) (by positivity) fun p hp => by have := mem_between_exp.1 hp; grind, sum_mul]
    refine sum_le_sum fun p _ => ?_
    grw [← mul_sub, abs_mul, abs_of_nonneg (h.term_nonneg p), h.le_one, mul_one, ← Real.dist_eq, near]
  have two : |deg E - deg D| ≤ η * (2 * R) := by
    rw [deg, deg, ← integral_sub hE.integrable (hD.integrable_of_hasCompactSupport hs),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-R) R)
        fun v hv => by simp [zero v hv, zero' v hv], ← norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := η) measure_Icc_lt_top fun v _ => (near v).le).trans_eq ?_
    rw [volume_real_Icc_of_le (by linarith)]
    ring
  rw [Real.dist_eq, abs_lt] at main ⊢
  rw [abs_le] at one two
  constructor <;> nlinarith [main.1, main.2, one.1, one.2, two.1, two.2, h.density_pos]

theorem eventually_exists_sum_deg (hD : Regular D ∨ Continuous D) (h0 : 0 ≤ D) {c : ℝ}
    (hc : c < δ * deg D) : ∃ R > 0, ∀ᶠ x in atTop,
      c < ∑ p ∈ between (exp (x - R)) (exp (x + R)), log p / p * a p * D (x - log p) := by
  by_cases int : Integrable D
  swap
  · rw [deg, integral_undef int, mul_zero] at hc
    exact ⟨1, one_pos, .of_forall fun x => hc.trans_le (sum_nonneg fun p _ => mul_nonneg (h.term_nonneg p) (h0 _))⟩
  have limit : Tendsto (fun n => deg (cutoff n D)) atTop (𝓝 (deg D)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (continuous_plateau ..).aestronglyMeasurable.mul int.1)
      int.abs (fun n => .of_forall (abs_cutoff_le n D)) (.of_forall (tendsto_cutoff D))
  obtain ⟨n, lt⟩ := ((limit.const_mul δ).eventually_const_lt hc).exists
  have main := hD.elim (fun hD => h.tendsto_primeSum_of_regular (hD.cutoff n))
    fun hD => h.tendsto_primeSum ((continuous_plateau ..).mul hD) (hasCompactSupport_cutoff n D)
  refine ⟨n + 1, by positivity, (main.eventually_const_lt lt).mono fun x hx => hx.trans_le ?_⟩
  rw [primeSum_eq_sum_between a (u := -(n + 1)) (w := n + 1)
    fun v hv => cutoff_of_le_abs (le_of_not_ge (mt abs_le.1 hv)), sub_neg_eq_add]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (cutoff_le h0 n _) (h.term_nonneg p)

theorem eventually_exists_sum_wt (hD : Regular D ∨ Continuous D) (h0 : 0 ≤ D) {c : ℝ}
    (hc : c < δ * wt D) : ∃ R > 0, ∀ᶠ x in atBot,
      c < ∑ p ∈ between (exp (-x - R)) (exp (-x + R)), log p * a p * (exp x * D (x + log p)) := by
  obtain ⟨R, hR, large⟩ := h.eventually_exists_sum_deg (D := reflect D) (c := c)
    (hD.imp (·.reflect) fun _ => by unfold reflect; fun_prop) (reflect_nonneg h0) (by rwa [deg_reflect])
  refine ⟨R, hR, (tendsto_neg_atBot_atTop.eventually large).mono fun x hx =>
    hx.trans_eq (sum_congr rfl fun p hp => ?_)⟩
  have pos : (0 : ℝ) < p := mod_cast (mem_between.1 hp).1.pos
  rw [reflect, show -(-x - log p) = x + log p by ring, exp_add, exp_log pos]
  field

end HasDensity

end FontaineMazurTheory.Primes
