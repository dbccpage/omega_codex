import Gln.GaussianModel.Foundations.Motives.Crossings.LocalBounds

noncomputable section
namespace GaussianFoundations
open Filter Topology Rules Square GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric ArithmeticFunction
open Zeros (RadonOn primeMeasure)
open scoped Pointwise ENNReal
variable {Z : Flow} {s t ℓ : ℝ} {S U : Set Z} {κ : Measure Z} {z : Z} {p : Nat.Primes} {j : ℕ}

namespace Crossings

variable (Z) in
abbrev level (t : ℝ) : Set Z := Z.pos ⁻¹' {t}

theorem isCompact_level (t) : IsCompact (level Z t) := Z.isCompact_preimage_pos isCompact_singleton
theorem measurableSet_level (t) : MeasurableSet (level Z t) := (isCompact_level t).measurableSet
theorem one_notMem_level (h : t ≠ 0) : 1 ∉ level Z t := by simpa using h.symm
theorem level_mul : level Z s * level Z t ⊆ level Z (s + t) := mul_subset_iff.2 (by simp +contextual)
theorem level_inv : (level Z t)⁻¹ = level Z (-t) := by ext; simp [neg_eq_iff_eq_neg]

theorem _root_.GaussianFoundations.Zeros.RadonOn.level (r : RadonOn {1}ᶜ κ) (h : t ≠ 0) : κ (level Z t) ≠ ∞ :=
  (r.finite (isCompact_level t) (by simpa using h.symm)).ne

theorem two_le (p : Nat.Primes) : (2 : ℝ) ≤ p := mod_cast p.2.two_le
theorem log_pos (p : Nat.Primes) : 0 < Real.log p := Real.log_pos (one_lt_two.trans_le (two_le p))
theorem exp_log (p : Nat.Primes) : Real.exp (Real.log p) = p := Real.exp_log (two_pos.trans_le (two_le p))

theorem hasLength_unique {H : Subgroup Z} (h : Z.HasLength H s) (k : Z.HasLength H t) : s = t := by
  wlog l : s < t; exact (not_lt.1 l).eq_or_lt.elim .symm fun l => (this k h l).symm
  obtain ⟨u, m, rfl⟩ := h.mem
  exact absurd (k.short u m (by rwa [abs_of_pos h.pos])) h.pos.ne'

theorem exists_hasLength {H : Subgroup Z} (c : IsClosed (H : Set Z)) (m : z ∈ H) (ne : Z.pos z ≠ 0) (h : ∀ u ∈ H, Z.pos u ≠ t) : ∃ ℓ, Z.HasLength H ℓ := by
  let G : AddSubgroup ℝ := (H.map Z.posHom).toAddSubgroup'
  obtain d | ⟨a, e⟩ := G.dense_or_cyclic
  · obtain ⟨u, m, e⟩ := (Z.isProperMap_pos.isClosedMap _ c).closure_subset (d t); exact (h u m e).elim
  rw [← AddSubgroup.zmultiples_eq_closure, ← zmultiples_abs] at e
  have dvd u (m : u ∈ H) : ∃ n : ℤ, Z.pos u = n * |a| := (e.le ⟨u, m, rfl⟩).imp fun n h => h.symm.trans (zsmul_eq_mul ..)
  exact ⟨_, abs_pos.2 fun h => ne (by simpa [h] using dvd z m), e.ge (AddSubgroup.mem_zmultiples _), dvd⟩

theorem primeMeasure_le {S : Set ℝ} (l : S ⊆ Ici 1) : primeMeasure (S \ range fun n : ℕ => Real.log n) ≤ 2 * volume S := by
  rw [primeMeasure, Measure.add_apply, Measure.sum_apply_eq_zero.2 (by simp), add_zero, withDensity_apply']
  refine (setLIntegral_mono (g := fun _ => 2) measurable_const fun x m => ENNReal.ofReal_le_ofNat.2 (inv_le_of_inv_le₀ two_pos ?_)).trans ?_
  · have := inv_anti₀ two_pos (le_trans (by linarith [(l m.1).out]) (Real.add_one_le_exp (2 * x)))
    rw [neg_mul, Real.exp_neg]; linarith
  · grw [setLIntegral_const, Measure.restrict_apply_le, sdiff_subset]

end Crossings

open Crossings
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}

namespace Curve.IsLocal
variable (h : c.IsLocal v κ)
include h

theorem ae_mem : ∀ᵐ z ∂κ, z ∈ c.stab v := by filter_upwards [κ.support_mem_ae, h.radon.null] with z m ne using (h.support ne).1 m

theorem pos (m : z ∈ c.stab v) (ne : z ≠ 1) (n : ∀ᶠ u in 𝓝 z, u ∈ c.stab v → u ∈ S) : 0 < κ S :=
  ((κ.mem_support_iff_forall z).1 ((h.support ne).2 m) _ n).trans_le (measure_mono_ae (h.ae_mem.mono fun _ m k => k m))

theorem real_inv (s : S ⊆ level Z t) : κ.real S⁻¹ * Real.exp t = κ.real S := by
  have := h.radon.sfinite
  rw [Measure.real, ← Measure.inv_apply, Measure.inv, h.inv, withDensity_apply', lintegral_congr_ae (g := fun _ => .ofReal (Real.exp t)⁻¹)
    (ae_restrict_of_ae_restrict_of_subset s (ae_restrict_of_forall_mem (measurableSet_level t) (by simp +contextual [Flow.exp])))]
  simp [Real.exp_nonneg, Measure.real]; field_simp

omit h in
theorem ord_pos (h : c.IsLocal v (c.κ v)) (l : Z.HasLength (c.stab v) (Real.log p)) : 0 < c.ord p v := by
  obtain ⟨u, m, e⟩ := l.mem
  refine div_pos (ENNReal.toReal_pos (h.pos m (fun z => one_notMem_level l.pos.ne' (z ▸ e)) ?_).ne' (h.radon.level l.pos.ne')) l.pos
  filter_upwards [Z.continuous_pos.continuousAt.eventually (eventually_abs_sub_lt _ l.pos)] with z lt k
  simpa [e, sub_eq_zero] using l.short _ (div_mem k m) (by simpa)

end Curve.IsLocal

namespace Crossings
variable (c)

class Arith : Prop where
  solved : ∃ S, Solved c.square c.κTotal S
  slabFinite : c.square.Fin (Motives.constIndicatorProfile 1 (Z.pos ⁻¹' Ioo 0 1))

variable {c} in
theorem arith [Zeros.Riemann] (h : c.Arithmetic) : Arith c := by
  obtain ⟨⟨C, box⟩, primes⟩ := h
  have k := c.crosses_total
  have per : Zeros.Periodic c.κTotal := ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (orbits_point (c.place v) l).le_atom k (fun _ => l) l.pos q (weight_of_quadratic (C := c.square) box _)⟩⟩
  refine ⟨exists_solved k per, ?_⟩
  convert! (Zeros.Formula.exists_weights k).some.fin_strip (Zeros.LossIsFinite.out k per)
  exact funext fun _ => (mul_one _).symm

theorem measurable_κ (m : MeasurableSet S) : Measurable (c.κ · S) := (Measure.measurable_coe m).comp c.measurable_κ

theorem ae_null (m : MeasurableSet S) (h : c.κTotal S = 0) : ∀ᵐ v, c.κ v S = 0 :=
  (lintegral_eq_zero_iff (measurable_κ c m)).1 (total_apply c m ▸ h)

theorem regular_real (m : MeasurableSet S) (h : c.κTotal S ≠ ∞) (n : 0 ≤ t) : c.Regular fun v => (c.κ v).real S * t := by
  simpa [m] using c.regular_κ (P := S.indicator fun _ => t) (indicator_nonneg fun _ _ => n) ((integrableOn_const h).integrable_indicator m)

theorem integral_real (m : MeasurableSet S) (h : c.κTotal S ≠ ∞) : ∫ v, (c.κ v).real S = c.κTotal.real S := by
  simpa [m] using (integral_total ((integrableOn_const (C := (1 : ℝ)) h).integrable_indicator m)).2.2.symm

theorem ord_nonneg (p v) : 0 ≤ c.ord p v := div_nonneg (by simp) (log_pos p).le
theorem measurable_ord (p) : Measurable (c.ord p) := (measurable_κ c (measurableSet_level _)).ennreal_toReal.div_const _
theorem log_mul_ord (p : Nat.Primes) (v) : Real.log p * c.ord p v = (c.κ v).real (level Z (Real.log p)) := mul_div_cancel₀ _ (log_pos p).ne'

theorem regular_ord (p) (n : 0 ≤ t) : c.Regular (t • c.ord p) := by
  convert regular_real c (measurableSet_level _) (c.crosses_total.radon.level (log_pos p).ne') (div_nonneg n (log_pos p).le)
  simp only [Pi.smul_apply, smul_eq_mul, Curve.ord]; ring

theorem integrable_ord (p) : Integrable (c.ord p) := by simpa using (regular_ord c p zero_le_one).integrable

variable [Arith c]

theorem binomial : Binomial c := fun _ _ => (Arith.solved (c := c)).choose_spec.binomial

theorem total_preimage {S : Set ℝ} (m : MeasurableSet S) (s : S ⊆ Ioi 0) : c.κTotal (Z.pos ⁻¹' S) = primeMeasure S := by
  rw [← (Arith.solved (c := c)).choose_spec.full, Measure.restrict_eq_self _ s, Measure.map_apply Z.measurable_pos m]

theorem total_log {n : ℕ} (l : 1 < n) : c.κTotal (level Z (Real.log n)) = .ofReal (vonMangoldt n) := by
  rw [total_preimage c (by simp) (by simpa using Real.log_pos (mod_cast l)), Zeros.primeMeasure_log (by omega)]

theorem total_level (p : Nat.Primes) (n : j ≠ 0) : c.κTotal (level Z (j * Real.log p)) = .ofReal (Real.log p) := by
  simpa [vonMangoldt_apply_pow n, vonMangoldt_apply_prime p.2] using total_log c (one_lt_pow₀ p.2.one_lt n)

theorem integral_level (p : Nat.Primes) (n : j ≠ 0) : ∫ v, (c.κ v).real (level Z (j * Real.log p)) = Real.log p := by
  rw [integral_real c (measurableSet_level _) (by simp [total_level c p n]), Measure.real, total_level c p n, ENNReal.toReal_ofReal (log_pos p).le]

theorem integral_ord (p) : ∫ v, c.ord p v = 1 :=
  (integral_div ..).trans ((div_eq_one_iff_eq (log_pos p).ne').2 (by simpa using integral_level c p one_ne_zero))

variable {c}

theorem exists_prime (l : Z.HasLength (c.stab v) ℓ) : ∃ p : Nat.Primes, ℓ = Real.log p :=
  let ⟨p, h, e⟩ := ((Arith.solved (c := c)).choose_spec.prime (orbits_point (c.place v) l) fun _ => l).2; ⟨⟨p, h⟩, e⟩

theorem prime_eq {q : Nat.Primes} {n : ℤ} (nz : j ≠ 0) (e : j * Real.log p = n * Real.log q) : p = q := by
  have := log_pos p
  lift n to ℕ using Int.cast_nonneg_iff.1 (pos_of_mul_pos_left (e ▸ by positivity) (log_pos q).le).le
  have : p.1 ^ j = q.1 ^ n := by have := congrArg Real.exp e; simp only [Int.cast_natCast, Real.exp_nat_mul, exp_log] at this; exact mod_cast this
  exact Subtype.ext (Nat.prime_eq_prime_of_dvd_pow p.2 q.2 (this ▸ dvd_pow_self _ nz))

theorem le_level (h : c.IsLimit v κ) (two : 2 ≤ Real.exp s) (l : 1 ≤ κ.real (level Z s) * t) (n : 1 ≤ j) : 1 ≤ κ.real (level Z (j * s)) * (2 * t) := by
  have := pos_of_mul_pos_right (one_pos.trans_le l) (by simp); have := Real.one_lt_exp_iff.1 (one_lt_two.trans_le two)
  induction j, n using Nat.le_induction with
  | base => simp; linarith
  | succ j n ih =>
    refine ((binomial c).mul h (isCompact_level _) (isCompact_level _) (one_notMem_level this.ne') (one_notMem_level (by positivity))
      (fun m => one_notMem_level (by positivity) (level_mul m)) two_pos (by simp +contextual [Flow.exp, two]) l ih).trans ?_
    exact mul_le_mul (measureReal_mono (level_mul.trans (by simp [add_mul, add_comm])) (h.radon.level (by positivity))) (by linarith) (by positivity) (by simp)

variable (c) in
theorem ae_no_period (p : Nat.Primes) {d : ℕ} (nz : d ≠ 0) (m : t ∈ Ioo 0 (Real.log p)) :
    ∀ᵐ v, 0 < (c.κ v).real (level Z (d * Real.log p)) → ∀ u ∈ c.stab v, Z.pos u ≠ t := by
  have P := log_pos p; have Q : 0 < d * Real.log p := by positivity
  have two : 2 ≤ Real.exp (d * Real.log p) := by rw [Real.exp_nat_mul, exp_log]; exact mod_cast one_lt_pow₀ p.2.one_lt nz
  obtain ⟨δ, -, small, lim⟩ := exists_seq_strictAnti_tendsto' (lt_min m.1 (sub_pos.2 m.2))
  let I (i j : ℕ) := closedBall (j * (d * Real.log p) + t) (δ i)
  let E i j := Z.pos ⁻¹' (I i j \ range fun n : ℕ => Real.log n)
  have near {i j x} (k : x ∈ I i j) : j * (d * Real.log p) < x ∧ x < (j * d + 1) * Real.log p := by
    have := abs_le.1 (show |x - _| ≤ _ from k); have := lt_min_iff.1 (small i).2; constructor <;> linarith
  have ms i j : MeasurableSet (I i j \ range fun n : ℕ => Real.log n) := measurableSet_closedBall.diff (countable_range _).measurableSet
  have me i j := measurable_κ c (Z.measurable_pos (ms i j))
  have top := tendsto_natCast_atTop_atTop.atTop_mul_const Q
  have fatou : ∫⁻ v, ⨅ i, liminf (fun j => c.κ v (E i j)) atTop = 0 := by
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' (f := fun i => .ofReal (2 * (2 * δ i))) (x := atTop)
      (by simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ((lim.const_mul 2).const_mul 2)) fun i => ?_)
    refine (lintegral_mono fun _ => iInf_le _ i).trans <| (lintegral_liminf_le (me i)).trans <| liminf_le_of_frequently_le' <|
      (top.eventually_ge_atTop 1).frequently.mono fun j l => ?_
    rw [← total_apply c (Z.measurable_pos (ms i j)), total_preimage c (ms i j) fun x k => one_pos.trans (l.trans_lt (near k.1).1)]
    exact (primeMeasure_le fun x k => l.trans (near k).1.le).trans (by simp [I])
  have atoms (n : ℕ) : ∀ᵐ v, 1 < n ∧ ¬IsPrimePow n → c.κ v (level Z (Real.log n)) = 0 := eventually_imp_distrib_left.2 fun h =>
    ae_null c (measurableSet_level _) (by simp [total_log c h.1, vonMangoldt_eq_zero_iff.2 h.2])
  filter_upwards [c.isLocal, ae_all_iff.2 atoms, (lintegral_eq_zero_iff (.iInf fun i => .liminf (me i))).1 fatou] with v h atoms z pos u k e
  have l := (mul_inv_cancel₀ pos.ne').ge
  have null i j (n : ℕ) (k : Real.log n ∈ I i j) : c.κ v (level Z (Real.log n)) = 0 := by
    have q := lt_of_le_of_lt (by positivity) (near k).1
    have one : 1 < n := mod_cast (Real.log_pos_iff n.cast_nonneg).1 q
    by_contra ne
    have := (binomial c).mul h.1 (isCompact_level _) (isCompact_level _) (one_notMem_level Q.ne') (one_notMem_level q.ne')
      (fun m => one_notMem_level (by positivity) (level_mul m)) two_pos (by simp +contextual [Flow.exp, two]) l
      (mul_inv_cancel₀ ((measureReal_ne_zero_iff (h.radon.level q.ne')).2 ne)).ge
    obtain ⟨r, a, prime, -, e⟩ := (isPrimePow_nat_iff (p ^ d * n)).1 <| by_contra fun no => by
      have z := atoms _ ⟨one_lt_mul (one_le_pow₀ p.2.one_le) one, no⟩
      rw [Nat.cast_mul, Real.log_mul (mod_cast pow_ne_zero _ p.2.ne_zero) (by positivity), Nat.cast_pow, Real.log_pow] at z
      norm_num [Measure.real, measure_mono_null level_mul z] at this
    obtain rfl := Nat.prime_eq_prime_of_dvd_pow p.2 prime ((dvd_pow_self _ nz).trans ⟨n, e⟩)
    obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow p.2).1 (Dvd.intro_left _ e.symm)
    have := near k
    simp only [Nat.cast_pow, Real.log_pow, ← mul_assoc, mul_lt_mul_iff_left₀ P] at this; norm_cast at this; omega
  refine (ENNReal.ofReal_pos.2 (div_pos pos three_pos)).not_ge (le_of_le_of_eq (le_iInf fun i => le_liminf_of_le (by isBoundedDefault) ?_) z)
  have cpt j := Z.isCompact_preimage_pos (show IsCompact (I i j) from isCompact_closedBall ..)
  have off j : 1 ∉ Z.pos ⁻¹' I i j := fun m => (near m).1.not_ge (by simp; positivity)
  have fin j := (h.radon.finite (cpt j) (subset_compl_singleton_iff.2 (off j))).ne
  have l' := (mul_inv_cancel₀ ((measureReal_ne_zero_iff (fin 0)).2 (h.pos k (fun z => one_notMem_level m.1.ne' (z ▸ e))
    ((Z.continuous_pos.continuousAt.eventually_mem (closedBall_mem_nhds _ (small i).1)).mono fun _ k _ => by simpa [I, e] using k)).ne')).ge
  generalize ((c.κ v).real (Z.pos ⁻¹' I i 0))⁻¹ = y at l'
  filter_upwards [eventually_ge_atTop 1, ((Real.tendsto_exp_atTop.comp top).const_div_atTop y).eventually (ge_mem_nhds (inv_pos.2 pos))] with j n le
  have sub : level Z (j * (d * Real.log p)) * Z.pos ⁻¹' I i 0 ⊆ Z.pos ⁻¹' I i j := mul_subset_iff.2 (by simp +contextual [I])
  have := (binomial c).mul h.1 (isCompact_level _) (cpt 0) (one_notMem_level (by positivity)) (off 0) (off j <| sub ·) (Real.exp_pos (j * (d * Real.log p)))
    (by simp +contextual [Flow.exp]) (le_level h.1 two l n) l'
  grw [show y / Real.exp _ ≤ _ from le] at this
  refine (ENNReal.ofReal_le_of_le_toReal (show _ ≤ (c.κ v).real (level Z (j * (d * Real.log p)) * Z.pos ⁻¹' I i 0) by field_simp at this ⊢; linarith)).trans (measure_mono_ae ?_)
  filter_upwards [ae_all_iff.2 fun n => eventually_imp_distrib_left.2 fun k => measure_eq_zero_iff_ae_notMem.1 (null i j n k)] with z k m
  exact ⟨sub m, fun ⟨n, e⟩ => k n (mem_of_eq_of_mem e (sub m)) e.symm⟩

variable (c) in
structure Over (p : Nat.Primes) (v : L.Place) : Prop extends c.IsLocal v (c.κ v) where
  length : Z.HasLength (c.stab v) (Real.log p)

variable (c)

theorem ae_over_level (p : Nat.Primes) (nz : j ≠ 0) : ∀ᵐ v, 0 < (c.κ v).real (level Z (j * Real.log p)) → Over c p v := by
  filter_upwards [c.isLocal, ae_no_period c p nz ⟨half_pos (log_pos p), half_lt_self (log_pos p)⟩] with v h no pos
  obtain ⟨u, (e : Z.pos u = _), m⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (ENNReal.toReal_pos_iff.1 pos).1.ne' (ae_restrict_of_ae h.ae_mem)
  obtain ⟨ℓ, l⟩ := exists_hasLength (c.isClosed_stab v) m (e ▸ mul_ne_zero (mod_cast nz) (log_pos p).ne') (no pos)
  obtain ⟨n, k⟩ := l.dvd u m; obtain ⟨q, rfl⟩ := exists_prime l
  exact ⟨h, prime_eq nz (e.symm.trans k) ▸ l⟩

theorem ae_over (p) : ∀ᵐ v, 0 < c.ord p v → Over c p v := by simpa [Curve.ord, log_pos] using ae_over_level c p one_ne_zero

theorem frequently_ord (p) : ∃ᵐ v, 0 < c.ord p v := fun h =>
  one_pos.not_ge ((integral_ord c p).ge.trans (integral_nonpos_of_ae (h.mono fun _ => le_of_not_gt)))

theorem exists_length_iff : (∃ v, Z.HasLength (c.stab v) ℓ) ↔ ∃ p : Nat.Primes, ℓ = Real.log p :=
  ⟨fun ⟨_, l⟩ => exists_prime l, fun ⟨p, e⟩ => ((frequently_ord c p).mp (ae_over c p)).exists.imp fun _ h => e ▸ h.length⟩

end GaussianFoundations.Crossings
