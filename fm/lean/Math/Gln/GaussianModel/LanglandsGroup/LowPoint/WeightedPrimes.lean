import Gln.GaussianModel.LanglandsGroup.Profiles.Defs
import Gln.GaussianModel.Foundations.Motives.Crossings.ArithmeticHypothesis
import Gln.GaussianModel.Foundations.Motives.Crossings.Equidistribution
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.RegularDivisors

namespace LanglandsGroupTheory.Low
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs Filter Topology MeasureTheory Set
open GaussianFoundations.Motives.GaloisCurveConstruction (Divisible)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]

structure Weights where
  τ : L.Place → Z
  W : L.Place → ℝ
  nonneg (v) : 0 ≤ W v
  divisible {g} : IsBump g → Divisible fun v => g (τ v) * W v
  tendsto {g} : IsBump g → Tendsto (fun t => ∫ v, g (τ v * Z.real t) * W v) atTop (𝓝 (mass g))
  fermat {β χ Ψ} {k : ℕ} : IsBump β → IsBump χ → IsBump Ψ → Composes β χ Ψ → mass Ψ < k →
    excMod (fun v => χ (τ v) * W v) (c.kernel k Ψ) (c.kernel k β) = 0
  central {g} : IsBump g → (∀ u z, g (u * z) = g (z * u)) →
    ∃ (s : Finset Nat.Primes) (a : Nat.Primes → ℝ), (∀ p, 0 ≤ a p) ∧ (fun v => g (τ v) * W v) =ᵐ[volume] ∑ p ∈ s, a p • c.ord p

variable {g : Z → ℝ}

theorem exists_pos_le (k : HasCompactSupport g) : ∃ C, ∀ z, g z ≠ 0 → |Z.pos z| ≤ C :=
  (k.exists_bound_of_continuousOn Z.continuous_pos.continuousOn).imp fun _ h z n => h z (subset_tsupport _ n)

theorem finite_primes (k : HasCompactSupport g) : {p : Nat.Primes | ∃ z, Z.pos z = Real.log p ∧ g z⁻¹ ≠ 0}.Finite := by
  obtain ⟨C, h⟩ := exists_pos_le k
  refine ((finite_le_nat ⌊C.exp⌋₊).preimage Subtype.val_injective.injOn).subset fun p ⟨z, e, n⟩ => Nat.le_floor ?_
  have := h _ n
  rw [Z.pos_inv, abs_neg, e] at this
  exact (exp_log p).ge.trans (Real.exp_le_exp.2 (le_of_abs_le this))

variable {c} [Arith c]

theorem divisible_part {p f} (h : IsFrob c (ontoSelf Z) p f) (co : Continuous g) (n : ∀ z, 0 ≤ g z) :
    Divisible fun v => g (f v) * (Real.log p * c.ord p v) := fun t q => by
  have fin : c.κTotal (level Z (Real.log p)) ≠ ⊤ := by simp [show c.κTotal (level Z (Real.log p)) = _ by simpa using total_level c p one_ne_zero]
  obtain ⟨C, b⟩ := (isCompact_level (Z := Z) (Real.log p)).exists_bound_of_continuousOn (co.const_mul t).continuousOn
  obtain ⟨I, -, T⟩ := c.regular_κ (P := (level Z (Real.log p)).indicator fun z => t * g z) (indicator_nonneg fun z _ => mul_nonneg q (n z))
    ((Measure.integrableOn_of_bounded fin (co.const_mul t).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_level _) b)).integrable_indicator (measurableSet_level _))
  refine Motives.GaloisCurveConstruction.Regular.congr ⟨I, T⟩ ?_
  filter_upwards [h.eq, c.isLocal] with v e l
  rw [integral_indicator (measurableSet_level _), setIntegral_congr_ae (g := fun _ => t * g (f v)) (measurableSet_level _), setIntegral_const, ← log_mul_ord]
  · simp only [Pi.smul_apply, smul_eq_mul]; ring
  obtain z | z := (ord_nonneg c p v).eq_or_lt
  · have := log_mul_ord c p v
    rw [← z, mul_zero, eq_comm, measureReal_eq_zero_iff (l.radon.level (log_pos p).ne')] at this
    exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun _ a b => (a b).elim
  · exact l.ae_mem.mono fun θ m k => congrArg (t * g ·) (e z θ m k)

variable (c) in
theorem nonempty_weights (lie : Z.Lie) : Nonempty (Weights c) := by
  classical
  choose f meas pos frob using exists_frob c (ontoSelf Z)
  let good := {p | Unramified c (ontoSelf Z) p}
  have prime v : ∃ q, (∃ p, 0 < c.ord p v) → 0 < c.ord q v := by by_cases h : ∃ p, 0 < c.ord p v; exacts [h.imp fun _ k _ => k, ⟨⟨2, Nat.prime_two⟩, (h · |>.elim)⟩]
  choose P hP using prime
  have only : ∀ᵐ v, ∀ p ≠ P v, c.ord p v = 0 := (ae_all_iff.2 (ae_over c)).mono fun v h p n => by
    by_contra z
    have z := (ord_nonneg c p v).lt_of_ne' z
    exact n (prime_eq (n := 1) one_ne_zero (by simpa using hasLength_unique (h p z).length (h _ (hP v ⟨p, z⟩)).length))
  let W v := if P v ∈ good then Real.log (P v) / P v * c.ord (P v) v else 0
  have weight (p : Nat.Primes) : 0 ≤ Real.log p / p := div_nonneg (log_pos p).le (Nat.cast_nonneg _)
  have sum {g : Z → ℝ} (k : HasCompactSupport g) : ∃ s : Finset Nat.Primes, (∀ p ∈ s, p ∈ good) ∧ (∀ p ∉ s, p ∈ good → ∀ v, g (f p v)⁻¹ = 0) ∧
      (fun v => g (f (P v) v)⁻¹ * W v) =ᵐ[volume] ∑ p ∈ s, fun v => Real.log p / p * (c.ord p v * g (f p v)⁻¹) := by
    obtain ⟨s, e⟩ := ((finite_primes k).inter_of_left good).exists_finset
    have zero p (n : p ∉ s) (u : p ∈ good) v : g (f p v)⁻¹ = 0 := by_contra fun h => n ((e p).2 ⟨⟨_, pos p v, h⟩, u⟩)
    refine ⟨s, fun p m => ((e p).1 m).2, zero, only.mono fun v h => ?_⟩
    by_cases m : P v ∈ s
    · rw [Finset.sum_apply, Finset.sum_eq_single_of_mem _ m fun p _ n => by simp [h p n]]
      simp only [W, ite_eq_left ((e _).1 m).2]; ring
    · rw [Finset.sum_apply, Finset.sum_eq_zero fun p k => by simp [h p (ne_of_mem_of_not_mem k m)]]
      by_cases u : P v ∈ good <;> simp [W, u, zero _ m]
  refine ⟨⟨fun v => (f (P v) v)⁻¹, W, fun v => ite_nonneg (mul_nonneg (weight _) (ord_nonneg ..)) le_rfl, fun {g} b => ?_, fun {g} b => ?_,
    fun {β χ Ψ k} b x q co m => ?_, fun {g} b central => ?_⟩⟩
  · obtain ⟨s, u, -, e⟩ := sum b.compact
    refine .congr ?_ e.symm
    rw [← Finset.sum_coe_sort]
    refine .sum fun p => ((divisible_part (g := fun z => g z⁻¹) (frob p (u _ p.2)) (b.continuous.comp continuous_inv) fun _ => b.nonneg _).smul
      (a := (p.1.1 : ℝ)⁻¹) (by positivity)).congr (.of_forall fun v => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · have T := equidistributed (q := ontoSelf Z) (f := fun z => g z⁻¹) pos ((eventually_unramified c _ lie).mono frob) (b.continuous.comp continuous_inv)
      (b.compact.comp_homeomorph (.inv Z))
    rw [integral_inv_eq_self g] at T
    obtain ⟨C, bound⟩ := exists_pos_le b.compact
    refine T.congr' (((eventually_all_finite (eventually_unramified c (ontoSelf Z) lie)).2 fun p _ => eventually_gt_atTop (Real.log p + C)).mono fun t h => ?_)
    obtain ⟨s, -, zero, e⟩ := sum (g := fun z => g (z * Z.real t)) (b.compact.comp_homeomorph (.mulRight _))
    obtain ⟨B, le⟩ := b.compact.exists_bound_of_continuous b.continuous
    simp only [integral_congr_ae e, Finset.sum_apply, mul_inv_rev, Z.real_neg, inv_inv]
    rw [integral_finsetSum, tsum_eq_sum (s := s)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_const_mul, integral_withDensity_eq_integral_toReal_smul (measurable_ord c p).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (ord_nonneg c p _), smul_eq_mul]
    · intro p n
      suffices ∀ v, g ((f p v)⁻¹ * Z.real t) = 0 by simp [this]
      refine fun v => by_contra fun z => z (zero p n (by_contra fun u => ?_) v)
      have := le_of_abs_le (bound _ z)
      rw [Z.pos_mul, Z.pos_inv, pos, Z.pos_real] at this; linarith [h p u]
    · exact fun p _ => ((integrable_ord c p).mul_bdd (b.continuous.measurable.comp ((meas p).inv.mul_const _)).aestronglyMeasurable
        (.of_forall fun _ => le _)).const_mul _
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_all_iff.2 (ae_over c), ae_all_iff.2 fun p => eventually_imp_distrib_left.2 fun u => (frob p u).eq] with v o e
    by_cases z : χ (f (P v) v)⁻¹ * W v = 0
    · simp [z]
    have u : P v ∈ good := by_contra fun u => z (by simp [W, u])
    have p := (ord_nonneg c (P v) v).lt_of_ne' fun h => z (by simp [W, h])
    have h : 0 < χ (f (P v) v)⁻¹ := (x.nonneg _).lt_of_ne' (left_ne_zero_of_mul z)
    have le : mass β ≤ mass Ψ := mass_shift (φ := Ψ) (f (P v) v) ▸ mass_mono b.profile (q.isOpen.shift _).profile fun σ =>
      (le_or_gt (β σ) 0).elim (·.trans (q.nonneg _)) fun k => le_of_add_le_of_nonneg_left (co _ _ k h) (div_pos h (Z.exp_pos σ)).le
    refine (((o _ p).crosses b.isOpen q.isOpen (log_pos (P v)).ne' h.le fun θ m l σ k => ?_).of_le ?_).excessUpToDepth_kernel_eq_zero b.profile q.profile (le.trans_lt m)
    · rw [show θ = _ from e _ u p θ m l]; exact co _ _ k h
    · simp only [← log_mul_ord, exp_log, W, ite_eq_left u]; apply le_of_eq; ring
  · obtain ⟨s, u, -, e⟩ := sum b.compact
    choose! z conj using fun p (m : p ∈ s) => (frob p (u p m)).one_class (u p m)
    refine ⟨s, fun p => Real.log p / p * g (z p)⁻¹, fun p => mul_nonneg (weight p) (b.nonneg _), e.trans ?_⟩
    filter_upwards [(eventually_all_finset s).2 conj] with v h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun p m => ?_
    obtain k | k := (ord_nonneg c p v).eq_or_lt
    · simp [← k]
    obtain ⟨a, l⟩ := isConj_iff.1 (h p m k)
    rw [← l, conj_inv, central, inv_mul_cancel_left]; ring

end LanglandsGroupTheory.Low
