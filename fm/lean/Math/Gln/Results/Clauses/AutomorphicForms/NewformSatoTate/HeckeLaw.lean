import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.EquidistributedClasses
import Gln.Results.Clauses.EllipticCurves.SatoTate.Measures
import Gln.Results.Clauses.EllipticCurves.SatoTate.Portmanteau
import Mathlib.Probability.CDF

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Polynomial FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic Set Topology
open GeneralLinearForms.MainStatements₂ (PrimeSum Equidistributed)
open GeneralLinearForms.MainStatements₂.Classical2 (nm roots two Newforms Normal)
open GeneralLinearForms.MainStatements₂.Sato2 (avg twist)
open scoped ComplexConjugate Real

namespace MainClauses.ArithmeticGeometry.Law.Forms

theorem map_neg_density (g : ℝ → ENNReal) (even : ∀ t, g (-t) = g t) :
    ((volume.restrict (Icc (-1 : ℝ) 1)).withDensity g).map Neg.neg = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity g := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs, Measure.restrict_restrict (measurable_neg hs),
    Measure.restrict_restrict hs, ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb measurableEmbedding_neg g (s ∩ _)]
  simp [even]

theorem semicircle_neg : semicircle.map Neg.neg = semicircle := map_neg_density _ fun t => by rw [neg_sq]

theorem mixed_neg : mixed.map Neg.neg = mixed := by
  have : arcsineMeasure.map Neg.neg = arcsineMeasure := map_neg_density _ fun t => by rw [neg_sq]
  rw [mixed, Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_add _ _ measurable_neg, this, Measure.map_dirac' measurable_neg, neg_zero]

theorem semicircle_abs {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : (semicircle.map abs).real (Iic c) = 2 * ∫ t in (0 : ℝ)..(2 * c), √(4 - t ^ 2) / (2 * π) := by
  have := (st_measure.2.2.2.2.1 (-(2 * c)) (2 * c) (by linarith) (by linarith) (by linarith)).1
  have cont : Continuous fun t : ℝ => √(4 - t ^ 2) / (2 * π) := by fun_prop
  have e := intervalIntegral.integral_comp_neg (a := 0) (b := 2 * c) fun t : ℝ => √(4 - t ^ 2) / (2 * π)
  simp only [neg_sq, neg_zero] at e
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _), ← e, ← two_mul] at this
  rw [← this, map_measureReal_apply continuous_abs.measurable measurableSet_Iic]
  congr 1
  ext t
  simp [abs_le, neg_div]

theorem mixed_abs {f : ℝ → ℂ} (hf : Continuous f) (h : ℝ → ℂ) (e : ∀ r, h r = f (r / 2)) : (avg 2 h + avg 2 h + avg 0 h - h 2) / 2 = ∫ t, f t ∂mixed.map abs := by
  obtain ⟨⟨arc, -⟩, ⟨-, _, -⟩, ⟨-, s, -⟩, -⟩ := st_measure
  have c : Continuous fun t : ℝ => f |t| := hf.comp continuous_abs
  have n (t : ℝ) : ‖1 + Complex.exp (2 * π * t * Complex.I)‖ / 2 = |Real.cos (π * t)| := by
    have : 1 + Complex.exp (2 * π * t * Complex.I) = Complex.exp ((π * t : ℝ) * Complex.I) * (2 * Real.cos (π * t)) := by
      rw [Complex.ofReal_cos, Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, add_comm]
      push_cast
      ring_nf
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_real]
    simp
  have a0 : avg 0 h = ∫ t, f |t| ∂arcsineMeasure := by
    rw [← arc, integral_map Real.continuous_cos.aemeasurable c.aestronglyMeasurable, angles, integral_smul_measure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, ENNReal.toReal_ofReal (by positivity), avg, ite_eq_left rfl]
    simp only [e, n]
    simpa using intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun θ => f |Real.cos θ|) Real.pi_ne_zero
  have a2 : avg 2 h = (h 2 + f 0) / 2 := by
    simp [avg, Finset.sum_range_succ, e, one_add_one_eq_two]
  rw [integral_map continuous_abs.aemeasurable hf.aestronglyMeasurable, mixed, integral_smul_measure,
    integral_add_measure (integrable_dirac enorm_lt_top) (Three.integrable s c), integral_dirac, a0, a2]
  simp
  ring

section
variable {K : Type} [Field K] [NumberField K] {x y : HeightOneSpectrum (𝓞 K) → ℝ} {μ ν : Measure ℝ}

open NaturalPrimeMeans ProbabilityTheory in
theorem eq_of_density [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ∀ f : ℝ → ℂ, Continuous f → HasNaturalMean (fun v => f (x v)) (∫ t, f t ∂μ))
    (d : ∀ c, HasDensity (x ⁻¹' Iic c) (ν.real (Iic c))) : μ = ν := by
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun c => le_antisymm ?_ ?_)
  · refine ge_of_tendsto (((cdf ν).right_continuous c).mono Ioi_subset_Ici_self) (eventually_mem_nhdsWithin.mono fun e lt => ?_)
    rw [cdf_eq_real, cdf_eq_real]
    refine (measureReal_mono (Iic_subset_Iio.2 lt)).trans (le_of_forall_lt_imp_le_of_dense fun r hr => ?_)
    exact ge_of_tendsto (share_iff.1 (d e)) ((lower h isOpen_Iio hr).mono fun X hX => hX.le.trans (share_mono (preimage_mono Iio_subset_Iic_self) X))
  · rw [cdf_eq_real, cdf_eq_real]
    exact le_of_forall_gt_imp_ge_of_dense fun r hr => le_of_tendsto (share_iff.1 (d c)) ((upper h isClosed_Iic hr).mono fun X hX => hX.le)

theorem follows_congr (h : Follows x μ) (e : ∀ᶠ v in cofinite, x v = y v) (r : ∀ v, y v ∈ Icc (-1 : ℝ) 1) : Follows y μ :=
  ⟨h.probability, r, fun f c => (h.mean f c).congr (e.mono fun _ => congrArg f), fun a b => (h.density a b).congr (e.mono fun v m => by simp [m]),
    fun P => Three.primeSum_congr (h.error P) (e.mono fun v m => by simp only [m])⟩

theorem re_nonneg {a : HeightOneSpectrum (𝓞 K) → ℂ} {m : ℂ} (h : HasNaturalMean a m) (pos : ∀ᶠ v in cofinite, 0 ≤ (a v).re) : 0 ≤ m.re := by
  have := hasNaturalMean_iff_smallPrimes.1 (h.congr (b := fun v => if 0 ≤ (a v).re then a v else 0) (pos.mono fun v p => (ite_eq_left p).symm))
  refine ge_of_tendsto' ((Complex.continuous_re.tendsto m).comp this) fun X => ?_
  simp only [Function.comp, Complex.div_natCast_re, Complex.re_sum]
  refine div_nonneg (Finset.sum_nonneg fun v _ => ?_) (Nat.cast_nonneg _)
  split_ifs with p
  exacts [p, le_rfl]
end

theorem twist_zero (a : RamanujanSelberg.Pl ℚ → Multiset ℂ) : twist a 0 = a := funext fun v => by simp [twist, GeneralLinearForms.MainStatements₂.expImaginaryMul₂]

theorem real_of_unit {x y s : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (e : s ^ 2 = x * y) : ((x + y) / (2 * s)).im = 0 ∧ ‖s‖ = 1 := by
  have hs : ‖s‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).1 (by rw [← norm_pow, e, norm_mul, hx, hy, mul_one])
  have ne {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 := fun e => by simp [e] at h
  refine ⟨Complex.conj_eq_iff_im.1 ?_, hs⟩
  have := ne hx
  have := ne hy
  have := ne hs
  rw [map_div₀, map_add, map_mul, ← Complex.inv_eq_conj hx, ← Complex.inv_eq_conj hy, ← Complex.inv_eq_conj hs, map_ofNat]
  field_simp
  linear_combination (x + y) * e

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {b : ℕ → ℂ} {p : ℕ}

theorem chi_ne (hp : p.Prime) (no : ¬p ∣ N) : χ p ≠ 0 := (((ZMod.isUnit_prime_iff_not_dvd hp).2 no).map χ).ne_zero

theorem roots_eq (hp : p.Prime) (no : ¬p ∣ N) : roots χ b p = two (b p) (χ p) := Multiset.filter_eq_self.2 fun _ hz e =>
  chi_ne hp no ((Elliptic.Rational.two_spec (b p) (χ p)).2.1.symm.trans (Multiset.prod_eq_zero (e ▸ hz)))

variable (nf : GeneralLinearForms.MainStatements₂.Classical2.Newforms) {κ f e η} (h : Normal κ χ f b e η)
include nf h

theorem good (hp : p.Prime) (no : ¬p ∣ N) {s : ℂ} (hs : s ^ 2 = χ p) : (b p / (2 * s)).im = 0 ∧ ‖s‖ = 1 ∧ ‖b p‖ ≤ 2 := by
  have u := (nf.table κ N χ f b e η h).2 p hp no
  obtain ⟨x, y, t, d, r⟩ := Newform.two_eq (b p) (χ p)
  rw [roots_eq hp no, r] at u
  have hx := u x (by simp)
  have hy := u y (by simp)
  rw [← t]
  exact and_assoc.1 ⟨real_of_unit hx hy (hs.trans d.symm), (norm_add_le _ _).trans (by rw [hx, hy, one_add_one_eq_two])⟩

theorem bound (hp : p.Prime) : ‖b p‖ ≤ 2 ∧ (χ = 1 → (b p).im = 0) := by
  by_cases d : p ∣ N
  · have m : p ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hp, d, h.pos.ne'⟩
    have u := (nf.table κ N χ f b e η h).1 p m
    have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.one_lt
    have : NeZero N := ⟨h.pos.ne'⟩
    split_ifs at u with c c'
    · refine ⟨by rw [u]; exact one_le_two, fun one => ((hp.factorization_pos_of_dvd h.pos.ne' d).ne' ?_).elim⟩
      rw [c, one, DirichletCharacter.conductor_one]
      simp
    · have n := χ.primitiveCharacter.norm_le_one p
      rw [← u, norm_mul, norm_pow, Complex.norm_natCast] at n
      refine ⟨by nlinarith [norm_nonneg (b p), sq_nonneg (‖b p‖ - 1)], fun one => ?_⟩
      subst one
      rw [DirichletCharacter.primitiveCharacter_one, MulChar.one_apply (by rw [DirichletCharacter.conductor_one]; exact isUnit_of_subsingleton _)] at u
      have a := congrArg Complex.re u
      have i := congrArg Complex.im u
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im] at a i
      have z : (b p).re * (b p).im = 0 := mul_left_cancel₀ (zero_lt_one.trans p1).ne' (by linear_combination i / 2)
      refine (mul_eq_zero.1 z).resolve_left fun r => ?_
      rw [r] at a
      nlinarith [mul_self_nonneg (b p).im]
    · simp [u]
  · refine ⟨(good nf h hp d (Complex.cpow_nat_inv_pow _ two_ne_zero)).2.2, fun one => ?_⟩
    have := (good nf h hp d (s := 1) (by rw [one, MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd hp).2 d), one_pow])).1
    simpa using this

theorem eigenvalue_spec {s : ℂ → ℂ} (hs : ∀ c, s c ^ 2 = c) : (∀ v, (eigenvalue χ b s v).im = 0 ∧ |(eigenvalue χ b s v).re| ≤ 1 ∧
    (¬nm v ∣ N → |(eigenvalue χ b s v).re| = ‖b (nm v)‖ / 2)) ∧ ∃ S : ℂ[X], ∀ a, S.eval (χ a) = (2 * s (χ a))⁻¹ := by
  have : NeZero N := ⟨h.pos.ne'⟩
  refine ⟨fun v => ?_, (exists_polynomial (finite_range χ) fun c => (2 * s c)⁻¹).imp fun S hS a => hS _ ⟨a, rfl⟩⟩
  by_cases d : nm v ∣ N
  · have z : χ (nm v) = 0 := χ.map_nonunit (by rwa [ZMod.isUnit_prime_iff_not_dvd (prime_placeNorm₂ v), not_not])
    simp [eigenvalue, z, pow_eq_zero_iff two_ne_zero |>.1 (hs 0), d]
  · obtain ⟨i, n, le⟩ := good nf h (prime_placeNorm₂ v) d (hs _)
    have a : |(eigenvalue χ b s v).re| = ‖b (nm v)‖ / 2 := by
      rw [eigenvalue, Complex.abs_re_eq_norm.2 i, norm_div, norm_mul, n]
      simp
    exact ⟨i, by rw [a]; linarith, fun _ => a⟩

theorem heckeLaw {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] {g : RamanujanSelberg.Pl ℚ → Γ} (equi : Equidistributed g)
    (T : Γ →* Matrix (Fin 2) (Fin 2) ℂ) (hT : Continuous T) (val : ∀ᶠ v in cofinite, (T (g v)).trace = b (nm v) ∧ (T (g v)).det = χ (nm v)) (neg : ∃ y, T y = -1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (even : μ.map Neg.neg = μ) (supp : μ (Icc (-1) 1)ᶜ = 0) (atom : ∀ t ≠ 0, μ {t} = 0)
    (zero : μ {0} = 0 ∨ HasDensity {v : RamanujanSelberg.Pl ℚ | b (nm v) = 0} (μ.real {0}))
    (mean : ∀ f : ℝ → ℂ, Continuous f → HasNaturalMean (fun v : RamanujanSelberg.Pl ℚ => f (‖b (nm v)‖ / 2)) (∫ t, f t ∂μ.map abs)) : HeckeLaw χ b μ := by
  borelize Γ
  obtain ⟨ν, _, _⟩ := Indep.exists_haar Γ
  obtain ⟨n, hn⟩ := neg
  have signed (s : ℂ → ℂ) (hs : ∀ c, s c ^ 2 = c) : Follows (fun v => (eigenvalue χ b s v).re) μ := by
    obtain ⟨spec, S, hS⟩ := eigenvalue_spec nf h hs
    have ev : ∀ᶠ v in cofinite, S.eval (T (g v)).det * (T (g v)).trace = eigenvalue χ b s v := val.mono fun v m => by
      rw [m.1, m.2, hS, eigenvalue, div_eq_inv_mul]
    have law (F : ℂ → ℂ) (c : Continuous F) : HasNaturalMean (fun v => F (eigenvalue χ b s v)) (∫ y, F (S.eval (T y).det * (T y).trace) ∂ν) :=
      (mean_trace_det ν equi T hT (fun a => F (S.eval a.2 * a.1)) (c.comp ((S.continuous.comp continuous_snd).mul continuous_fst))).congr (ev.mono fun _ => congrArg F)
    have m (f : ℝ → ℂ) (c : Continuous f) : HasNaturalMean (fun v => f (eigenvalue χ b s v).re) (∫ t, f t ∂μ) := by
      have c' : Continuous fun t => f (-t) := c.comp continuous_neg
      have a := law _ (c.comp Complex.continuous_re)
      have a' := law _ (c'.comp Complex.continuous_re)
      rw [← integral_mul_left_eq_self _ n] at a'
      have e := mean _ (c.add c')
      have ab (t : ℝ) : f |t| + f (-|t|) = f t + f (-t) := by rcases abs_choice t with r | r <;> simp [r, add_comm]
      have i : ∫ t, f (-t) ∂μ = ∫ t, f t ∂μ := by rw [← integral_map measurable_neg.aemeasurable c.aestronglyMeasurable, even]
      rw [integral_map continuous_abs.aemeasurable (c.add c').aestronglyMeasurable] at e
      simp only [Pi.add_apply, ab] at e
      rw [integral_add (Three.integrable supp c) (Three.integrable supp c'), i] at e
      convert (((a.add (a'.const_mul (-1))).add e).const_mul (1 / 2)).congr (b := fun v => f (eigenvalue χ b s v).re) ((eventually_not_dvd h.pos).mono fun v d => ?_) using 1
      · simp only [Function.comp, map_mul, hn, neg_one_mul, Matrix.det_neg, Matrix.trace_neg, Fintype.card_fin, even_two.neg_one_pow, one_mul, mul_neg, Complex.neg_re, neg_neg]
        ring
      · simp only [Function.comp, ← (spec v).2.2 d, ab]
        ring
    have re (v) : ((eigenvalue χ b s v).re : ℂ) = eigenvalue χ b s v := Complex.ext rfl (spec v).1.symm
    refine ⟨inferInstance, fun v => abs_le.1 (spec v).2.1, m, fun x y => (st_density ℚ _ μ m).2 x y fun t _ => ?_, fun P => ?_⟩
    · obtain rfl | ne := eq_or_ne t 0
      · exact zero.imp_right fun z => ⟨_, z, .of_forall fun v (z : b (nm v) = 0) => by simp [eigenvalue, z]⟩
      · exact .inl (atom t ne)
    · have a := m _ (P.continuous.comp Complex.continuous_ofReal)
      simp only [Function.comp, re] at a ⊢
      rw [tendsto_nhds_unique a (law _ P.continuous)]
      have := (good_polynomial ν equi T hT 1 P S).2
      simp only [eval_one, one_mul] at this
      exact Three.primeSum_congr this (ev.mono fun v m => by simp only [m])
  have := Measure.isProbabilityMeasure_map (μ := μ) continuous_abs.aemeasurable
  refine ⟨fun one => ⟨fun p hp => (bound nf h hp).2 one, follows_congr (signed _ fun c => Complex.cpow_nat_inv_pow c two_ne_zero)
    ((eventually_not_dvd h.pos).mono fun v d => ?_) fun v => ?_⟩, fun s hs => ⟨fun v => ((eigenvalue_spec nf h hs).1 v).1, signed s hs⟩, mean,
    fun x y => (st_density ℚ _ _ mean).2 x y fun t _ => ?_⟩
  · rw [eigenvalue, one, MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd (prime_placeNorm₂ v)).2 d)]
    simp
  · have := abs_le.1 ((Complex.abs_re_le_norm _).trans (bound nf h (prime_placeNorm₂ v)).1)
    constructor <;> linarith [this.1, this.2]
  · rw [Measure.real, Measure.map_apply continuous_abs.measurable (measurableSet_singleton t)]
    obtain rfl | ne := eq_or_ne t 0
    · rw [show abs ⁻¹' {(0 : ℝ)} = {0} by ext; simp]
      exact zero.imp_right fun z => ⟨_, z, .of_forall fun v (z : b (nm v) = 0) => by simp [z]⟩
    · exact .inl (measure_mono_null (t := {t} ∪ {-t}) (fun r (m : |r| = t) => eq_or_eq_neg_of_abs_eq m) (measure_union_null (atom t ne) (atom _ (neg_ne_zero.2 ne))))

end MainClauses.ArithmeticGeometry.Law.Forms
