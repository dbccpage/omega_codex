import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.InfinitePrimes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Numbers
open MeasureTheory NumberField Real Polynomial

theorem exists_integral (a : Qbar) : ∃ S : Finset ℕ, ∀ v : AlgebraicPrime, v.p ∉ S → v.abs a ≤ 1 := by
  obtain ⟨m, m0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
  refine ⟨.range (m.natAbs + 1), fun v h => ?_⟩
  have p : v.p.Prime := v.zero_or_prime.resolve_left fun e => h (by simp [e])
  have := AlgebraicPrime.abs_le_one p i
  rwa [zsmul_eq_mul, map_mul, AlgebraicPrime.abs_intCast_eq_one p, one_mul] at this
  exact fun d => h (Finset.mem_range_succ_iff.2 (Nat.le_of_dvd (Int.natAbs_pos.2 m0) (Int.natCast_dvd.1 d)))

theorem simple_posLog (a : Qbar) : AlgebraicPrime.Simple fun v => log⁺ (v.abs a) :=
  ⟨(AlgebraicPrime.locConst_abs a).map _, (exists_integral a).imp fun _ h v m =>
    (posLog_eq_zero_iff _).2 ((abs_of_nonneg (v.abs.nonneg a)).trans_le (h v m))⟩

theorem integrable_log (a : Qbar) : Integrable fun v : AlgebraicPrime => log (v.abs a) := by
  have := (simple_posLog a).integrable.sub (simple_posLog a⁻¹).integrable
  simpa only [Pi.sub_def, map_inv₀, posLog_sub_posLog_inv] using this

theorem integral_log_mul {a b : Qbar} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∫ v : AlgebraicPrime, log (v.abs (a * b)) = (∫ v : AlgebraicPrime, log (v.abs a)) + ∫ v : AlgebraicPrime, log (v.abs b) := by
  rw [← integral_add (integrable_log a) (integrable_log b)]
  congr with v; rw [map_mul, log_mul (v.abs.ne_zero ha) (v.abs.ne_zero hb)]

theorem integral_log_nat (n : ℕ) : ∫ v : AlgebraicPrime, log (v.abs n) = 0 := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p n hp ih =>
    rcases eq_or_ne n 0 with rfl | n0; · simp
    rw [Nat.cast_mul, integral_log_mul (mod_cast hp.ne_zero) (mod_cast n0), ih, add_zero]
    have i (q : ℕ) : Integrable ({v : AlgebraicPrime | v.p = q}.indicator fun _ => log p) :=
      (integrableOn_const ((AlgebraicPrime.volume_over_le q).trans_lt ENNReal.one_lt_top).ne).integrable_indicator (AlgebraicPrime.measurableSet_p (· = q))
    have e (v : AlgebraicPrime) : log (v.abs p) = {v : AlgebraicPrime | v.p = 0}.indicator (fun _ => log p) v - {v : AlgebraicPrime | v.p = p}.indicator (fun _ => log p) v := by
      rcases v.zero_or_prime with h | h
      · have := AlgebraicPrime.abs_ratCast_infinite h p
        simp_all [hp.ne_zero.symm]
      · by_cases k : v.p = p
        · subst k; simp [AlgebraicPrime.abs_p h, h.ne_zero]
        · simp [AlgebraicPrime.abs_natCast_eq_one h (mt (Nat.prime_dvd_prime_iff_eq h hp).1 k), k, h.ne_zero]
    simp only [e]
    rw [integral_sub (i 0) (i p), integral_indicator_const _ (AlgebraicPrime.measurableSet_p (· = 0)),
      integral_indicator_const _ (AlgebraicPrime.measurableSet_p (· = p))]
    simp [Measure.real, AlgebraicPrime.volume_over (.inr hp), AlgebraicPrime.volume_over (.inl rfl)]

theorem integral_log_rat (q : ℚ) : ∫ v : AlgebraicPrime, log (v.abs q) = 0 := by
  rcases eq_or_ne q 0 with rfl | q0; · simp
  have h := integral_log_mul (a := q) (b := q.den) (mod_cast q0) (mod_cast q.den_ne_zero)
  rw [integral_log_nat, add_zero, show (q : Qbar) * q.den = q.num from mod_cast q.mul_den_eq_num] at h
  obtain ⟨n, e | e⟩ := q.num.eq_nat_or_neg <;> simpa [← h, e] using integral_log_nat n

theorem integral_log (a : Qbar) : ∫ v : AlgebraicPrime, log (v.abs a) = 0 := by
  rcases eq_or_ne a 0 with rfl | a0; · simp
  let K := IntermediateField.adjoin ℚ {a}
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) a)
  let x : K := IntermediateField.AdjoinSimple.gen ℚ a
  have x0 : x ≠ 0 := fun e => a0 (congrArg Subtype.val e)
  have n := Algebra.norm_eq_prod_embeddings ℚ Qbar x
  have h := integral_log_rat (Algebra.norm ℚ x)
  rw [← eq_ratCast (algebraMap ℚ Qbar), n] at h
  have e (v : AlgebraicPrime) : log (v.abs (∏ σ : K →ₐ[ℚ] Qbar, σ x)) = ∑ σ : K →ₐ[ℚ] Qbar, log (v.abs (σ x)) := by
    rw [map_prod, log_prod]; simp [x0]
  have c (σ : K →ₐ[ℚ] Qbar) : ∫ v : AlgebraicPrime, log (v.abs (σ x)) = ∫ v : AlgebraicPrime, log (v.abs a) := by
    let g : GalQ := AlgEquiv.ofBijective (σ.liftNormal Qbar) (AlgHom.normal_bijective ℚ Qbar Qbar _)
    have : σ x = g a := (σ.liftNormal_commutes Qbar x).symm
    rw [← integral_smul_eq_self (g := g)]; simp [this]
  simp only [e] at h
  rw [integral_finsetSum _ fun _ _ => integrable_log _] at h
  simpa [c, Module.finrank_pos.ne'] using h

theorem abs_pow_le {R : Type} [CommRing R] (w : AbsoluteValue R ℝ) (u : IsNonarchimedean w) (one : ∀ z, w z ≤ 1) {a b : R} (k : ℕ) {z}
    (hz : z ∈ Ideal.span {a, b} ^ k) : w z ≤ max (w a) (w b) ^ k := by
  induction k generalizing z with
  | zero => exact one z
  | succ k ih =>
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun y hy z hz => ?_) fun y z hy hz => (u y z).trans (max_le hy hz)
    obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.1 hz
    rw [map_mul, pow_succ]
    refine mul_le_mul (ih hy) ((u _ _).trans (max_le_max ?_ ?_)) (w.nonneg _) (by positivity) <;>
      exact (map_mul ..).trans_le (mul_le_of_le_one_left (w.nonneg _) (one _))

theorem finite_le_one {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (z : 𝓞 K) : w (z : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]; exact FinitePlace.norm_le_one K w.maximalIdeal z

theorem exists_principal {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)] {I : Ideal R}
    (h : I ∈ nonZeroDivisors _) : ∃ n ≠ 0, ∃ c : R, I ^ n = Ideal.span {c} := by
  have := pow_card_eq_one (x := ClassGroup.mk0 ⟨I, h⟩)
  rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at this
  exact ⟨_, Fintype.card_ne_zero, this.principal⟩

theorem one_le_max {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ n ≠ 0, ∃ a b : 𝓞 K, (b : K) ≠ 0 ∧ x ^ n = a / b ∧ ∀ w : FinitePlace K, 1 ≤ max (w (a : K)) (w (b : K)) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have b0 : (b : K) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  let I : Ideal (𝓞 K) := .span {a, b}
  have ma : a ∈ I := Ideal.subset_span (by simp)
  have mb : b ∈ I := Ideal.subset_span (by simp)
  have I0 : I ∈ nonZeroDivisors _ := mem_nonZeroDivisors_of_ne_zero fun e => nonZeroDivisors.ne_zero hb (by simpa [e] using mb)
  obtain ⟨n, n0, c, hc⟩ := exists_principal I0
  obtain ⟨a', ha⟩ := Ideal.mem_span_singleton.1 (hc.le (Ideal.pow_mem_pow ma n))
  obtain ⟨b', hb⟩ := Ideal.mem_span_singleton.1 (hc.le (Ideal.pow_mem_pow mb n))
  have ea : (a : K) ^ n = c * a' := by simpa using congrArg (algebraMap _ K) ha
  have eb : (b : K) ^ n = c * b' := by simpa using congrArg (algebraMap _ K) hb
  obtain ⟨c0, b1⟩ := mul_ne_zero_iff.1 (eb ▸ pow_ne_zero n b0)
  refine ⟨n, n0, a', b', b1, ?_, fun w => ?_⟩
  · change ((a : K) / b) ^ n = _
    rw [div_pow, ea, eb, mul_div_mul_left _ _ c0]
  obtain ⟨u, hu⟩ : ∃ u : AbsoluteValue (𝓞 K) ℝ, ∀ z, u z = w (z : K) :=
    ⟨w.1.comp (f := algebraMap (𝓞 K) K) RingOfIntegers.coe_injective, fun _ => rfl⟩
  have := abs_pow_le u (fun x y => by simp only [hu]; exact w.add_le (x : K) (y : K)) (fun z => (hu z).trans_le (finite_le_one w z))
    (a := a) (b := b) n (hc.ge (Ideal.mem_span_singleton_self c))
  simp only [hu] at this
  have p := FinitePlace.pos_iff (w := w) |>.2 c0
  rcases max_choice (w (a : K)) (w (b : K)) with e | e
  · rw [e, ← map_pow, ea, map_mul] at this; exact le_max_of_le_left ((le_mul_iff_one_le_right p).1 this)
  · rw [e, ← map_pow, eb, map_mul] at this; exact le_max_of_le_right ((le_mul_iff_one_le_right p).1 this)

theorem integral_infinite_le (K : IntermediateField ℚ Qbar) [NumberField K] {f : AlgebraicPrime → ℝ} (hf : Measurable f)
    (F : InfinitePlace K → ℝ) (h : ∀ (v : AlgebraicPrime) (w : InfinitePlace K), (∀ x : K, v.abs x = w x) → f v = F w) :
    ∫ v in {v : AlgebraicPrime | v.p = 0}, f v ≤ (∑ w : InfinitePlace K, w.mult * F w) / Module.finrank ℚ K := by
  classical
  have z : (AlgebraicPrime.base 0).p = 0 := AlgebraicPrime.base_p (.inl rfl)
  obtain ⟨e, he⟩ := AlgebraicPrime.exists_complex z
  have k := AlgebraicPrime.setIntegral_over (AlgebraicPrime.base 0) hf
  rw [z] at k
  rw [k, ← integral_inv_eq_self]
  obtain ⟨m, hm⟩ := Finite.exists_ge F
  obtain ⟨i, l⟩ := Abelian.Curves.integral_le_expect K e (F := fun φ => F (.mk φ) - m) fun _ => sub_nonneg.2 (hm _)
  have q (g : GalQ) : F (.mk ((e.comp g).comp (algebraMap K Qbar))) = f (g⁻¹ • AlgebraicPrime.base 0) := (h _ _ fun _ => he _).symm
  simp only [q] at i l
  rw [integral_sub (by simpa [Pi.add_def] using i.add (integrable_const m)) (integrable_const m), Finset.expect_sub_distrib] at l
  simp only [integral_const, probReal_univ, one_smul, Fintype.expect_const, sub_le_sub_iff_right] at l
  refine l.trans_eq ?_
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card, ← Finset.univ.sum_fiberwise' InfinitePlace.mk F]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq, Finset.sum_const, nsmul_eq_mul]

theorem integral_posLog_le (a : Qbar) : ∫ v : AlgebraicPrime, log⁺ (v.abs a) ≤ absLogHeight₁ a := by
  let K := IntermediateField.adjoin ℚ {a}
  have i : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral _
  have := IntermediateField.adjoin.finiteDimensional i
  have : NumberField K := {}
  let x : K := IntermediateField.AdjoinSimple.gen ℚ a
  have ht : absLogHeight₁ a = Height.logHeight₁ x / Module.finrank ℚ K := by
    rw [absLogHeight₁, absMulHeight₁]
    erw [dite_eq_left i]
    rw [log_rpow (Height.mulHeight₁_pos _), div_eq_inv_mul]; rfl
  obtain ⟨n, n0, r, s, s0, e, fin⟩ := one_le_max x
  have s1 : ((s : K) : Qbar) ≠ 0 := by simpa using s0
  have e' : a ^ n = (r : K) / ((s : K) : Qbar) := congrArg Subtype.val e
  let f (v : AlgebraicPrime) := n * log⁺ (v.abs a) + log (v.abs (s : K))
  have hf (v) : f v = log (max (v.abs (r : K)) (v.abs (s : K))) := by
    have p := v.abs.pos s1
    simp only [f]
    rw [← posLog_pow, ← map_pow, e', posLog_eq_log_max_one (v.abs.nonneg _), ← log_mul (by positivity) p.ne',
      max_mul_of_nonneg _ _ p.le, map_div₀, div_mul_cancel₀ _ p.ne', one_mul, max_comm]
  have i1 := (simple_posLog a).integrable.const_mul n
  have fi : Integrable f := i1.add (integrable_log _)
  have t : ∫ v, f v = n * ∫ v : AlgebraicPrime, log⁺ (v.abs a) := by
    rw [integral_add i1 (integrable_log _), integral_log, add_zero, integral_const_mul]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Nat.pos_of_ne_zero n0))
  rw [← t, ← integral_add_compl (AlgebraicPrime.measurableSet_p (· = 0)) fi, ht, ← mul_div_assoc, ← Height.logHeight₁_pow, e]
  refine add_le_of_le_of_nonpos ?_ (setIntegral_nonpos (AlgebraicPrime.measurableSet_p (· = 0)).compl fun v h => ?_)
  swap
  · have (z : 𝓞 K) : v.abs (z : K) ≤ 1 := AlgebraicPrime.abs_le_one (v.zero_or_prime.resolve_left h) (z.2.map (algebraMap K Qbar).toIntAlgHom)
    exact (hf v).trans_le (log_nonpos (by positivity) (max_le (this r) (this s)))
  refine (integral_infinite_le K ((AlgebraicPrime.locConst_abs a).map₂ (AlgebraicPrime.locConst_abs (s : K)) fun x y => n * log⁺ x + log y).measurable
    (fun w => log (max (w (r : K)) (w (s : K)))) fun v w h => (hf v).trans (by rw [h, h])).trans ?_
  gcongr
  have pos (w : InfinitePlace K) : 0 < max (w (r : K)) (w (s : K)) := lt_max_of_lt_right (w.pos_iff.2 s0)
  have sup (g : K → ℝ) : ⨆ i, g (![(r : K), s] i) = max (g r) (g s) :=
    eq_of_forall_ge_iff fun c => by simp [ciSup_le_iff (Set.finite_range _).bddAbove]
  simp only [← log_pow]
  rw [← log_prod fun w _ => (pow_pos (pos w) _).ne', Height.logHeight₁_div_eq_logHeight, Height.logHeight_eq_log_mulHeight]
  have pp := Finset.prod_pos fun w (_ : w ∈ Finset.univ) => pow_pos (pos w) w.mult
  refine log_le_log pp ?_
  rw [NumberField.mulHeight_eq fun h => s0 (congrFun h 1)]
  simp only [sup]
  exact le_mul_of_one_le_right pp.le (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fin)

end ShtukaTheory.Numbers
