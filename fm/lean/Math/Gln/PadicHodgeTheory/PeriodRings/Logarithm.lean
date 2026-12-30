import Gln.PadicHodgeTheory.PeriodRings.DeRhamPeriodRing

open WittVector
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime]

section
open Polynomial

def logSum {A : Type} [CommRing A] (q : ℚ_[p] →+* A) (m : ℕ) (x : A) : A :=
  ∑ n ∈ Finset.range m, q ((-1) ^ n / (n + 1 : ℚ_[p])) * x ^ (n + 1)

theorem map_logSum {A B : Type} [CommRing A] [CommRing B] (q : ℚ_[p] →+* A) (f : A →+* B) (m : ℕ)
    (x : A) : f (logSum q m x) = logSum (f.comp q) m (f x) := by
  simp [logSum]

theorem derivative_logSum {A : Type} [CommRing A] (q : ℚ_[p] →+* A) (m : ℕ) (f : A[X]) :
    (1 + f) * derivative (logSum (C.comp q) m f) = (1 - (-f) ^ m) * derivative f := by
  induction m with
  | zero => simp [logSum]
  | succ m ih =>
    have h : C (q ((-1) ^ m / (m + 1))) * C ((m + 1 : ℕ) : A) = (-1) ^ m := by
      rw [← map_natCast q, ← map_mul, ← map_mul, Nat.cast_succ, div_mul_cancel₀ _ (by norm_cast)]
      simp
    rw [logSum, Finset.sum_range_succ, derivative_add, mul_add, ← logSum, ih, RingHom.comp_apply,
      derivative_C_mul, derivative_pow, Nat.add_sub_cancel, neg_pow f, neg_pow f]
    linear_combination (1 + f) * f ^ m * derivative f * h

theorem logSum_mul {A : Type} [CommRing A] (q : ℚ_[p] →+* A) {I : Ideal A} {m : ℕ}
    (hI : I ^ (m + 1) = ⊥) {a b : A} (ha : a ∈ I) (hb : b ∈ I) :
    logSum q m ((1 + a) * (1 + b) - 1) = logSum q m a + logSum q m b := by
  let _ : Algebra ℚ A := (q.comp (algebraMap ℚ _)).toAlgebra
  have := IsAddTorsionFree.of_module_rat A
  have hz : ∀ z ∈ I.map (C : A →+* A[X]), C b * z ^ m = 0 := fun z hz => by
    have := Ideal.mul_mem_mul (Ideal.mem_map_of_mem C hb) (Ideal.pow_mem_pow hz m)
    rwa [← pow_succ', ← Ideal.map_pow, hI, Ideal.map_bot] at this
  have hu : ∀ z ∈ I.map (C : A →+* A[X]), IsUnit (1 + z) := fun z hz => by
    refine IsNilpotent.isUnit_one_add ⟨m + 1, ?_⟩
    have := Ideal.pow_mem_pow hz (m + 1)
    rwa [← Ideal.map_pow, hI, Ideal.map_bot] at this
  have hf : C b * X ∈ I.map C := Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C hb)
  have hg : C a + (1 + C a) * (C b * X) ∈ I.map C :=
    add_mem (Ideal.mem_map_of_mem C ha) (Ideal.mul_mem_left _ _ hf)
  have h1 := derivative_logSum q m (C b * X)
  have h2 := derivative_logSum q m (C a + (1 + C a) * (C b * X))
  have h3 : derivative (logSum (C.comp q) m (C a + (1 + C a) * (C b * X)) -
      logSum (C.comp q) m (C b * X)) = 0 := by
    rw [← (hu _ hg).mul_right_eq_zero, derivative_sub]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_one] at h1 h2
    linear_combination h2 - (1 + C a) * h1 - (1 + C a) * hz _ (neg_mem hg) +
      (1 + C a) * hz _ (neg_mem hf)
  obtain ⟨c, hc⟩ : ∃ c, _ = C c := ⟨_, eq_C_of_derivative_eq_zero h3⟩
  have h4 : ∀ x, logSum q m (a + (1 + a) * (b * x)) - logSum q m (b * x) = c := fun x => by
    have := congrArg (evalRingHom x) hc
    have hq : (evalRingHom x).comp (C.comp q) = q := by ext; simp
    rw [map_sub, map_logSum, map_logSum, hq] at this
    simpa only [coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, eval_one] using this
  have h5 := (h4 1).trans (h4 0).symm
  rw [show (1 + a) * (1 + b) - 1 = a + (1 + a) * (b * 1) by ring, eq_add_of_sub_eq h5]
  simp [logSum]

theorem norm_one_sub_pow {C : Type} [NormedField C] [IsUltrametricDist C] [CharZero C] {k : ℕ}
    {z : C} (hz : IsPrimitiveRoot z (p ^ (k + 1))) :
    ‖1 - z‖ ^ (p ^ k * (p - 1)) = ‖(p : C)‖ := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have le : ∀ {x y : C}, IsPrimitiveRoot x (p ^ (k + 1)) → IsPrimitiveRoot y (p ^ (k + 1)) →
      ‖1 - y‖ ≤ ‖1 - x‖ := fun {x y} hx hy => by
    obtain ⟨i, -, rfl⟩ := hx.eq_pow_of_pow_eq_one hy.pow_eq_one
    have h1 : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) (NeZero.ne _)).1
      (by rw [← norm_pow, hx.pow_eq_one, norm_one])
    rw [← mul_neg_geom_sum, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_)
    rw [norm_pow, h1, one_pow]
  rw [← eval_one_cyclotomic_prime_pow (R := C) k, cyclotomic_eq_prod_X_sub_primitiveRoots hz,
    eval_prod, norm_prod, ← Nat.totient_prime_pow_succ hp, ← hz.card_primitiveRoots,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun y hy => ?_
  have hy := isPrimitiveRoot_of_mem_primitiveRoots hy
  simpa using (le hy hz).antisymm (le hz hy)

end

theorem exists_roots (C : Type) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ c : ℕ → C, (∀ n, c (n + 1) ^ p = c n) ∧ ∀ n, IsPrimitiveRoot (c n) (p ^ n) := by
  have hp : p.Prime := Fact.out
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C p
  choose r hr using fun x : C => IsAlgClosed.exists_pow_nat_eq x hp.pos
  have h1 : ∀ n, r^[n] z ^ p ^ n = z := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', pow_succ', pow_mul, hr, ih]
  refine ⟨fun n => r^[n] z ^ p, fun n => by simp only [Function.iterate_succ_apply', hr],
    fun n => ?_⟩
  have h2 : orderOf (r^[n] z) = p ^ (n + 1) := orderOf_eq_prime_pow
    (by rw [h1]; exact hz.ne_one hp.one_lt) (by rw [pow_succ, pow_mul, h1, hz.pow_eq_one])
  exact (h2 ▸ IsPrimitiveRoot.orderOf (r^[n] z)).pow (pow_pos hp.pos _) (pow_succ' p n)

variable {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]

theorem isLog_iff {y l : DeRhamPeriodRingPlus₂ p R} :
    IsLog p R y l ↔ ∀ m, l - logSum (qp p R) m (y - 1) ∈ fil p R (m + 1) := Iff.rfl

theorem IsLog.unique {y l l' : DeRhamPeriodRingPlus₂ p R} (h : IsLog p R y l) (h' : IsLog p R y l') : l = l' := by
  refine sub_eq_zero.1 (eq_zero_of_mem_fil fun m => fil_anti m.le_succ ?_)
  simpa using sub_mem (h m) (h' m)

theorem IsLog.mem_fil {y l : DeRhamPeriodRingPlus₂ p R} (h : IsLog p R y l) : y - 1 ∈ fil p R 1 := by
  simpa using sub_mem (h 0) (fil_anti one_le_two (h 1))

theorem iota_mem_pdEnv (a : Ainf p R) : iota p R a ∈ pdEnv p R :=
  Subring.subset_closure (.inl ⟨a, rfl⟩)

theorem pdEnv_le_Acris {x : DeRhamPeriodRingPlus₂ p R} (h : x ∈ pdEnv p R) : x ∈ Acris p R :=
  ⟨fun _ => x, fun _ => h, fun _ => ⟨0, zero_mem _, by simp⟩,
    fun _ _ => .of_forall fun _ => ⟨0, by simp⟩⟩

theorem padicInt_mem_range_iota (x : ℤ_[p]) : ∃ a, iota p R a = qp p R x := ⟨_, (qp_coe_eq_zp x).symm⟩

variable (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [CharZero C] [Algebra R C] [IsC p R C]

include C

theorem mul_mem_fil {x y : DeRhamPeriodRingPlus₂ p R} {m n : ℕ} (hx : x ∈ fil p R m) (hy : y ∈ fil p R n) :
    x * y ∈ fil p R (m + n) := by
  rw [fil_eq_pow C] at hx hy ⊢
  exact pow_add (fil p R 1) m n ▸ Ideal.mul_mem_mul hx hy

theorem pow_mem_fil {x : DeRhamPeriodRingPlus₂ p R} (hx : x ∈ fil p R 1) (n : ℕ) : x ^ n ∈ fil p R n := by
  rw [fil_eq_pow C]
  exact Ideal.pow_mem_pow hx n

theorem exists_isLog {y : DeRhamPeriodRingPlus₂ p R} (h : y - 1 ∈ fil p R 1) :
    ∃ w, IsUnit w ∧ IsLog p R y (w * (y - 1)) := by
  obtain ⟨w, hw⟩ := exists_fil_lim
    (fun m => ∑ n ∈ Finset.range m, qp p R ((-1) ^ n / (n + 1 : ℚ_[p])) * (y - 1) ^ n) fun m => by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
      exact Ideal.mul_mem_left _ _ (pow_mem_fil C h m)
  refine ⟨w, isUnit_of_not_mem_fil C fun h0 => ?_, fun m => ?_⟩
  · have := sub_mem h0 (hw 1)
    simp [mem_fil_one (C := C)] at this
  · simpa only [sub_mul w, Finset.sum_mul, mul_assoc, ← pow_succ] using mul_mem_fil C (hw m) h

theorem existsUnique_isLog (y : DeRhamPeriodRingPlus₂ p R) : y - 1 ∈ fil p R 1 ↔ ∃! l, IsLog p R y l :=
  ⟨fun h => (exists_isLog C h).elim fun _ hw => ⟨_, hw.2, fun _ h' => h'.unique hw.2⟩,
    fun ⟨_, h, _⟩ => h.mem_fil⟩

theorem IsLog.mul {y y' l l' : DeRhamPeriodRingPlus₂ p R} (h : IsLog p R y l) (h' : IsLog p R y' l') :
    IsLog p R (y * y') (l + l') := by
  refine isLog_iff.2 fun m => ?_
  let π := Ideal.Quotient.mk (fil p R (m + 1))
  have hI : (fil p R 1).map π ^ (m + 1) = ⊥ := by
    rw [← Ideal.map_pow, ← fil_eq_pow C, Ideal.map_quotient_self]
  have := logSum_mul (π.comp (qp p R)) hI (Ideal.mem_map_of_mem π h.mem_fil)
    (Ideal.mem_map_of_mem π h'.mem_fil)
  rw [← map_logSum, ← map_logSum, ← Ideal.Quotient.eq.2 (isLog_iff.1 h m),
    ← Ideal.Quotient.eq.2 (isLog_iff.1 h' m)] at this
  rw [← Ideal.Quotient.eq, map_add, ← this, map_logSum]
  simp [π]

theorem IsLog.pow {y l : DeRhamPeriodRingPlus₂ p R} (h : IsLog p R y l) (n : ℕ) :
    IsLog p R (y ^ n) (n * l) := by
  induction n with
  | zero => exact fun m => by simp
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_one_mul] using ih.mul C h

theorem IsLog.associated {y l : DeRhamPeriodRingPlus₂ p R} (h : IsLog p R y l) : Associated l (y - 1) := by
  obtain ⟨w, hw, h'⟩ := exists_isLog C h.mem_fil
  rw [h.unique h']
  exact associated_unit_mul_left _ _ hw

theorem IsLog.mem_Acris {a : Ainf p R} {l : DeRhamPeriodRingPlus₂ p R} (h : IsLog p R (iota p R a) l) :
    l ∈ Acris p R := by
  have ha : a - 1 ∈ kerTheta p R := by
    rw [← pow_one (kerTheta p R), ← iota_mem_fil C, map_sub, map_one]
    exact h.mem_fil
  have term : ∀ n : ℕ, ∃ e ∈ pdEnv p R, qp p R ((-1) ^ n / (n + 1 : ℚ_[p])) *
      (iota p R a - 1) ^ (n + 1) = n.factorial * e := fun n => by
    have h0 : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    refine ⟨(-1) ^ n * (qp p R ((n + 1).factorial : ℚ_[p])⁻¹ * (iota p R a - 1) ^ (n + 1)),
      mul_mem (pow_mem (neg_mem (one_mem _)) _)
        (Subring.subset_closure (.inr ⟨_, ha, n + 1, ?_⟩)), ?_⟩
    · rw [← mul_assoc, ← map_natCast (qp p R), ← map_mul, mul_inv_cancel₀ h0]
      simp
    · have : (-1) ^ n / (n + 1 : ℚ_[p]) =
          n.factorial * ((-1) ^ n * ((n + 1).factorial : ℚ_[p])⁻¹) := by
        have : (n.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      simp only [this, map_mul, map_natCast, map_pow, map_neg, map_one, mul_assoc]
  choose e he hterm using term
  have hp : p.Prime := Fact.out
  refine ⟨fun k => logSum (qp p R) (p ^ k) (iota p R a - 1), fun k => ?_, fun k => ?_,
    fun m N => ?_⟩
  · exact sum_mem fun n _ => hterm n ▸ mul_mem (natCast_mem _ _) (he n)
  · refine ⟨∑ n ∈ Finset.Ico (p ^ k) (p ^ (k + 1)), (n.factorial / p ^ k : ℕ) * e n,
      sum_mem fun n _ => mul_mem (natCast_mem _ _) (he n), ?_⟩
    simp only [logSum]
    rw [← Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right hp.pos k.le_succ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hterm, ← mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul, Nat.mul_div_cancel'
      (Nat.dvd_factorial (pow_pos hp.pos k) (Finset.mem_Ico.1 hn).1)]
  · filter_upwards [Filter.eventually_ge_atTop m] with k hk
    have : m ≤ p ^ k + 1 := by have := Nat.lt_pow_self (n := k) hp.one_lt; omega
    exact ⟨0, by simpa using fil_anti this (isLog_iff.1 h _)⟩

theorem teichmuller_mem_fil {η : PreTilt R p} :
    iota p R (teichmuller p η) - 1 ∈ fil p R 1 ↔ sharp p R C η = 1 := by
  rw [mem_fil_one (C := C), map_sub, map_one, thetaP_iota, sub_eq_zero]
  rfl

theorem exists_log_teichmuller {η : PreTilt R p} (h : sharp p R C η = 1) :
    ∃ l ∈ Acris p R, IsLog p R (iota p R (teichmuller p η)) l :=
  (exists_isLog C ((teichmuller_mem_fil C).2 h)).elim fun _ hw => ⟨_, hw.2.mem_Acris C, hw.2⟩

theorem exists_mul_of_sharp_eq {x y : PreTilt R p} (h : sharp p R C x = sharp p R C y)
    (h0 : sharp p R C y ≠ 0) : ∃ η, sharp p R C η = 1 ∧ x = y * η := by
  obtain ⟨η, rfl⟩ := dvd_of_norm_sharp_le (C := C) (congrArg norm h).le
  exact ⟨η, by rwa [map_mul, mul_eq_left₀ h0] at h, rfl⟩

theorem kerTheta_eq_span_geom {ε : PreTilt R p} (h : IsPrimitiveRoot (sharp p R C ε) (p ^ 2)) :
    kerTheta p R = Ideal.span {∑ i ∈ Finset.range p, teichmuller p (ε ^ p) ^ i} := by
  have hp : p.Prime := Fact.out
  have hr := norm_one_sub_pow h
  have hp0 : 0 < ‖(p : C)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hp1 : ‖(p : C)‖ < 1 := IsC.norm_p R
  have he : 1 < p ^ 1 * (p - 1) := by
    have := hp.two_le
    rw [pow_one]
    exact lt_of_lt_of_le this (Nat.le_mul_of_pos_right _ (by omega))
  have hlt : ‖(p : C)‖ < ‖1 - sharp p R C ε‖ := by
    by_contra! h
    have := (pow_le_pow_left₀ (norm_nonneg _) h _).trans_lt (pow_lt_self_of_lt_one₀ hp0 hp1 he)
    exact this.ne hr
  have hy : ‖sharp p R C (1 - ε)‖ = ‖1 - sharp p R C ε‖ := by
    have := norm_theta_sub_sharp (C := C) (1 - teichmuller p ε)
    rw [← constantCoeff_apply, map_sub, map_sub, map_one, map_one, constantCoeff_apply,
      teichmuller_coeff_zero] at this
    rw [← norm_neg]
    exact (IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (lt_max_of_lt_left (sub_eq_add_neg (1 - sharp p R C ε) _ ▸ this.trans_lt hlt))).symm
  refine kerTheta_eq_span (C := C) (by
    simpa using! (h.pow (pow_pos hp.pos 2) (sq p)).geom_sum_eq_zero hp.one_lt) ?_
  have h1 : 1 - ε ^ p = (1 - ε) ^ p := by rw [sub_pow_char, one_pow]
  have h0 : 1 - (ε ^ p) ^ p = (1 - ε ^ p) ^ p := by rw [sub_pow_char, one_pow]
  have := congrArg constantCoeff (geom_sum_mul_neg (teichmuller p (ε ^ p)) p)
  rw [← map_pow] at this
  simp only [map_mul, map_sub, map_one, constantCoeff_apply, teichmuller_coeff_zero] at this
  have := congrArg (fun x => ‖sharp p R C x‖) this
  simp only [h0] at this
  simp only [h1, map_mul, map_pow (sharp p R C), norm_mul, norm_pow, hy] at this
  refine mul_right_cancel₀ (pow_pos (hp0.trans hlt) p).ne' ?_
  rw [this, ← hr, ← pow_mul, ← pow_add, pow_one, ← Nat.mul_succ, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hp.pos]

theorem exists_eps : ∃ (ε : ℕ → PreTilt R p) (t : DeRhamPeriodRingPlus₂ p R), (∀ n, ε (n + 1) ^ p = ε n) ∧
    (∀ n, IsPrimitiveRoot (sharp p R C (ε n)) (p ^ n)) ∧ ε 0 ≠ 1 ∧
    IsLog p R (iota p R (teichmuller p (ε 0))) t ∧ fil p R 1 = Ideal.span {t} := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc, hprim⟩ := exists_roots (p := p) C
  have c0 : c 0 = 1 := by simpa using hprim 0
  have c1 : IsPrimitiveRoot (c 1) p := by simpa using hprim 1
  obtain ⟨ε, hε⟩ := exists_sharp_roots (p := p) (R := R) c hc (by simp [c0])
  obtain ⟨t, -, ht⟩ := exists_log_teichmuller C ((hε 0).2.trans c0)
  have θε : ∀ n, theta p R C (teichmuller p (ε n)) = c n := fun n => (hε n).2
  let ξ : Ainf p R := ∑ i ∈ Finset.range p, teichmuller p (ε 1) ^ i
  have hξ : ξ * (1 - teichmuller p (ε 1)) = 1 - teichmuller p (ε 0) := by
    rw [geom_sum_mul_neg, ← map_pow, (hε 0).1]
  have hker : kerTheta p R = Ideal.span {ξ} := by
    simpa only [(hε 1).1] using kerTheta_eq_span_geom (ε := ε (1 + 1)) C ((hε 2).2 ▸ hprim 2)
  have hu : IsUnit (iota p R (1 - teichmuller p (ε 1))) := by
    refine isUnit_of_not_mem_fil C ?_
    rw [mem_fil_one (C := C), thetaP_iota, map_sub, map_one, θε, sub_eq_zero]
    exact (c1.ne_one hp.one_lt).symm
  have hass : Associated (iota p R ξ) t := by
    refine (associated_mul_unit_right _ _ hu).trans (.trans ?_ (ht.associated C).symm)
    rw [← map_mul, hξ, map_sub, map_one, ← neg_sub]
    exact (Associated.refl _).neg_left
  refine ⟨ε, t, fun n => (hε n).1, fun n => (hε n).2 ▸ hprim n, fun h => ?_, ht, ?_⟩
  · have : ε 1 = 1 := injective_frobenius _ p (by rw [frobenius_def, (hε 0).1, h, map_one])
    exact c1.ne_one hp.one_lt (by rw [← (hε 1).2, this, map_one])
  · have := isDomain_deRhamPlus (p := p) (R := R) C
    rw [fil_eq_span C hker, pow_one]
    exact Ideal.span_singleton_eq_span_singleton.2 hass

theorem teichmuller_eq_one {ε : PreTilt R p} (h : iota p R (teichmuller p ε) = 1) : ε = 1 := by
  simpa using congrArg constantCoeff (iota_injective C (h.trans (map_one _).symm))

theorem IsCyclotomicPeriod₃.ne_zero {t : DeRhamPeriodRingPlus₂ p R} (h : IsCyclotomicPeriod₃ p R t) : t ≠ 0 := by
  obtain ⟨ε, h1, h⟩ := h
  rintro rfl
  exact h1 (teichmuller_eq_one C (sub_eq_zero.1 ((h.associated C).eq_zero_iff.1 rfl)))

theorem inv_mul_mem_fil {ϖ : PreTilt R p} :
    qp p R (p : ℚ_[p])⁻¹ * iota p R (teichmuller p ϖ) - 1 ∈ fil p R 1 ↔ sharp p R C ϖ = p := by
  have hp : (p : C) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : thetaP p R C (qp p R (p : ℚ_[p])⁻¹) = (p : C)⁻¹ := by
    rw [← map_natCast (qC p R C), ← map_inv₀]
    rfl
  rw [mem_fil_one (C := C), map_sub, map_one, map_mul, thetaP_iota, sub_eq_zero, this,
    inv_mul_eq_one₀ hp, eq_comm]
  rfl

theorem exists_isLogTeichmullerDivP : ∃ u, IsLogTeichmullerDivP p R u := by
  obtain ⟨ϖ, h⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p R).le
  obtain ⟨w, -, hw⟩ := exists_isLog C ((inv_mul_mem_fil C).2 h)
  exact ⟨_, ϖ, hw⟩

theorem IsLogTeichmullerDivP.sub_mem {u u' : DeRhamPeriodRingPlus₂ p R} (h : IsLogTeichmullerDivP p R u) (h' : IsLogTeichmullerDivP p R u') : u - u' ∈ Acris p R := by
  obtain ⟨ϖ, h⟩ := h
  obtain ⟨ϖ', h'⟩ := h'
  have e := (inv_mul_mem_fil C).1 h.mem_fil
  have e' := (inv_mul_mem_fil C).1 h'.mem_fil
  obtain ⟨η, hη, rfl⟩ := exists_mul_of_sharp_eq C (e.trans e'.symm)
    (e' ▸ Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨l, hl, hlog⟩ := exists_log_teichmuller C hη
  rw [map_mul, map_mul, ← mul_assoc] at h
  rwa [h.unique (h'.mul C hlog), add_sub_cancel_left]

theorem exists_poly_of_mem_pdEnv {ξ : Ainf p R} (hξ : kerTheta p R = Ideal.span {ξ})
    {x : DeRhamPeriodRingPlus₂ p R} (h : x ∈ pdEnv p R) : x ∈ (Polynomial.eval₂RingHom (iota p R)
      (qp p R (p : ℚ_[p])⁻¹ * iota p R ξ)).range := by
  refine Subring.closure_le.2 ?_ h
  rintro y (⟨a, rfl⟩ | ⟨x, hx, n, hy⟩)
  · exact ⟨Polynomial.C a, by simp⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (hξ ▸ hx)
  have h0 : (n.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hn : ‖(p : ℚ_[p]) ^ n / n.factorial‖ ≤ 1 := by
    rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul (pow_ne_zero _ hp)
      (inv_ne_zero h0), Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_natCast,
      Padic.valuation_natCast]
    simpa using padicValNat_factorial_le p n
  obtain ⟨a, ha⟩ := padicInt_mem_range_iota (R := R) ⟨_, hn⟩
  refine ⟨Polynomial.monomial n (a * b ^ n), ?_⟩
  have : qp p R (p ^ n / n.factorial) * qp p R (p : ℚ_[p])⁻¹ ^ n * n.factorial = 1 := by
    rw [← map_natCast (qp p R), ← map_pow, ← map_mul, ← map_mul, ← map_one (qp p R)]
    congr 1
    rw [inv_pow]
    field_simp
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow, ha,
    mul_pow] at hy ⊢
  linear_combination y * this - qp p R (p ^ n / n.factorial) * qp p R (p : ℚ_[p])⁻¹ ^ n * hy

theorem exists_of_mem_pdEnv {x : DeRhamPeriodRingPlus₂ p R} (h : x ∈ pdEnv p R) (m : ℕ) :
    ∃ a, (p : DeRhamPeriodRingPlus₂ p R) ^ m * x - iota p R a ∈ fil p R (m + 1) := by
  obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p R).le
  have hξ := kerTheta_eq_span_sub hϖ
  generalize teichmuller p ϖ - p = ξ at hξ
  obtain ⟨f, rfl⟩ := exists_poly_of_mem_pdEnv C hξ h
  clear h
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by convert add_mem ha hb using 1; simp only [map_add]; ring⟩
  | monomial n a =>
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    obtain hn | hn := le_or_gt n m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have : (p : DeRhamPeriodRingPlus₂ p R) * qp p R (p : ℚ_[p])⁻¹ = 1 := by
        rw [← map_natCast (qp p R), ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), map_one]
      refine ⟨p ^ k * a * ξ ^ n, ?_⟩
      convert (fil p R _).zero_mem
      simp only [map_mul, map_pow, map_natCast]
      linear_combination (exp := 1) p ^ k * iota p R a * iota p R ξ ^ n * congr($this ^ n)
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero, mul_pow]
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
        (fil_anti hn ?_)))
      rw [fil_eq_span C hξ]
      exact Ideal.mem_span_singleton_self _

theorem exists_of_mem_Acris {x : DeRhamPeriodRingPlus₂ p R} (h : x ∈ Acris p R) (m : ℕ) :
    ∃ a, (p : DeRhamPeriodRingPlus₂ p R) ^ m * x - iota p R a ∈ fil p R (m + 1) := by
  obtain ⟨d, hd, -, h⟩ := h
  obtain ⟨k, a, ha⟩ := (h (m + 1) 0).exists
  obtain ⟨b, hb⟩ := exists_of_mem_pdEnv C (hd k) m
  refine ⟨p ^ m * a + b, ?_⟩
  convert add_mem (Ideal.mul_mem_left _ ((p : DeRhamPeriodRingPlus₂ p R) ^ m) ha) hb using 1
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring

theorem closure_Acris : (Subring.closure (Acris p R) : Set _) = Acris p R := by
  refine Set.Subset.antisymm (fun x hx => ?_) Subring.subset_closure
  induction hx using Subring.closure_induction with
  | mem x hx => exact hx
  | zero => exact pdEnv_le_Acris (zero_mem _)
  | one => exact pdEnv_le_Acris (one_mem _)
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, hc, h⟩ := hx
    obtain ⟨d', hd', hc', h'⟩ := hy
    refine ⟨d + d', fun k => add_mem (hd k) (hd' k), fun k => ?_, fun m N => ?_⟩
    · obtain ⟨e, he, h1⟩ := hc k
      obtain ⟨e', he', h2⟩ := hc' k
      exact ⟨e + e', add_mem he he', by simp only [Pi.add_apply]; linear_combination h1 + h2⟩
    · filter_upwards [h m N, h' m N] with k ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by convert add_mem ha hb using 1; simp only [map_add, Pi.add_apply]; ring⟩
  | neg x _ hx =>
    obtain ⟨d, hd, hc, h⟩ := hx
    refine ⟨-d, fun k => neg_mem (hd k), fun k => ?_, fun m N => ?_⟩
    · obtain ⟨e, he, h1⟩ := hc k
      exact ⟨-e, neg_mem he, by simp only [Pi.neg_apply]; linear_combination -h1⟩
    · filter_upwards [h m N] with k ⟨a, ha⟩
      exact ⟨-a, by convert neg_mem ha using 1; simp only [map_neg, Pi.neg_apply]; ring⟩
  | mul x y _ _ hx hy =>
    have hyb := exists_of_mem_Acris C hy
    obtain ⟨d, hd, hc, h⟩ := hx
    obtain ⟨d', hd', hc', h'⟩ := hy
    refine ⟨d * d', fun k => mul_mem (hd k) (hd' k), fun k => ?_, fun m N => ?_⟩
    · obtain ⟨e, he, h1⟩ := hc k
      obtain ⟨e', he', h2⟩ := hc' k
      exact ⟨e * d' (k + 1) + d k * e', add_mem (mul_mem he (hd' _)) (mul_mem (hd _) he'),
        by simp only [Pi.mul_apply]; linear_combination d' (k + 1) * h1 + d k * h2⟩
    · filter_upwards [h m (N + m), h' m (N + m)] with k ⟨a, ha⟩ ⟨a', ha'⟩
      obtain ⟨b, hb⟩ := hyb m
      obtain ⟨b', hb'⟩ := exists_of_mem_pdEnv C (hd k) m
      refine ⟨a * b + a' * b', ?_⟩
      convert add_mem (add_mem (Ideal.mul_mem_left _ y ha) (Ideal.mul_mem_left _ (d k) ha'))
        (Ideal.mul_mem_left _ ((p : DeRhamPeriodRingPlus₂ p R) ^ N) (fil_anti m.le_succ (add_mem
          (Ideal.mul_mem_left _ (iota p R a) hb) (Ideal.mul_mem_left _ (iota p R a') hb'))))
        using 1
      simp only [map_add, map_mul, Pi.mul_apply]
      ring

theorem iota_mem_Acris (a : Ainf p R) : iota p R a ∈ Acris p R :=
  pdEnv_le_Acris (iota_mem_pdEnv a)

theorem inv_not_mem_Acris : qp p R (p : ℚ_[p])⁻¹ ∉ Acris p R := fun h => by
  obtain ⟨a, ha⟩ := exists_of_mem_Acris C h 0
  have hp : (p : C) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [pow_zero, one_mul, zero_add, mem_fil_one (C := C), map_sub, thetaP_iota, sub_eq_zero] at ha
  have : theta p R C a = (p : C)⁻¹ := by
    rw [← map_natCast (qC p R C), ← map_inv₀, ← ha]
    rfl
  have h1 := norm_theta_le (C := C) a
  rw [this, norm_inv, inv_le_one₀ (norm_pos_iff.2 hp)] at h1
  exact h1.not_gt (IsC.norm_p R)

omit C in
theorem toB_mem_Bcris {x : DeRhamPeriodRingPlus₂ p R} (h : x ∈ Acris p R) : toB p R x ∈ Bcris p R :=
  Subring.subset_closure (.inl ⟨x, h, rfl⟩)

theorem toB_qp_mem_Bcris (x : ℚ_[p]) : toB p R (qp p R x) ∈ Bcris p R := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨ε, t, -, -, h1, ht, -⟩ := exists_eps (p := p) (R := R) C
  have hT : IsCyclotomicPeriod₃ p R (p * t) := ⟨ε 0 ^ p,
    fun h => h1 (injective_frobenius _ p (by rw [frobenius_def, h, map_one])),
    by simpa only [map_pow] using ht.pow C p⟩
  have h0 : toB p R (p * t) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
    (hT.ne_zero C)
  have hinv : ((toB p R).comp (qp p R) p)⁻¹ ∈ Bcris p R := by
    have : (toB p R (p * t))⁻¹ ∈ Bcris p R :=
      Subring.subset_closure (.inr ⟨_, hT, inv_mul_cancel₀ h0⟩)
    convert mul_mem this (toB_mem_Bcris (ht.mem_Acris C)) using 1
    rw [map_mul] at h0
    rw [map_mul, mul_inv, inv_mul_cancel_right₀ (right_ne_zero_of_mul h0), map_natCast,
      map_natCast]
  obtain ⟨n, z, rfl⟩ : ∃ (n : ℕ) (z : ℤ_[p]), x = z * (p : ℚ_[p])⁻¹ ^ n := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (‖x‖ + 1)⁻¹ by positivity)
      (Padic.norm_p_lt_one (p := p))
    refine ⟨n, ⟨x * p ^ n, ?_⟩, by rw [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hp)]⟩
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left hn.le (norm_nonneg x)).trans
      (mul_inv_le_one_of_le₀ (by linarith) (by positivity))
  obtain ⟨a, ha⟩ := padicInt_mem_range_iota (R := R) z
  rw [← map_inv₀] at hinv
  simp only [map_mul, map_pow, ← ha]
  exact mul_mem (toB_mem_Bcris (iota_mem_Acris C a)) (pow_mem hinv n)

theorem exists_frac_of_mem_Bcris {x : BdR p R} (h : x ∈ Bcris p R) :
    ∃ a ∈ Acris p R, ∃ b ∈ Acris p R, b ≠ 0 ∧ x * toB p R b = toB p R a := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  rw [← closure_Acris C]
  induction h using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ | ⟨t, ht, h⟩ := hx
    · exact ⟨a, Subring.subset_closure ha, 1, one_mem _, one_ne_zero, by simp⟩
    · exact ⟨1, one_mem _, t, Subring.subset_closure (ht.choose_spec.2.mem_Acris C), ht.ne_zero C,
        by simpa using h⟩
  | zero => exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, h0, h⟩ := hx
    obtain ⟨a', ha', b', hb', h0', h'⟩ := hy
    refine ⟨a * b' + a' * b, add_mem (mul_mem ha hb') (mul_mem ha' hb), b * b', mul_mem hb hb',
      mul_ne_zero h0 h0', ?_⟩
    simp only [map_add, map_mul, ← h, ← h']
    ring
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, h0, h⟩ := hx
    exact ⟨-a, neg_mem ha, b, hb, h0, by rw [map_neg, ← h, neg_mul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, h0, h⟩ := hx
    obtain ⟨a', ha', b', hb', h0', h'⟩ := hy
    refine ⟨a * a', mul_mem ha ha', b * b', mul_mem hb hb', mul_ne_zero h0 h0', ?_⟩
    simp only [map_mul, ← h, ← h']
    ring

variable {G : Type} [Group G] [MulSemiringAction G R]

omit C in
theorem deRhamPlusAction_teichmuller (g : G) (x : PreTilt R p) : deRhamPlusAction p R g (iota p R (teichmuller p x)) =
    iota p R (teichmuller p (tiltMap p R (MulSemiringAction.toRingHom G R g) x)) := by
  rw [deRhamPlusAction_iota, ainfMap_eq, map_teichmuller]

theorem IsLog.act {y l : DeRhamPeriodRingPlus₂ p R} (h : IsLog p R y l) (g : G) :
    IsLog p R (deRhamPlusAction p R g y) (deRhamPlusAction p R g l) := fun m => by
  simpa [deRhamPlusAction_padic, -map_div₀] using deRhamPlusAction_mem_fil g (h m)

theorem deRhamPlusAction_mem_pdEnv (g : G) {x : DeRhamPeriodRingPlus₂ p R} (h : x ∈ pdEnv p R) : deRhamPlusAction p R g x ∈ pdEnv p R := by
  refine (Subring.closure_le (t := (pdEnv p R).comap (deRhamPlusAction p R g : _ →+* _))).2 ?_ h
  rintro y (⟨a, rfl⟩ | ⟨x, hx, n, hy⟩)
  · exact Subring.subset_closure (.inl ⟨_, (deRhamPlusAction_iota g a).symm⟩)
  refine Subring.subset_closure (.inr ⟨ainfMap p R (MulSemiringAction.toRingHom G R g) x, ?_, n,
    by simpa [deRhamPlusAction_iota] using congrArg (deRhamPlusAction p R g) hy⟩)
  rw [← pow_one (kerTheta p R), ← iota_mem_fil C] at hx ⊢
  exact deRhamPlusAction_iota g x ▸ deRhamPlusAction_mem_fil g hx

theorem deRhamPlusAction_mem_Acris (g : G) {x : DeRhamPeriodRingPlus₂ p R} (h : x ∈ Acris p R) : deRhamPlusAction p R g x ∈ Acris p R := by
  obtain ⟨d, hd, hc, h⟩ := h
  refine ⟨fun k => deRhamPlusAction p R g (d k), fun k => deRhamPlusAction_mem_pdEnv C g (hd k), fun k => ?_,
    fun m N => (h m N).mono fun k ⟨a, ha⟩ => ⟨_, by simpa [deRhamPlusAction_iota] using deRhamPlusAction_mem_fil g ha⟩⟩
  obtain ⟨e, he, h⟩ := hc k
  exact ⟨_, deRhamPlusAction_mem_pdEnv C g he, by simpa using congrArg (deRhamPlusAction p R g) h⟩

theorem act_mem_Bcris (g : G) {x : BdR p R} (h : x ∈ Bcris p R) : act p R g x ∈ Bcris p R := by
  refine (Subring.closure_le (t := (Bcris p R).comap (act p R g : _ →+* _))).2 ?_ h
  rintro y (⟨a, ha, rfl⟩ | ⟨t, ⟨ε, h1, ht⟩, hy⟩)
  · exact Subring.subset_closure (.inl ⟨_, deRhamPlusAction_mem_Acris C g ha, (act_toB g a).symm⟩)
  refine Subring.subset_closure (.inr ⟨_, ⟨_, fun h => h1 (teichmuller_eq_one C ?_),
    deRhamPlusAction_teichmuller g ε ▸ ht.act C g⟩, by simpa [act_toB] using congrArg (act p R g) hy⟩)
  apply (deRhamPlusAction p R g).injective
  rw [deRhamPlusAction_teichmuller, h, map_one, map_one, map_one]

theorem act_mem_Bst (g : G) {x : BdR p R} (h : x ∈ Bst p R) : act p R g x ∈ Bst p R := by
  refine (Subring.closure_le (t := (Bst p R).comap (act p R g : _ →+* _))).2 ?_ h
  rintro y (hy | ⟨u, ⟨ϖ, hu⟩, rfl⟩)
  · exact Subring.subset_closure (.inl (act_mem_Bcris C g hy))
  refine Subring.subset_closure (.inr ⟨_, ⟨tiltMap p R (MulSemiringAction.toRingHom G R g) ϖ, ?_⟩,
    (act_toB g u).symm⟩)
  simpa only [map_mul, deRhamPlusAction_padic, deRhamPlusAction_teichmuller] using hu.act C g

theorem deRhamPlusAction_cyclotomicPeriod [MulSemiringAction G C] [IsAct G R C] {ε : ℕ → PreTilt R p} {t : DeRhamPeriodRingPlus₂ p R}
    (hε : ∀ n, ε (n + 1) ^ p = ε n) (ht : IsLog p R (iota p R (teichmuller p (ε 0))) t) (g : G)
    (χ : ℤ_[p]) (h : ∀ n, g • sharp p R C (ε n) =
      sharp p R C (ε n) ^ (PadicInt.toZModPow n χ).val) : deRhamPlusAction p R g t = qp p R χ * t := by
  have hpow : ∀ n, ε n ^ p ^ n = ε 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_mul, hε, ih]
  have h0 := (teichmuller_mem_fil C).1 ht.mem_fil
  have key : ∀ n, ∃ w ∈ Acris p R, deRhamPlusAction p R g t - qp p R χ * t = p ^ n * w := fun n => by
    have hn : sharp p R C (ε n) ≠ 0 := fun e => by
      rw [← hpow n, map_pow, e, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h0
      exact zero_ne_one h0
    obtain ⟨η, hη, e⟩ := exists_mul_of_sharp_eq C
      (x := tiltMap p R (MulSemiringAction.toRingHom G R g) (ε n))
      (y := ε n ^ (PadicInt.toZModPow n χ).val) (by
        rw [map_pow, ← h]
        have := theta_ainfMap (C := C) g (teichmuller p (ε n))
        rwa [ainfMap_eq, map_teichmuller] at this)
      (by simpa only [map_pow] using pow_ne_zero _ hn)
    obtain ⟨l, hl, hlog⟩ := exists_log_teichmuller C hη
    have h1 := (ht.pow C (PadicInt.toZModPow n χ).val).mul C (hlog.pow C (p ^ n))
    have h2 := ht.act C g
    rw [deRhamPlusAction_teichmuller, ← hpow n, map_pow, e, mul_pow, pow_right_comm, hpow] at h2
    simp only [map_mul, map_pow] at h2
    obtain ⟨c, hc⟩ : (p : ℤ_[p]) ^ n ∣ χ - (PadicInt.toZModPow n χ).val := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      simp
    obtain ⟨a, ha⟩ := padicInt_mem_range_iota (R := R) c
    refine ⟨l - iota p R a * t, ?_, ?_⟩
    · rw [← closure_Acris C] at hl ⊢
      exact sub_mem hl (mul_mem (Subring.subset_closure (iota_mem_Acris C a))
        (Subring.subset_closure (ht.mem_Acris C)))
    · have := congrArg (zp p R) hc
      simp only [map_sub, map_mul, map_pow, map_natCast, ← qp_coe_eq_zp, ← ha] at this
      rw [h2.unique h1, Nat.cast_pow]
      linear_combination -t * this
  refine sub_eq_zero.1 (eq_zero_of_mem_fil fun m => mem_fil_of_forall C fun k => ?_)
  obtain ⟨w, hw, e⟩ := key (k + m)
  obtain ⟨a, ha⟩ := exists_of_mem_Acris C hw m
  refine ⟨a, ?_⟩
  convert Ideal.mul_mem_left _ ((p : DeRhamPeriodRingPlus₂ p R) ^ k) (fil_anti m.le_succ ha) using 1
  rw [e]
  ring

end PeriodRingTheory
