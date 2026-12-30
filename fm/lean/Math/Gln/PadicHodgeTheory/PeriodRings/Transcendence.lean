import Gln.PadicHodgeTheory.PeriodRings.Logarithm

open WittVector Polynomial
noncomputable section
namespace PeriodRingTheory

theorem mem_of_transcendental {B F : Type} [CommRing B] [IsDomain B] [Field F] [Algebra B F]
    [IsFractionRing B F] {S : Subring B} {D : Subring F} {u x : B} (hu : Transcendental S u)
    (hD : ∀ y ∈ D, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ y * algebraMap B F b = algebraMap B F a)
    (hx : IsAlgebraic S x) (h : algebraMap B F x ∈ Algebra.adjoin D {algebraMap B F u}) :
    algebraMap B F x ∈ D := by
  let E := Subalgebra.algebraicClosure S F
  have h2 : D ≤ E.toSubring := fun y hy => by
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hD y hy
    refine IsAlgebraic.of_smul (y := (⟨b, hb⟩ : S))
      (mem_nonZeroDivisors_of_ne_zero (by simpa using hb0)) ?_
    convert isAlgebraic_algebraMap (A := F) (⟨a, ha⟩ : S)
    rw [Algebra.smul_def, mul_comm]
    exact e
  have h4 : Transcendental E (algebraMap B F u) := ((transcendental_algebraMap_iff
    (IsFractionRing.injective B F)).2 hu).subalgebraAlgebraicClosure
  obtain ⟨Q, hQ⟩ := Algebra.adjoin_singleton_eq_range_aeval D (algebraMap B F u) ▸ h
  have h5 := transcendental_iff.1 h4 (Q.map (Subring.inclusion h2) - C ⟨_, hx.algebraMap⟩) (by
    rw [map_sub, aeval_C, aeval_def, eval₂_map]
    exact sub_eq_zero.2 hQ)
  have h6 : ((Q.coeff 0 : D) : F) = algebraMap B F x := by
    simpa [Subring.inclusion] using congrArg (fun f => (f.coeff 0).1) (sub_eq_zero.1 h5)
  exact h6 ▸ (Q.coeff 0).2

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

local notation "B" => DeRhamPeriodRingPlus₂ p R
local notation "ι" => iota p R
local notation "π" => qp p R (p : ℚ_[p])⁻¹

def elementT (ϖ : PreTilt R p) : B := π * ι (teichmuller p ϖ) - 1

def PolynomialPlusFiltration (T : B) (m : ℕ) : Subring B :=
  ((Ideal.Quotient.mk (fil p R m)).comp (eval₂RingHom ι T)).range.comap (Ideal.Quotient.mk _)

theorem mem_polynomialModFil {T x : B} {m : ℕ} : x ∈ PolynomialPlusFiltration T m ↔ ∃ f : (Ainf p R)[X], f.eval₂ ι T - x ∈ fil p R m := by
  simp [PolynomialPlusFiltration, Ideal.Quotient.eq]

theorem eval_mem_polynomialModFil (T : B) (m : ℕ) (f : (Ainf p R)[X]) : f.eval₂ ι T ∈ PolynomialPlusFiltration T m :=
  mem_polynomialModFil.2 ⟨f, by simp⟩

theorem iota_mem_polynomialModFil (T : B) (m : ℕ) (a : Ainf p R) : ι a ∈ PolynomialPlusFiltration T m := by
  simpa using eval_mem_polynomialModFil T m (Polynomial.C a)

theorem self_mem_polynomialModFil (T : B) (m : ℕ) : T ∈ PolynomialPlusFiltration T m := by
  simpa using eval_mem_polynomialModFil T m X

theorem mem_polynomialModFil_of_mem_fil (T : B) {m : ℕ} {x : B} (h : x ∈ fil p R m) : x ∈ PolynomialPlusFiltration T m :=
  mem_polynomialModFil.2 ⟨0, by simpa using h⟩

theorem antitone_Sm (T : B) : Antitone (PolynomialPlusFiltration T) := fun _ _ h _ hx =>
  mem_polynomialModFil.2 ((mem_polynomialModFil.1 hx).imp fun _ hf => fil_anti h hf)

theorem exists_iota_eq_padic_of_norm_le_one {x : ℚ_[p]} (h : ‖x‖ ≤ 1) : ∃ a, ι a = qp p R x :=
  ⟨_, (qp_coe_eq_zp (R := R) ⟨x, h⟩).symm⟩

omit [Fact (¬ IsUnit (p : R))] in
theorem norm_pow_div_le {k n : ℕ} (h : ¬ p ^ (k + 1) ∣ n) : ‖(p : ℚ_[p]) ^ k / n‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, w, hw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by rintro rfl; simp at h) p
    hp.ne_one
  have he : e ≤ k := by
    by_contra he
    exact h ((pow_dvd_pow p (by omega)).mul_right w)
  have h1 : ‖(w : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (hp.coprime_iff_not_dvd.2 hw)
  rw [norm_div, Nat.cast_mul, norm_mul, h1, mul_one, Nat.cast_pow, norm_pow, norm_pow]
  exact div_le_one_of_le₀ (pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le he)
    (by positivity)

theorem p_mul_inv : (p : B) * π = 1 := by
  rw [← map_natCast (qp p R), ← map_mul, mul_inv_cancel₀ (NeZero.ne _), map_one]

theorem p_mul_tee_eq_teichmuller_sub_p (ϖ : PreTilt R p) : p * elementT ϖ = ι (teichmuller p ϖ - p) := by
  rw [elementT, mul_sub, ← mul_assoc, p_mul_inv]
  simp

variable {ϖ : PreTilt R p} (hϖ : sharp p R C ϖ = p)
include hϖ

local notation "T" => elementT ϖ

theorem mem_fil_iff_T_pow_dvd {x : B} {m : ℕ} : x ∈ fil p R m ↔ T ^ m ∣ x := by
  rw [fil_eq_span C (kerTheta_eq_span_sub hϖ), Ideal.mem_span_singleton, ← p_mul_tee_eq_teichmuller_sub_p, mul_pow,
    ((IsUnit.of_mul_eq_one _ p_mul_inv).pow m).mul_left_dvd]

theorem teichmuller_div_p_sub_one_ne_zero : T ≠ 0 := by
  intro h
  have h1 := p_mul_tee_eq_teichmuller_sub_p ϖ
  rw [h, mul_zero, eq_comm, map_eq_zero_iff _ (iota_injective C), sub_eq_zero] at h1
  have h2 : ϖ = 0 := by simpa using congrArg (·.coeff 0) h1
  exact NeZero.ne (p : C) (hϖ ▸ sharp_eq_zero.2 h2)

theorem thetaP_T_eq_zero : thetaP p R C T = 0 :=
  mem_fil_one.1 ((mem_fil_iff_T_pow_dvd hϖ).2 (by simp))

theorem exists_iota_eq_p_mul_T_mul {a : Ainf p R} (h : theta p R C a = 0) : ∃ c, ι a = p * T * ι c := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (kerTheta_eq_span_sub hϖ ▸ mem_kerTheta.2 h)
  exact ⟨c, by rw [map_mul, p_mul_tee_eq_teichmuller_sub_p]⟩

theorem exists_eq_add_mul_of_mem_polynomialModFil {x : B} {m : ℕ} (h : x ∈ PolynomialPlusFiltration T (m + 1)) :
    ∃ a, ∃ y ∈ PolynomialPlusFiltration T m, x = ι a + T * y := by
  obtain ⟨f, hf⟩ := mem_polynomialModFil.1 h
  obtain ⟨c, hc⟩ := (mem_fil_iff_T_pow_dvd hϖ).1 hf
  refine ⟨f.coeff 0, f.divX.eval₂ ι T - T ^ m * c,
    sub_mem (eval_mem_polynomialModFil ..) (mem_polynomialModFil_of_mem_fil _ ((mem_fil_iff_T_pow_dvd hϖ).2 (by simp))), ?_⟩
  rw [← f.divX_mul_X_add, eval₂_add, eval₂_mul_X, eval₂_C] at hc
  linear_combination -hc

theorem norm_theta_le_of_mem_polynomialModFil {x : B} (h : x ∈ PolynomialPlusFiltration T 1) : ‖thetaP p R C x‖ ≤ 1 := by
  obtain ⟨a, y, -, rfl⟩ := exists_eq_add_mul_of_mem_polynomialModFil hϖ h
  simpa [thetaP_T_eq_zero hϖ] using norm_theta_le a

theorem mem_polynomialModFil_of_mul {y : B} {m : ℕ} (h : T * y ∈ PolynomialPlusFiltration T (m + 1)) : y ∈ PolynomialPlusFiltration T m := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  obtain ⟨a, z, hz, e⟩ := exists_eq_add_mul_of_mem_polynomialModFil hϖ h
  obtain ⟨c, hc⟩ := exists_iota_eq_p_mul_T_mul hϖ (a := a)
    (by simpa [thetaP_T_eq_zero hϖ] using congrArg (thetaP p R C) e.symm)
  have : y = p * ι c + z := mul_left_cancel₀ (teichmuller_div_p_sub_one_ne_zero hϖ) (by linear_combination e + hc)
  exact this ▸ add_mem (mul_mem (natCast_mem _ _) (iota_mem_polynomialModFil ..)) hz

theorem mem_polynomialModFil_of_pow_mul {m n : ℕ} {y : B} (h : T ^ n * y ∈ PolynomialPlusFiltration T (m + n)) : y ∈ PolynomialPlusFiltration T m := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (mem_polynomialModFil_of_mul hϖ (by rwa [← mul_assoc, ← pow_succ']))

theorem exists_iota_of_mem_polynomialModFil {m : ℕ} {x : B} (h : x ∈ PolynomialPlusFiltration T m) :
    ∃ a, (p : B) ^ m * x - ι a ∈ fil p R m := by
  induction m generalizing x with
  | zero => exact ⟨0, (mem_fil_iff_T_pow_dvd hϖ).2 (by simp)⟩
  | succ m ih =>
    obtain ⟨a, y, hy, rfl⟩ := exists_eq_add_mul_of_mem_polynomialModFil hϖ h
    obtain ⟨b, hb⟩ := ih hy
    obtain ⟨c, hc⟩ := (mem_fil_iff_T_pow_dvd hϖ).1 hb
    refine ⟨p ^ (m + 1) * a + (teichmuller p ϖ - p) * b, (mem_fil_iff_T_pow_dvd hϖ).2 ⟨p * c, ?_⟩⟩
    rw [map_add, map_mul, map_mul, ← p_mul_tee_eq_teichmuller_sub_p, map_pow, map_natCast]
    linear_combination p * T * hc

theorem eq_zero_of_mem_polynomialModFil {x : B} (h : ∀ k m, π ^ k * x ∈ PolynomialPlusFiltration T m) : x = 0 := by
  refine eq_zero_of_mem_fil fun m => mem_fil_of_forall C fun k => ?_
  obtain ⟨a, ha⟩ := exists_iota_of_mem_polynomialModFil hϖ (h (k + m) m)
  refine ⟨a, ?_⟩
  convert Ideal.mul_mem_left _ ((p : B) ^ k) ha using 1
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← pow_add, ← mul_pow, p_mul_inv, one_pow, one_mul]

omit hϖ in
theorem log_sub_mem_polynomialModFil {u : B} (hu : IsLog p R (π * ι (teichmuller p ϖ)) u) (k : ℕ) :
    (p : B) ^ k * u - (-1) ^ (p ^ (k + 1) - 1) * π * T ^ p ^ (k + 1) ∈ PolynomialPlusFiltration T (2 * p ^ (k + 1)) := by
  have hp : 0 < p ^ (k + 1) := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h := Ideal.mul_mem_left _ ((p : B) ^ k) (hu (2 * N + 1))
  have hN' : N ∈ Finset.range (2 * N + 1) := by simp; omega
  have e : (p : B) ^ k * qp p R ((-1) ^ N / (N + 1 : ℚ_[p])) = (-1) ^ N * π := by
    have : (N + 1 : ℚ_[p]) = p ^ (k + 1) := by exact_mod_cast hN.symm
    have h0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
    rw [← map_natCast (qp p R), ← map_pow, ← map_mul, this,
      show (p : ℚ_[p]) ^ k * ((-1) ^ N / p ^ (k + 1)) = (-1) ^ N * (p : ℚ_[p])⁻¹ by field_simp; ring]
    simp
  rw [← Finset.add_sum_erase _ _ hN', mul_sub, mul_add, ← mul_assoc, e, ← sub_sub, Finset.mul_sum] at h
  rw [hN]
  refine (add_mem_cancel_right (neg_mem (sum_mem fun n hn => ?_))).1
    (mem_polynomialModFil_of_mem_fil _ (by rwa [sub_eq_add_neg] at h))
  have hd : ¬ p ^ (k + 1) ∣ n + 1 := by
    rintro ⟨c, hc⟩
    simp only [Finset.mem_erase, Finset.mem_range] at hn
    rw [hN] at hc
    rcases c with _ | _ | c <;> [omega; omega; nlinarith [hn.2]]
  obtain ⟨a, ha⟩ := exists_iota_eq_padic_of_norm_le_one (p := p) (R := R) (x := p ^ k * ((-1) ^ n / (n + 1)))
    (by simpa [← div_eq_mul_inv, -Padic.norm_p] using norm_pow_div_le hd)
  rw [← mul_assoc, ← map_natCast (qp p R), ← map_pow, ← map_mul, ← ha]
  exact mul_mem (iota_mem_polynomialModFil ..) (pow_mem (self_mem_polynomialModFil ..) _)

local notation "S" => (⨅ m, PolynomialPlusFiltration T m : Subring B)

theorem eq_zero_of_mul_log {u b : B} (hu : IsLog p R (π * ι (teichmuller p ϖ)) u) (hb : b ∈ S)
    (h : b * u ∈ S) : b = 0 := by
  simp only [Subring.mem_iInf] at hb h
  refine eq_zero_of_mem_polynomialModFil hϖ fun j => ?_
  induction j with
  | zero => simpa using hb
  | succ j ih =>
    intro m
    have hN : m ≤ p ^ (j + m + 1) :=
      le_trans (by omega) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have h1 := mul_mem (ih _) (log_sub_mem_polynomialModFil hu (j + m))
    have h2 := sub_mem (mul_mem (pow_mem (natCast_mem _ p) m) (h _)) h1
    have h3 := mul_mem (pow_mem (neg_mem (one_mem _)) (p ^ (j + m + 1) - 1)) h2
    refine antitone_Sm _ hN (mem_polynomialModFil_of_pow_mul hϖ (n := p ^ (j + m + 1)) ?_)
    rw [← two_mul]
    convert h3 using 1
    have e1 : (p : B) ^ j * π ^ j = 1 := by rw [← mul_pow, p_mul_inv, one_pow]
    have e2 : (-1 : B) ^ (p ^ (j + m + 1) - 1) * (-1) ^ (p ^ (j + m + 1) - 1) = 1 := by
      simp [← mul_pow]
    linear_combination (-1) ^ (p ^ (j + m + 1) - 1) * p ^ m * b * u * e1 -
      T ^ p ^ (j + m + 1) * π ^ (j + 1) * b * e2

omit hϖ [Fact p.Prime] in
theorem exists_one_lt_pow_mul {q r : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r) (c : ℕ) :
    ∃ j, 1 < q ^ (j + c) * r ^ p ^ j := by
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt q⁻¹ hr
  have h1 : 1 ≤ q * r ^ e := by
    rw [inv_lt_iff_one_lt_mul₀' hq] at he
    exact he.le
  set i := 3 * e + c with hi
  have h2 : e * (2 * i + c) < p ^ (2 * i) := by
    have : i < p ^ i := Nat.lt_pow_self hp
    rw [two_mul i, pow_add]
    nlinarith
  refine ⟨2 * i, (one_le_pow₀ (n := 2 * i + c) h1).trans_lt ?_⟩
  rw [mul_pow, ← pow_mul]
  gcongr

theorem mem_of_isIntegral {x : B} (hx : ∀ k, (p : B) ^ (k + 1) * x ∈ PolynomialPlusFiltration T (p ^ k))
    (hi : IsIntegral S x) : x ∈ S := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have := isDomain_deRhamPlus (p := p) (R := R) C
  refine Subring.mem_iInf.2 fun m => ?_
  induction m with
  | zero => exact mem_polynomialModFil_of_mem_fil _ ((mem_fil_iff_T_pow_dvd hϖ).2 (by simp))
  | succ m ih =>
    obtain ⟨f, hf⟩ := mem_polynomialModFil.1 ih
    obtain ⟨y, hy⟩ := (mem_fil_iff_T_pow_dvd hϖ).1 hf
    have hfS : f.eval₂ ι T ∈ S := Subring.mem_iInf.2 fun _ => eval_mem_polynomialModFil ..
    obtain ⟨P, hP, hP0⟩ : IsIntegral S (T ^ m * y) :=
      hy ▸ (isIntegral_algebraMap (x := (⟨_, hfS⟩ : S))).sub hi
    have hy1 : ‖thetaP p R C y‖ ≤ 1 := by
      by_contra! hr
      have hq : 0 < ‖(p : C)‖ ^ P.natDegree := pow_pos (norm_pos_iff.2 (NeZero.ne _)) _
      obtain ⟨j, hj⟩ := exists_one_lt_pow_mul hp hq hr (m + 1)
      have hM : 1 + m * p ^ j ≤ p ^ (j + m) := by
        have : m < p ^ m := Nat.lt_pow_self hp
        have : 0 < p ^ j := by positivity
        rw [pow_add]
        nlinarith
      have h1 : ((p : B) ^ (j + m + 1)) ^ P.natDegree * (T ^ m * y) ^ p ^ j ∈ PolynomialPlusFiltration T (p ^ (j + m)) := by
        have e := aeval_modByMonic_eq_self_of_root (p := X ^ p ^ j) (x := T ^ m * y) hP0
        have hd : (X ^ p ^ j %ₘ P).natDegree < P.natDegree + 1 :=
          Nat.lt_succ_of_le (natDegree_le_natDegree (degree_modByMonic_lt _ hP).le)
        rw [aeval_X_pow, aeval_eq_sum_range' hd] at e
        rw [← e, Finset.mul_sum]
        refine sum_mem fun i hi => ?_
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
        have hz : (p : B) ^ (j + m + 1) * (T ^ m * y) ∈ PolynomialPlusFiltration T (p ^ (j + m)) := by
          rw [← hy, mul_sub]
          exact sub_mem (mul_mem (pow_mem (natCast_mem _ p) _) (eval_mem_polynomialModFil ..)) (hx _)
        convert mul_mem (mul_mem (Subring.mem_iInf.1 ((X ^ p ^ j %ₘ P).coeff i).2 _) (pow_mem hz i))
          (pow_mem (pow_mem (natCast_mem _ p) (j + m + 1)) c) using 1
        rw [hc, Subring.smul_def, smul_eq_mul]
        ring
      have h2 := norm_theta_le_of_mem_polynomialModFil hϖ (x := ((p : B) ^ (j + m + 1)) ^ P.natDegree * y ^ p ^ j)
        (mem_polynomialModFil_of_pow_mul hϖ (by convert antitone_Sm _ hM h1 using 1; ring))
      simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow] at h2
      rw [← pow_mul, mul_comm P.natDegree, pow_mul, ← add_assoc] at hj
      exact h2.not_gt hj
    obtain ⟨c, hc⟩ := exists_sharp (p := p) (R := R) _ hy1
    obtain ⟨z, hz⟩ := (mem_fil_iff_T_pow_dvd hϖ (x := y - ι (teichmuller p c))).1
      ((mem_fil_one (C := C)).2 (by simpa [sub_eq_zero, sharp] using hc.symm))
    have e : x = f.eval₂ ι T - T ^ m * ι (teichmuller p c) - T ^ (m + 1) * z := by
      linear_combination -hy - T ^ m * hz
    exact e ▸ sub_mem (sub_mem (eval_mem_polynomialModFil ..) (mul_mem (pow_mem (self_mem_polynomialModFil ..) _)
      (iota_mem_polynomialModFil ..))) (mem_polynomialModFil_of_mem_fil _ ((mem_fil_iff_T_pow_dvd hϖ).2 (by simp)))

theorem pdEnv_le : pdEnv p R ≤ (eval₂RingHom ι T).range := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  have : CharZero B := (thetaP p R C).charZero
  refine Subring.closure_le.2 ?_
  rintro y (⟨a, rfl⟩ | ⟨x, hx, n, hn⟩)
  · exact ⟨Polynomial.C a, by simp⟩
  obtain ⟨c, hc⟩ := exists_iota_eq_p_mul_T_mul hϖ (mem_kerTheta.1 hx)
  have h0 : n.factorial ≠ 0 := n.factorial_ne_zero
  obtain ⟨a, ha⟩ := exists_iota_eq_padic_of_norm_le_one (R := R) (norm_pow_div_le (p := p) (k := n) (n := n.factorial)
    fun h => ((padicValNat_dvd_iff_le h0).1 h).not_gt
      (Nat.lt_succ_of_le (padicValNat_factorial_le p n)))
  have e : (n.factorial : B) * ι a = p ^ n := by
    rw [ha, ← map_natCast (qp p R), ← map_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h0)]
    simp
  refine ⟨Polynomial.C (a * c ^ n) * X ^ n, mul_left_cancel₀ (Nat.cast_ne_zero.2 h0) ?_⟩
  rw [hn, hc, mul_pow, mul_pow, ← e]
  simp [eval₂_pow]
  ring

theorem exists_near_of_mem_Acris {x : B} (hx : x ∈ Acris p R) (k : ℕ) :
    ∃ (f : (Ainf p R)[X]), ∃ s ∈ S, x = f.eval₂ ι T + p ^ k * s := by
  obtain ⟨d, hd, hc, hl⟩ := hx
  obtain ⟨f, hf⟩ := pdEnv_le hϖ (hd k)
  have e : (p : B) ^ k * π ^ k = 1 := by rw [← mul_pow, p_mul_inv, one_pow]
  refine ⟨f, π ^ k * (x - d k), Subring.mem_iInf.2 fun m => ?_, by
    rw [← mul_assoc, e, ← hf]; simp⟩
  have h1 : ∀ l, π ^ k * (d (k + l) - d k) ∈ PolynomialPlusFiltration T m := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      obtain ⟨c, hc, e'⟩ := hc (k + l)
      obtain ⟨g, rfl⟩ := pdEnv_le hϖ hc
      convert add_mem ih (mul_mem (pow_mem (natCast_mem _ p) l) (eval_mem_polynomialModFil T m g)) using 1
      rw [coe_eval₂RingHom] at e'
      rw [← add_assoc]
      linear_combination π ^ k * e' + p ^ l * g.eval₂ ι T * e
  obtain ⟨l, ⟨a, ha⟩, hl⟩ := ((hl m k).and (Filter.eventually_ge_atTop k)).exists
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
  convert add_mem (add_mem (h1 l) (iota_mem_polynomialModFil T m a))
    (mem_polynomialModFil_of_mem_fil _ (Ideal.mul_mem_left _ (π ^ k) ha)) using 1
  linear_combination ι a * e

theorem mem_of_mem_Acris {x : B} (hx : x ∈ Acris p R) : x ∈ S := by
  obtain ⟨f, s, hs, rfl⟩ := exists_near_of_mem_Acris hϖ hx 0
  exact add_mem (Subring.mem_iInf.2 fun _ => eval_mem_polynomialModFil ..) (by simpa using hs)

theorem transcendental_log {u : B} (hu : IsLog p R (π * ι (teichmuller p ϖ)) u) :
    Transcendental S u := by
  intro h
  obtain ⟨b, hb, hi⟩ := h.exists_integral_multiple
  refine hb (Subtype.ext (eq_zero_of_mul_log hϖ hu b.2 (mem_of_isIntegral hϖ (fun k => ?_) hi)))
  have hN : p ^ k ≤ 2 * p ^ (k + 1) :=
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (k.le_add_right 1)).trans (by omega)
  convert mul_mem (Subring.mem_iInf.1 b.2 _) (add_mem
    (mul_mem (natCast_mem _ p) (antitone_Sm _ hN (log_sub_mem_polynomialModFil hu k)))
    (mul_mem (pow_mem (neg_mem (one_mem _)) (p ^ (k + 1) - 1))
      (pow_mem (self_mem_polynomialModFil ..) (p ^ (k + 1))))) using 1
  change _ * ((b : B) * u) = _
  linear_combination b * (-1) ^ (p ^ (k + 1) - 1) * T ^ p ^ (k + 1) * p_mul_inv (p := p) (R := R)

omit hϖ

variable (C)
include C

theorem sharp_eq_of_isLog {u : B} (hu : IsLog p R (π * ι (teichmuller p ϖ)) u) :
    sharp p R C ϖ = p := by
  have h : T ∈ fil p R 1 := by
    have := sub_mem (hu 0) (fil_anti one_le_two (hu 1))
    simpa [elementT] using this
  have := congrArg (thetaP p R C) (p_mul_tee_eq_teichmuller_sub_p ϖ)
  rw [map_mul, mem_fil_one.1 h, thetaP_iota, map_sub, mul_zero, eq_comm, sub_eq_zero] at this
  exact this.trans (map_natCast _ _)

theorem IsLogTeichmullerDivP.not_mem_Bcris {u : B} (h : IsLogTeichmullerDivP p R u) : toB p R u ∉ Bcris p R := by
  intro hB
  obtain ⟨ϖ, hu⟩ := h
  have hϖ := sharp_eq_of_isLog C hu
  obtain ⟨a, ha, b, hb, hb0, e⟩ := exists_frac_of_mem_Bcris C hB
  rw [← map_mul, (IsFractionRing.injective _ _).eq_iff, mul_comm] at e
  exact hb0 (eq_zero_of_mul_log hϖ hu (mem_of_mem_Acris hϖ hb) (e ▸ mem_of_mem_Acris hϖ ha))

theorem mem_Bcris_of_isIntegral {x : B} {n : ℕ} (h : toB p R x ∈ Bst p R) (hn : n ≠ 0)
    (ha : (iota p R).IsIntegralElem (n * x)) : toB p R x ∈ Bcris p R := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  have : CharZero B := (thetaP p R C).charZero
  obtain ⟨u, ϖ, hu⟩ := exists_isLogTeichmullerDivP (p := p) (R := R) C
  have hϖ := sharp_eq_of_isLog C hu
  have h1 : Bst p R ≤ (Algebra.adjoin (Bcris p R) {toB p R u}).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro y (hy | ⟨u', hu', rfl⟩)
    · exact Subalgebra.algebraMap_mem _ (⟨y, hy⟩ : Bcris p R)
    · have : toB p R (u' - u) ∈ Bcris p R :=
        Subring.subset_closure (.inl ⟨_, hu'.sub_mem C ⟨ϖ, hu⟩, rfl⟩)
      rw [← sub_add_cancel u' u, map_add]
      exact add_mem (Subalgebra.algebraMap_mem _ (⟨_, this⟩ : Bcris p R))
        (Algebra.self_mem_adjoin_singleton (Bcris p R) (toB p R u))
  refine mem_of_transcendental (transcendental_log hϖ hu) (fun y hy => ?_) ?_ (h1 h)
  · obtain ⟨a, ha, b, hb, e⟩ := exists_frac_of_mem_Bcris C hy
    exact ⟨a, mem_of_mem_Acris hϖ ha, b, mem_of_mem_Acris hϖ hb, e⟩
  · obtain ⟨P, hP, hP0⟩ := ha
    let j : Ainf p R →+* (⨅ m, PolynomialPlusFiltration (elementT ϖ) m : Subring B) :=
      (iota p R).codRestrict _ fun _ => Subring.mem_iInf.2 fun _ => iota_mem_polynomialModFil ..
    refine IsAlgebraic.of_smul (y := (n : (⨅ m, PolynomialPlusFiltration (elementT ϖ) m : Subring B)))
      (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hn)) (IsIntegral.isAlgebraic ?_)
    exact ⟨P.map j, hP.map j, by rw [eval₂_map]; exact hP0⟩

end PeriodRingTheory
