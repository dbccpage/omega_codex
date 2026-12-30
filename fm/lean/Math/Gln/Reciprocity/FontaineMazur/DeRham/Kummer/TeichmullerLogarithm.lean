import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.HolomorphicPeriods

noncomputable section

open PeriodRingTheory WittVector Filter Topology

namespace FontaineMazurTheory.DeRham.Kummer

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

local notation "𝐁" => BB p R C

variable {X : Type} {T : Subring (X → C)} {η : PreTilt R p}

theorem qB_inv_succ_mul_succ (k : ℕ) : padicToTiltCompletion p R C (k + 1 : ℚ_[p])⁻¹ * (k + 1) = 1 := by
  rw [← Nat.cast_succ, ← Nat.cast_succ, ← map_natCast (padicToTiltCompletion p R C), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero), map_one]

variable (p R C) in
theorem summable_inv : Summable fun k : ℕ => ‖padicToTiltCompletion p R C (k + 1 : ℚ_[p])⁻¹‖ * ‖(p : C)‖ ^ (k + 1) := by
  have prime : p.Prime := Fact.out
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖(p : 𝐁)‖⁻¹ (Nat.one_lt_cast.2 prime.one_lt : (1 : ℝ) < p)
  refine ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one N (r := ‖(p : C)‖)
    (by simpa using IsC.norm_p R))).of_nonneg_of_le (fun _ => by positivity) fun k => ?_
  gcongr
  obtain ⟨v, u, hu, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd k.succ_ne_zero p prime.ne_one
  have unit : ‖(u : 𝐁)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ u).eq_of_not_lt fun lt => by
    obtain ⟨a, b, h⟩ := (prime.coprime_iff_not_dvd.2 hu).isCoprime
    have h : (a : 𝐁) * p + b * u = 1 := by simpa using congrArg (Int.cast : ℤ → 𝐁) h
    have := IsUltrametricDist.norm_add_le_max ((a : 𝐁) * p) (b * u)
    rw [h, norm_one, norm_mul, norm_mul] at this
    exact this.not_gt (max_lt
      (mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one _ _) (norm_nonneg _) norm_p_tiltCompletion_lt_one)
      (mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one _ _) (norm_nonneg _) lt))
  have := congrArg norm (qB_inv_succ_mul_succ (p := p) (R := R) (C := C) k)
  rw [norm_mul, norm_one, ← Nat.cast_succ (R := 𝐁), e, Nat.cast_mul, Nat.cast_pow, norm_mul, unit, mul_one,
    norm_pow] at this
  rw [eq_inv_of_mul_eq_one_left this, ← inv_pow]
  calc _ ≤ ((p : ℝ) ^ N) ^ v := by gcongr
    _ ≤ _ := by
      rw [pow_right_comm]
      gcongr
      exact_mod_cast Nat.le_of_dvd k.succ_pos ⟨u, e⟩

variable (p R C) in
def logCoeff (k : ℕ) : 𝐁 := padicToTiltCompletion p R C ((-1) ^ k / (k + 1 : ℚ_[p]))

theorem logCoeff_eq (k : ℕ) : logCoeff p R C k = (-1) ^ k * padicToTiltCompletion p R C (k + 1 : ℚ_[p])⁻¹ := by
  rw [logCoeff, div_eq_mul_inv, map_mul, map_pow, map_neg, map_one]

variable (p R C) in
theorem summable_logCoeff (m : ℕ) : Summable fun k : ℕ => ‖logCoeff p R C (k + m)‖ * ‖(p : C)‖ ^ k := by
  refine (summable_mul_right_iff (pow_ne_zero (m + 1) (norm_p_pos p C).ne')).1 ?_
  refine ((summable_nat_add_iff m).2 (summable_inv p R C)).congr fun k => ?_
  rw [logCoeff_eq, norm_mul, norm_pow, norm_neg, norm_one]
  ring

def logTail (m : ℕ) (z : 𝐁) : 𝐁 := ∑' k, logCoeff p R C (k + m) * z ^ k

theorem norm_term_le {z : 𝐁} (h : ‖z‖ ≤ ‖(p : C)‖) (c : 𝐁) (k : ℕ) : ‖c * z ^ k‖ ≤ ‖c‖ * ‖(p : C)‖ ^ k := by
  rw [norm_mul, norm_pow]; gcongr

variable (p R C) in
theorem exists_norm_logTail_le (m : ℕ) : ∃ M : ℝ, ∀ z : 𝐁, ‖z‖ ≤ ‖(p : C)‖ → ‖logTail m z‖ ≤ M :=
  ⟨_, fun _ h => tsum_of_norm_bounded (summable_logCoeff p R C m).hasSum fun _ => norm_term_le h _ _⟩

theorem norm_sharp_sub_one_le (h : ‖sharp p R C η - 1‖ ≤ ‖(p : C)‖) : ‖sharp p R C (η - 1)‖ ≤ ‖(p : C)‖ := by
  have := norm_sharp_add_sub' (C := C) (η - 1) 1
  rw [show η - 1 + 1 = η by ring, map_one, add_comm, ← sub_sub] at this
  exact norm_le_of_near h this

theorem norm_sharp_sub_one_lt' (h : ‖sharp p R C η - 1‖ ≤ ‖(p : C)‖) : ‖sharp p R C (η - 1)‖ < 1 :=
  (norm_sharp_sub_one_le h).trans_lt (IsC.norm_p R)

theorem norm_teichmuller_sub_one_le (h : ‖sharp p R C η - 1‖ ≤ ‖(p : C)‖) :
    ‖ιb p R C (teichmuller p η) - 1‖ ≤ ‖(p : C)‖ := by
  obtain ⟨b, e⟩ := exists_eq_teichmuller_add (teichmuller p η - 1)
  rw [show (teichmuller p η - 1).coeff 0 = η - 1 from 
    (map_sub constantCoeff (teichmuller p η) 1).trans (by rw [map_one]; rfl), mul_comm] at e
  rw [← map_one (ιb p R C), ← map_sub, e, norm_ιb_add_mul]
  exact max_le (norm_sharp_sub_one_le h) ((mul_le_of_le_one_right (norm_nonneg _) (norm_ιb_le b)).trans norm_p_tiltCompletion_le)

theorem teichmullerLog_eq_tsum (h : ‖sharp p R C η - 1‖ ≤ ‖(p : C)‖) :
    lg p R C η = ∑' k, logCoeff p R C k * (ιb p R C (teichmuller p η) - 1) ^ (k + 1) := by
  have small := norm_teichmuller_sub_one_le h
  refine tendsto_nhds_unique (tendsto_teichmullerLog (norm_sharp_sub_one_lt' h)) ?_
  obtain ⟨z, hz⟩ : ∃ z, ιb p R C (teichmuller p η) = z + 1 := ⟨_, (sub_add_cancel _ 1).symm⟩
  rw [hz, add_sub_cancel_right] at small ⊢
  have succ (n : ℕ) : p ^ n - 1 + 1 = p ^ n := Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  have choose (n k : ℕ) : ((p ^ n).choose (k + 1) : 𝐁) =
      p ^ n * ((p ^ n - 1).choose k * padicToTiltCompletion p R C (k + 1 : ℚ_[p])⁻¹) := by
    have := congrArg (Nat.cast : ℕ → 𝐁) (Nat.add_one_mul_choose_eq (p ^ n - 1) k)
    rw [succ] at this
    push_cast at this
    rw [← mul_assoc, this, mul_right_comm, mul_assoc, qB_inv_succ_mul_succ, mul_one]
  have lim (k : ℕ) : Tendsto (fun n : ℕ => ((p ^ n - 1).choose k : 𝐁)) atTop (𝓝 ((-1) ^ k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C))).mul
        (ih.mul_const (padicToTiltCompletion p R C (k + 1 : ℚ_[p])⁻¹))).sub ih
      rw [zero_mul, zero_sub, ← mul_neg_one, ← pow_succ] at this
      refine this.congr fun n => ?_
      rw [← choose, sub_eq_iff_eq_add', ← Nat.cast_add, ← Nat.choose_succ_succ', succ]
  simp only [logCoeff_eq]
  refine (tendsto_tsum_of_dominated_convergence (summable_inv p R C)
    (fun k => ((lim k).mul_const _).mul_const _) (.of_forall fun n k => ?_)).congr fun n => ?_
  · rw [mul_assoc]
    exact (norm_mul_le_of_le (IsUltrametricDist.norm_natCast_le_one _ _) (norm_term_le small _ _)).trans_eq (one_mul _)
  · rw [Units.eq_inv_mul_iff_mul_eq, Units.val_pow_eq_pow_val, coe_pB_eq_p, tsum_eq_sum (s := Finset.range (p ^ n)),
      add_pow, Finset.sum_range_succ', Finset.mul_sum]
    · simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right, choose]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · intro k hk
      rw [Nat.choose_eq_zero_of_lt (by have := succ n; simp at hk; omega)]
      simp

theorem teichmullerLog_eq_add_tail (h : ‖sharp p R C η - 1‖ ≤ ‖(p : C)‖) (m : ℕ) :
    lg p R C η = logSum (padicToTiltCompletion p R C) m (ιb p R C (teichmuller p η) - 1) +
      (ιb p R C (teichmuller p η) - 1) ^ (m + 1) * logTail m (ιb p R C (teichmuller p η) - 1) := by
  have small := norm_teichmuller_sub_one_le h
  rw [teichmullerLog_eq_tsum h]
  generalize ιb p R C (teichmuller p η) - 1 = z at small
  refine (HasSum.sum_range_add (k := m) ?_).tsum_eq
  exact (((summable_logCoeff p R C m).of_norm_bounded fun _ => norm_term_le small _ _).hasSum.mul_left
    (z ^ (m + 1))).congr_fun fun k => by ring

variable (p R C) in
theorem exists_norm_teichmullerLog_le : ∃ M : ℝ, ∀ η, ‖sharp p R C η - 1‖ ≤ ‖(p : C)‖ → ‖lg p R C η‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_logTail_le p R C 0
  refine ⟨‖(p : C)‖ * M, fun η h => ?_⟩
  rw [teichmullerLog_eq_add_tail h 0, logSum, Finset.sum_range_zero, zero_add, zero_add, pow_one]
  exact norm_mul_le_of_le (norm_teichmuller_sub_one_le h) (hM _ (norm_teichmuller_sub_one_le h))

section

variable {y : X → PreTilt R p}

theorem teichmuller_sub_one_mem (h : y ∈ tilt p R T) :
    (fun s => ιb p R C (teichmuller p (y s)) - 1) ∈ periods p R T :=
  Subring.sub_mem _ (ιb_mem_periods (teichmuller_mem_witt h)) (one_mem _)

theorem IsUniform.logTail_mem (hT : IsUniform T) (h : y ∈ tilt p R T)
    (small : ∀ s, ‖sharp p R C (y s) - 1‖ ≤ ‖(p : C)‖) (m : ℕ) :
    (fun s => logTail m (ιb p R C (teichmuller p (y s)) - 1)) ∈ Kummer.periods p R T :=
  hT.periods.tsum (fun k => hT.periods.const_mul _ (Subring.pow_mem _ (teichmuller_sub_one_mem h) k))
    (summable_logCoeff p R C m) fun _ s => norm_term_le (norm_teichmuller_sub_one_le (small s)) _ _

theorem IsUniform.teichmullerLog_mem_periods (hT : IsUniform T) (h : y ∈ tilt p R T)
    (small : ∀ s, ‖sharp p R C (y s) - 1‖ ≤ ‖(p : C)‖) : (fun s => lg p R C (y s)) ∈ Kummer.periods p R T := by
  simp only [fun s => teichmullerLog_eq_add_tail (small s) 0, logSum, Finset.sum_range_zero, zero_add, pow_one]
  exact Subring.mul_mem _ (teichmuller_sub_one_mem h) (hT.logTail_mem h small 0)

end

theorem pow_appr_eq {M : Type} [Monoid M] {ζ : M} {n m : ℕ} (h : ζ ^ p ^ n = 1) {κ : ℤ_[p]}
    (dvd : (p : ℤ_[p]) ^ n ∣ κ - m) : ζ ^ κ.appr n = ζ ^ m :=
  pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1
    (PadicInt.zmod_congr_of_sub_mem_span n κ _ _ (PadicInt.appr_spec n κ) (Ideal.mem_span_singleton.2 dvd))) h

variable (p R C) in
theorem exists_exponents : ∃ ζ : ℕ → C, (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) ∧ ∀ η, sharp p R C η = 1 →
    ∃ κ : ℤ_[p], lg p R C η = padicToTiltCompletion p R C κ * tB p R C ∧ ∀ n, sharp p R C (rt n η) = ζ n ^ κ.appr n := by
  have prime : p.Prime := Fact.out
  obtain ⟨ε, ht, one, prim⟩ : ∃ ε, tB p R C = lg p R C ε ∧ sharp p R C ε = 1 ∧
      ∀ n, IsPrimitiveRoot (sharp p R C (rt n ε)) (p ^ n) := by
    obtain ⟨ε, -, ht, prim, -⟩ := (exists_cyclotomicPeriod_associated p R C).choose_spec
    have one : sharp p R C (ε ^ p) = 1 := by rw [map_pow, prim.pow_eq_one]
    refine ⟨_, ht, one, ?_⟩
    rintro (_ | n)
    · rw [tiltRoot_zero₃, one]; simp
    refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow ?_ (by rw [← map_pow, tiltRoot_pow₃, one]))
    rw [map_pow (rt _), tiltRoot_succ_pow₂, ← map_pow, tiltRoot_pow₃]
    exact prim.ne_one prime.one_lt
  have step (η) (h : sharp p R C η = 1) (n : ℕ) : ∃ (m : ℕ) (η' : PreTilt R p), sharp p R C η' = 1 ∧
      sharp p R C (rt n η) = sharp p R C (rt n ε) ^ m ∧ lg p R C η = m * tB p R C + p ^ n * lg p R C η' := by
    obtain ⟨m, -, hm⟩ := (prim n).eq_pow_of_pow_eq_one (ξ := sharp p R C (rt n η)) (by rw [← map_pow, tiltRoot_pow₃, h])
    obtain ⟨η', h', e⟩ := exists_mul_of_sharp_eq (C := C) (x := rt n η) (y := rt n ε ^ m) (by rw [map_pow, hm])
      (by rw [map_pow]; exact pow_ne_zero _ ((prim n).ne_zero (pow_ne_zero _ prime.ne_zero)))
    refine ⟨m, η', h', hm.symm, ?_⟩
    rw [← tiltRoot_pow₃ n η, e, mul_pow, pow_right_comm, tiltRoot_pow₃, teichmullerLog_mul (norm_sharp_sub_one (by simp [one]))
      (norm_sharp_sub_one (by simp [h'])), teichmullerLog_pow₂ (norm_sharp_sub_one one), teichmullerLog_pow₂ (norm_sharp_sub_one h'), ht,
      Nat.cast_pow]
  have range (η) (h : sharp p R C η = 1) : lg p R C η ∈ Set.range fun κ : ℤ_[p] => padicToTiltCompletion p R C κ * tB p R C := by
    obtain ⟨M, hM⟩ := exists_norm_teichmullerLog_le p R C
    choose m η' h' _ e using step η h
    have cont : Continuous fun κ : ℤ_[p] => padicToTiltCompletion p R C κ * tB p R C :=
      ((exists_padicToTiltCompletion p R C).choose_spec.1.comp continuous_subtype_val).mul_const _
    refine (isCompact_range cont).isClosed.mem_of_tendsto
      (b := atTop) (f := fun n => (m n : 𝐁) * tB p R C) ?_ (.of_forall fun n => ⟨(m n : ℤ_[p]), by simp⟩)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => ‖(p : 𝐁)‖ ^ n * M) (fun _ => by positivity) (fun n => ?_) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : 𝐁)) norm_p_tiltCompletion_lt_one).mul_const M)
    rw [e n, sub_add_cancel_left, norm_neg]
    exact norm_mul_le_of_le (norm_pow_le _ _) (hM _ (by simp [h']))
  refine ⟨_, prim, fun η h => ?_⟩
  obtain ⟨κ, hκ⟩ := range η h
  refine ⟨κ, hκ.symm, fun n => ?_⟩
  obtain ⟨m, η', h', hm, e⟩ := step η h n
  obtain ⟨κ', hκ'⟩ := range η' h'
  rw [hm, pow_appr_eq (prim n).pow_eq_one]
  refine ⟨κ', PadicInt.ext ((padicToTiltCompletion p R C).injective (mul_right_cancel₀ period_tB_ne_zero ?_))⟩
  push_cast
  simp only [map_sub, map_mul, map_pow, map_natCast] at hκ hκ' ⊢
  linear_combination hκ + e - (p : 𝐁) ^ n * hκ'

end FontaineMazurTheory.DeRham.Kummer
