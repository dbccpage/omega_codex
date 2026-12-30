import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
section

open IsLocalRing

namespace PeriodModule.AdicLimitSeries
variable {R : Type} [CommRing R] [IsLocalRing R]

def IsLimM (s : ℕ → R) (L : R) : Prop := ∀ K : ℕ, ∃ M, ∀ n, M ≤ n → L - s n ∈ maximalIdeal R ^ K

theorem smod_iff (I : Ideal R) (n : ℕ) (x y : R) : x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem lim_unique (hc : IsAdicComplete (maximalIdeal R) R) {s : ℕ → R} {L L' : R} (h1 : IsLimM s L)
    (h2 : IsLimM s L') : L = L' := by
  refine sub_eq_zero.mp (IsHausdorff.haus hc.toIsHausdorff _ fun K => ?_)
  rw [smod_iff]
  obtain ⟨M1, h1⟩ := h1 K
  obtain ⟨M2, h2⟩ := h2 K
  have := Ideal.sub_mem _ (h1 (max M1 M2) (le_max_left _ _)) (h2 (max M1 M2) (le_max_right _ _))
  simpa using this

theorem lim_exists (hc : IsAdicComplete (maximalIdeal R) R) {s : ℕ → R}
    (h : ∀ n, s (n + 1) - s n ∈ maximalIdeal R ^ n) : ∃ L, IsLimM s L := by
  have key : ∀ m n, m ≤ n → s n - s m ∈ maximalIdeal R ^ m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := Ideal.add_mem _ (Ideal.pow_le_pow_right hmn (h n)) ih
      simpa using this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec hc.toIsPrecomplete (f := s) fun {m n} hmn => by
    rw [smod_iff, ← neg_sub, neg_mem_iff]
    exact key m n hmn
  refine ⟨L, fun K => ⟨K, fun n hn => ?_⟩⟩
  have := (smod_iff _ _ _ _).1 (hL n)
  rw [← neg_sub, neg_mem_iff]
  exact Ideal.pow_le_pow_right hn this

theorem lim_const (c : R) : IsLimM (fun _ => c) c := fun K => ⟨0, fun n _ => by simp⟩

theorem lim_add {s t : ℕ → R} {L L' : R} (h1 : IsLimM s L) (h2 : IsLimM t L') :
    IsLimM (fun n => s n + t n) (L + L') := by
  intro K
  obtain ⟨M1, h1⟩ := h1 K
  obtain ⟨M2, h2⟩ := h2 K
  refine ⟨max M1 M2, fun n hn => ?_⟩
  have := Ideal.add_mem _ (h1 n (le_of_max_le_left hn)) (h2 n (le_of_max_le_right hn))
  rw [show L + L' - (s n + t n) = (L - s n) + (L' - t n) by ring]
  exact this

theorem lim_mul {s t : ℕ → R} {L L' : R} (h1 : IsLimM s L) (h2 : IsLimM t L') :
    IsLimM (fun n => s n * t n) (L * L') := by
  intro K
  obtain ⟨M1, h1⟩ := h1 K
  obtain ⟨M2, h2⟩ := h2 K
  refine ⟨max M1 M2, fun n hn => ?_⟩
  have := Ideal.add_mem _ (Ideal.mul_mem_left _ L (h2 n (le_of_max_le_right hn)))
    (Ideal.mul_mem_right (t n) _ (h1 n (le_of_max_le_left hn)))
  rw [show L * L' - s n * t n = L * (L' - t n) + (L - s n) * t n by ring]
  exact this

theorem lim_of_shift {s : ℕ → R} {L : R} (N : ℕ) (h : IsLimM (fun n => s (n + N)) L) : IsLimM s L := by
  intro K
  obtain ⟨M, hM⟩ := h K
  refine ⟨M + N, fun n hn => ?_⟩
  have := hM (n - N) (by omega)
  simp only at this
  rwa [Nat.sub_add_cancel (by omega)] at this

theorem lim_congr {s t : ℕ → R} {L : R} (h : IsLimM s L) (hst : ∀ n, t n - s n ∈ maximalIdeal R ^ n) :
    IsLimM t L := by
  intro K
  obtain ⟨M, hM⟩ := h K
  refine ⟨max M K, fun n hn => ?_⟩
  have := Ideal.sub_mem _ (hM n (le_of_max_le_left hn))
    (Ideal.pow_le_pow_right (le_of_max_le_right hn) (hst n))
  rw [show L - t n = (L - s n) - (t n - s n) by ring]
  exact this

theorem lim_of_ev {s : ℕ → R} {L : R} (M : ℕ) (h : ∀ n, M ≤ n → s n = L) : IsLimM s L :=
  fun _ => ⟨M, fun n hn => by simp [h n hn]⟩

def adicPartialSum (π : R) (y : ℕ → R) (N : ℕ) : R := ∑ n ∈ Finset.range N, π ^ n * y n

noncomputable def adicSeriesSum (π : R) (y : ℕ → R) : R := Classical.epsilon (IsLimM (adicPartialSum π y))

theorem isLimM_partialSum_ssum (hc : IsAdicComplete (maximalIdeal R) R) {π : R} (hπ : π ∈ maximalIdeal R) (y : ℕ → R) :
    IsLimM (adicPartialSum π y) (adicSeriesSum π y) := by
  refine Classical.epsilon_spec (lim_exists hc fun n => ?_)
  rw [adicPartialSum, adicPartialSum, Finset.sum_range_succ, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ n)

theorem adicSeriesSum_eq_of_limit (hc : IsAdicComplete (maximalIdeal R) R) {π : R} (hπ : π ∈ maximalIdeal R) {y : ℕ → R} {L : R}
    (h : IsLimM (adicPartialSum π y) L) : adicSeriesSum π y = L :=
  lim_unique hc (isLimM_partialSum_ssum hc hπ y) h

theorem adicPartialSum_add (π : R) (y : ℕ → R) (N M : ℕ) :
    adicPartialSum π y (N + M) = adicPartialSum π y N + π ^ N * adicPartialSum π (fun m => y (N + m)) M := by
  rw [adicPartialSum, Finset.sum_range_add, adicPartialSum, adicPartialSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_add]; ring

theorem ssum_eq_partialSum_add_tail (hc : IsAdicComplete (maximalIdeal R) R) {π : R} (hπ : π ∈ maximalIdeal R) (y : ℕ → R)
    (N : ℕ) : adicSeriesSum π y = adicPartialSum π y N + π ^ N * adicSeriesSum π (fun m => y (N + m)) := by
  refine adicSeriesSum_eq_of_limit hc hπ (lim_of_shift N ?_)
  have := lim_add (lim_const (adicPartialSum π y N)) (lim_mul (lim_const (π ^ N)) (isLimM_partialSum_ssum hc hπ fun m => y (N + m)))
  refine fun K => (this K).imp fun M hM n hn => ?_
  show _ - adicPartialSum π y (n + N) ∈ _
  rw [add_comm n N, adicPartialSum_add]
  exact hM n hn

end PeriodModule.AdicLimitSeries
end
section

open IsLocalRing Nat

namespace PeriodModule.IntLocalizedAtPrime
variable (p : ℕ) [Fact p.Prime]

def idealSpanPrime : Ideal ℤ := Ideal.span {(p : ℤ)}

instance isPrime_idp : (idealSpanPrime p).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).2 (Nat.prime_iff_prime_int.mp Fact.out)

abbrev IntLocalizedAtPrime₂ : Type := Localization.AtPrime (idealSpanPrime p)

instance isDomain_Zloc : IsDomain (IntLocalizedAtPrime₂ p) :=
  IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _)

theorem natCast_localization_ne_zero (n : ℕ) (hn : n ≠ 0) : (n : IntLocalizedAtPrime₂ p) ≠ 0 := by
  have hinj := IsLocalization.injective (IntLocalizedAtPrime₂ p) (Ideal.primeCompl_le_nonZeroDivisors (idealSpanPrime p))
  intro h
  have : algebraMap ℤ (IntLocalizedAtPrime₂ p) (n : ℤ) = algebraMap ℤ (IntLocalizedAtPrime₂ p) 0 := by simpa using h
  exact hn (by exact_mod_cast hinj this)

theorem mem_compl {r : ℕ} (hr : ¬ p ∣ r) : (r : ℤ) ∈ (idealSpanPrime p).primeCompl := by
  change (r : ℤ) ∉ idealSpanPrime p
  rw [idealSpanPrime, Ideal.mem_span_singleton]
  exact_mod_cast hr

theorem fac_split (n : ℕ) : ¬ p ∣ ordCompl[p] n ! ∧ ordProj[p] n ! * ordCompl[p] n ! = n ! ∧
    (n !).factorization p ≤ n := by
  have hp : p.Prime := Fact.out
  refine ⟨Nat.not_dvd_ordCompl hp (factorial_ne_zero n), Nat.ordProj_mul_ordCompl_eq_self _ _, ?_⟩
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial_le (p := p) n

noncomputable def primePowDivFactorial (n : ℕ) : IntLocalizedAtPrime₂ p :=
  IsLocalization.mk' (IntLocalizedAtPrime₂ p) ((p : ℤ) ^ (n - (n !).factorization p))
    (⟨(ordCompl[p] n ! : ℕ), mem_compl p (fac_split p n).1⟩ : (idealSpanPrime p).primeCompl)

theorem expCoeff_mul_factorial (n : ℕ) : primePowDivFactorial p n * (n ! : IntLocalizedAtPrime₂ p) = (p : IntLocalizedAtPrime₂ p) ^ n := by
  obtain ⟨-, h2, h3⟩ := fac_split p n
  have hs := IsLocalization.mk'_spec (IntLocalizedAtPrime₂ p) ((p : ℤ) ^ (n - (n !).factorization p))
    (⟨(ordCompl[p] n ! : ℕ), mem_compl p (fac_split p n).1⟩ : (idealSpanPrime p).primeCompl)
  simp only [map_pow, map_natCast] at hs
  have hs' : primePowDivFactorial p n * ((ordCompl[p] n ! : ℕ) : IntLocalizedAtPrime₂ p) = (p : IntLocalizedAtPrime₂ p) ^ (n - (n !).factorization p) := hs
  have e : ((n ! : ℕ) : IntLocalizedAtPrime₂ p) = ((ordProj[p] n ! * ordCompl[p] n ! : ℕ) : IntLocalizedAtPrime₂ p) := by rw [h2]
  rw [e, Nat.cast_mul, mul_comm ((ordProj[p] n ! : ℕ) : IntLocalizedAtPrime₂ p), ← mul_assoc, hs']
  push_cast
  rw [← pow_add, Nat.sub_add_cancel h3]

theorem expCoeff_zero : primePowDivFactorial p 0 = 1 := by
  have := expCoeff_mul_factorial p 0
  simpa using this

theorem expCoeff_one : primePowDivFactorial p 1 = p := by
  have := expCoeff_mul_factorial p 1
  simpa using this

theorem expCoeff_mul_choose {n i : ℕ} (h : i ≤ n) : primePowDivFactorial p n * (n.choose i : IntLocalizedAtPrime₂ p) = primePowDivFactorial p i * primePowDivFactorial p (n - i) := by
  have hne : ((i ! * (n - i)! : ℕ) : IntLocalizedAtPrime₂ p) ≠ 0 := natCast_localization_ne_zero p _ (by positivity)
  refine mul_right_cancel₀ hne ?_
  have h1 := Nat.choose_mul_factorial_mul_factorial h
  have e1 : primePowDivFactorial p n * (n.choose i : IntLocalizedAtPrime₂ p) * ((i ! * (n - i)! : ℕ) : IntLocalizedAtPrime₂ p) = primePowDivFactorial p n * (n ! : IntLocalizedAtPrime₂ p) := by
    rw [← h1]; push_cast; ring
  rw [e1, expCoeff_mul_factorial]
  have e2 : primePowDivFactorial p i * primePowDivFactorial p (n - i) * ((i ! * (n - i)! : ℕ) : IntLocalizedAtPrime₂ p) =
      (primePowDivFactorial p i * (i ! : IntLocalizedAtPrime₂ p)) * (primePowDivFactorial p (n - i) * ((n - i)! : IntLocalizedAtPrime₂ p)) := by push_cast; ring
  rw [e2, expCoeff_mul_factorial, expCoeff_mul_factorial, ← pow_add, Nat.add_sub_cancel' h]

theorem succ_mul_expCoeff_succ (n : ℕ) : ((n + 1 : ℕ) : IntLocalizedAtPrime₂ p) * primePowDivFactorial p (n + 1) = p * primePowDivFactorial p n := by
  refine mul_right_cancel₀ (natCast_localization_ne_zero p (n !) (factorial_ne_zero n)) ?_
  have e1 : ((n + 1 : ℕ) : IntLocalizedAtPrime₂ p) * primePowDivFactorial p (n + 1) * (n ! : IntLocalizedAtPrime₂ p) = primePowDivFactorial p (n + 1) * ((n + 1)! : ℕ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [e1, expCoeff_mul_factorial, mul_assoc, expCoeff_mul_factorial, pow_succ, mul_comm]

variable {p}

theorem unit_of_compl {R : Type} [CommRing R] [IsLocalRing R] (hp : (p : R) ∈ maximalIdeal R)
    (y : (idealSpanPrime p).primeCompl) : IsUnit ((Int.castRingHom R) (y : ℤ)) := by
  have hy : (y : ℤ) ∉ Ideal.span {(p : ℤ)} := y.2
  rw [Ideal.mem_span_singleton] at hy
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  obtain ⟨a, b, hab⟩ := (Irreducible.coprime_iff_not_dvd hpr.irreducible).2 hy
  by_contra hu
  have hm : ((y : ℤ) : R) ∈ maximalIdeal R := (mem_maximalIdeal _).2 hu
  have : ((a * p + b * y : ℤ) : R) ∈ maximalIdeal R := by
    push_cast
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ hm)
  rw [hab, Int.cast_one] at this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

noncomputable def localizedIntMap {R : Type} [CommRing R] [IsLocalRing R] (hp : (p : R) ∈ maximalIdeal R) : IntLocalizedAtPrime₂ p →+* R :=
  IsLocalization.lift (M := (idealSpanPrime p).primeCompl) (g := Int.castRingHom R) (unit_of_compl hp)

end PeriodModule.IntLocalizedAtPrime
end
section

open IsLocalRing Nat PeriodModule.AdicLimitSeries PeriodModule.IntLocalizedAtPrime

namespace PeriodModule.ExpSeriesCoefficients
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsLocalRing R]

noncomputable def wc (hp : (p : R) ∈ maximalIdeal R) (n : ℕ) : R := localizedIntMap hp (primePowDivFactorial p n)

theorem primePowDivFactorial_zero (hp : (p : R) ∈ maximalIdeal R) : wc hp 0 = 1 := by rw [wc, expCoeff_zero, map_one]
theorem primePowDivFactorial_one (hp : (p : R) ∈ maximalIdeal R) : wc hp 1 = p := by rw [wc, expCoeff_one, map_natCast]
theorem primePowDivFactorial_mul_factorial (hp : (p : R) ∈ maximalIdeal R) (n : ℕ) : wc hp n * (n ! : R) = (p : R) ^ n := by
  have := congrArg (localizedIntMap hp) (expCoeff_mul_factorial p n)
  simpa [wc] using this
theorem wc_mul_choose (hp : (p : R) ∈ maximalIdeal R) {n i : ℕ} (h : i ≤ n) :
    wc hp n * (n.choose i : R) = wc hp i * wc hp (n - i) := by
  have := congrArg (localizedIntMap hp) (expCoeff_mul_choose p h)
  simpa [wc] using this
theorem succ_mul_primePowDivFactorial_succ (hp : (p : R) ∈ maximalIdeal R) (n : ℕ) : ((n + 1 : ℕ) : R) * wc hp (n + 1) = p * wc hp n := by
  have := congrArg (localizedIntMap hp) (succ_mul_expCoeff_succ p n)
  simpa [wc] using this

noncomputable def eterm (hp : (p : R) ∈ maximalIdeal R) (u : R) (n : ℕ) : R := wc hp n * u ^ n

noncomputable def auxTermOne (hp : (p : R) ∈ maximalIdeal R) (u : R) : R := adicSeriesSum (p : R) (eterm hp u)

omit [IsLocalRing R] in
theorem tri_sum (f : ℕ → ℕ → R) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), f i (n - i) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), f i j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (N + 1 - i), f i j),
      Finset.sum_range_succ (fun i => f i (N - i))]
    have e1 : ∀ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1 - i), f i j =
        ∑ j ∈ Finset.range (N - i), f i j + f i (N - i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show N + 1 - i = N - i + 1 by omega, Finset.sum_range_succ]
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
    simp
    ring

theorem adicPartialSum_exp_add_eq (hp : (p : R) ∈ maximalIdeal R) (u v : R) (N : ℕ) :
    adicPartialSum (p : R) (eterm hp (u + v)) N = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
      (p : R) ^ i * eterm hp u i * ((p : R) ^ j * eterm hp v j) := by
  rw [← tri_sum, adicPartialSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eterm, add_pow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := by rw [Finset.mem_range] at hi; omega
  have e := wc_mul_choose hp hin
  have ep : (p : R) ^ n = (p : R) ^ i * (p : R) ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hin]
  rw [eterm, eterm, ep]
  linear_combination ((p : R) ^ i * (p : R) ^ (n - i) * u ^ i * v ^ (n - i)) * e

theorem adicPartialSum_exp_mul_sub_mem (hp : (p : R) ∈ maximalIdeal R) (u v : R) (N : ℕ) :
    adicPartialSum (p : R) (eterm hp u) N * adicPartialSum (p : R) (eterm hp v) N - adicPartialSum (p : R) (eterm hp (u + v)) N ∈
      maximalIdeal R ^ N := by
  rw [adicPartialSum_exp_add_eq, adicPartialSum, adicPartialSum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [← Finset.sum_range_add_sum_Ico _ (show N - i ≤ N by omega), add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  have hm : (p : R) ^ (i + j) ∈ maximalIdeal R ^ N :=
    Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hp _)
  rw [show (p : R) ^ i * eterm hp u i * ((p : R) ^ j * eterm hp v j) =
    (p : R) ^ (i + j) * (eterm hp u i * eterm hp v j) by rw [pow_add]; ring]
  exact Ideal.mul_mem_right _ _ hm

theorem esr_add_eq_mul (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) (u v : R) :
    auxTermOne hp (u + v) = auxTermOne hp u * auxTermOne hp v := by
  refine adicSeriesSum_eq_of_limit hc hp (lim_congr (lim_mul (isLimM_partialSum_ssum hc hp _) (isLimM_partialSum_ssum hc hp _)) fun n => ?_)
  rw [← neg_sub, neg_mem_iff]
  exact adicPartialSum_exp_mul_sub_mem hp u v n

theorem adicPartialSum_exp_eq_one_of_torsion (hp : (p : R) ∈ maximalIdeal R) {t : R} (ht : (p : R) ^ 2 * t = 0) (N : ℕ) :
    adicPartialSum (p : R) (eterm hp t) (N + 1) = 1 := by
  induction N with
  | zero => simp [adicPartialSum, eterm, primePowDivFactorial_zero]
  | succ N ih =>
    rw [adicPartialSum, Finset.sum_range_succ, ← adicPartialSum, ih, eterm]
    rcases N with _ | k
    · simp only [zero_add, pow_one, primePowDivFactorial_one]
      rw [show (p : R) * ((p : R) * t) = (p : R) ^ 2 * t by ring, ht, add_zero]
    · rw [show (p : R) ^ (k + 1 + 1) * (wc hp (k + 1 + 1) * t ^ (k + 1 + 1)) =
        (p : R) ^ k * wc hp (k + 2) * t ^ (k + 1) * ((p : R) ^ 2 * t) by ring, ht]
      simp

theorem torsion_esr_eq_one_of_prime_sq_mul_eq_zero (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) {t : R}
    (ht : (p : R) ^ 2 * t = 0) : auxTermOne hp t = 1 :=
  adicSeriesSum_eq_of_limit hc hp (lim_of_ev 1 fun n hn => by
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    exact adicPartialSum_exp_eq_one_of_torsion hp ht N)

theorem esr_zero_eq_one (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) : auxTermOne hp 0 = 1 :=
  torsion_esr_eq_one_of_prime_sq_mul_eq_zero hc hp (mul_zero _)

theorem expSeries_eq_one_add_sq_mul (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) (u : R) :
    auxTermOne hp u = 1 + (p : R) ^ 2 * (u + adicSeriesSum (p : R) (fun m => eterm hp u (2 + m))) := by
  rw [auxTermOne, ssum_eq_partialSum_add_tail hc hp _ 2]
  simp [adicPartialSum, Finset.sum_range_succ, eterm, primePowDivFactorial_zero, primePowDivFactorial_one]
  ring

end PeriodModule.ExpSeriesCoefficients
end
section

open IsLocalRing Nat PeriodModule.AdicLimitSeries PeriodModule.IntLocalizedAtPrime PeriodModule.ExpSeriesCoefficients

namespace PeriodModule.ExpSeriesDerivation
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsLocalRing R] {K : Type} [NormedField K] [CharZero K]
  (x : R →+* K) (D : R →+ K)

theorem pointDerivation_one (hD : ∀ a b, D (a * b) = x a * D b + x b * D a) : D 1 = 0 := by
  have := hD 1 1
  simp only [mul_one, map_one, one_mul] at this
  linear_combination -this

theorem pointDerivation_natCast (hD : ∀ a b, D (a * b) = x a * D b + x b * D a) (n : ℕ) : D (n : R) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, pointDerivation_one x D hD, add_zero]

theorem pointDerivation_intCast (hD : ∀ a b, D (a * b) = x a * D b + x b * D a) (n : ℤ) : D (n : R) = 0 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using pointDerivation_natCast x D hD m
  · simpa using pointDerivation_natCast x D hD m

theorem pointDerivation_localization (hp : (p : R) ∈ maximalIdeal R) (hD : ∀ a b, D (a * b) = x a * D b + x b * D a) (z : IntLocalizedAtPrime₂ p) :
    D (localizedIntMap hp z) = 0 := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (idealSpanPrime p).primeCompl z
  simp only [eq_intCast] at hs
  have h1 := congrArg (fun y => D (localizedIntMap hp y)) hs
  simp only [map_mul, map_intCast] at h1
  rw [hD, pointDerivation_intCast x D hD, pointDerivation_intCast x D hD, mul_zero, zero_add, map_intCast] at h1
  have hs0 : ((s : ℤ) : K) ≠ 0 := by
    have : (s : ℤ) ≠ 0 := by
      intro h0
      have hm := s.2
      rw [h0] at hm
      exact hm (Ideal.zero_mem _)
    exact_mod_cast this
  exact (mul_eq_zero.1 h1).resolve_left hs0

theorem derivation_zmap_mul (hp : (p : R) ∈ maximalIdeal R) (hD : ∀ a b, D (a * b) = x a * D b + x b * D a) (z : IntLocalizedAtPrime₂ p)
    (y : R) : D (localizedIntMap hp z * y) = x (localizedIntMap hp z) * D y := by
  rw [hD, pointDerivation_localization x D hp hD, mul_zero, add_zero]

theorem pointDerivation_pow_succ (hD : ∀ a b, D (a * b) = x a * D b + x b * D a) (u : R) (n : ℕ) :
    D (u ^ (n + 1)) = ((n + 1 : ℕ) : K) * x u ^ n * D u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hD, ih, map_pow]
    push_cast
    ring

theorem term_eq (hp : (p : R) ∈ maximalIdeal R) (u : R) (n : ℕ) :
    (p : R) ^ n * eterm hp u n = localizedIntMap hp ((p : IntLocalizedAtPrime₂ p) ^ n * primePowDivFactorial p n) * u ^ n := by
  simp [eterm, wc, mul_assoc]

theorem pointDerivation_adicPartialSum_exp (hp : (p : R) ∈ maximalIdeal R) (hD : ∀ a b, D (a * b) = x a * D b + x b * D a) (u : R) (n : ℕ) :
    D (adicPartialSum (p : R) (eterm hp u) (n + 1)) = x (adicPartialSum (p : R) (eterm hp u) n) * ((p : K) ^ 2 * D u) := by
  induction n with
  | zero => simp [adicPartialSum, eterm, primePowDivFactorial_zero, pointDerivation_one x D hD]
  | succ n ih =>
    have s1 : ∀ k, adicPartialSum (p : R) (eterm hp u) (k + 1) = adicPartialSum (p : R) (eterm hp u) k + (p : R) ^ k * eterm hp u k :=
      fun k => Finset.sum_range_succ _ _
    rw [s1 (n + 1), map_add, ih, term_eq, derivation_zmap_mul x D hp hD, pointDerivation_pow_succ x D hD, s1 n, map_add, term_eq]
    have e := congrArg x (succ_mul_primePowDivFactorial_succ hp n)
    simp only [map_mul, map_natCast] at e
    simp only [map_mul, map_pow, map_natCast]
    have e1 : x (localizedIntMap hp (primePowDivFactorial p (n + 1))) = x (wc hp (n + 1)) := rfl
    have e2 : x (localizedIntMap hp (primePowDivFactorial p n)) = x (wc hp n) := rfl
    rw [e1, e2]
    linear_combination ((p : K) ^ (n + 1) * x u ^ n * D u) * e

theorem zero_of_bound {y : K} {r C : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (h : ∀ n : ℕ, ‖y‖ ≤ r ^ n * C) : y = 0 := by
  have ht : Filter.Tendsto (fun n : ℕ => r ^ n * C) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).mul_const C
  exact norm_le_zero_iff.1 (ge_of_tendsto' ht h)

theorem derivation_esr (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R)
    (hD : ∀ a b, D (a * b) = x a * D b + x b * D a) (hpK : ‖(p : K)‖ < 1) (C : ℝ)
    (hC : ∀ a, ‖x a‖ ≤ C ∧ ‖D a‖ ≤ C) (u : R) :
    D (auxTermOne hp u) = x (auxTermOne hp u) * D ((p : R) ^ 2 * u) := by
  have hDa : D ((p : R) ^ 2 * u) = (p : K) ^ 2 * D u := by
    have := derivation_zmap_mul x D hp hD ((p : IntLocalizedAtPrime₂ p) ^ 2) u
    simpa using this
  rw [hDa, ← sub_eq_zero]
  refine zero_of_bound (norm_nonneg _) hpK (C := C + C * ‖(p : K) ^ 2 * D u‖) fun n => ?_
  have hs1 := ssum_eq_partialSum_add_tail hc hp (eterm hp u) (n + 1)
  have hs0 := ssum_eq_partialSum_add_tail hc hp (eterm hp u) n
  have hpT : ∀ k (T : R), D ((p : R) ^ k * T) = (p : K) ^ k * D T := fun k T => by
    have := derivation_zmap_mul x D hp hD ((p : IntLocalizedAtPrime₂ p) ^ k) T
    simpa using this
  have e : D (auxTermOne hp u) - x (auxTermOne hp u) * ((p : K) ^ 2 * D u) =
      (p : K) ^ n * ((p : K) * D (adicSeriesSum (p : R) fun m => eterm hp u (n + 1 + m))) -
      (p : K) ^ n * (x (adicSeriesSum (p : R) fun m => eterm hp u (n + m)) * ((p : K) ^ 2 * D u)) := by
    have hD1 : D (auxTermOne hp u) = x (adicPartialSum (p : R) (eterm hp u) n) * ((p : K) ^ 2 * D u) +
        (p : K) ^ (n + 1) * D (adicSeriesSum (p : R) fun m => eterm hp u (n + 1 + m)) := by
      rw [show auxTermOne hp u = _ from hs1, map_add, pointDerivation_adicPartialSum_exp x D hp hD, hpT]
    have hx0 : x (auxTermOne hp u) = x (adicPartialSum (p : R) (eterm hp u) n) +
        (p : K) ^ n * x (adicSeriesSum (p : R) fun m => eterm hp u (n + m)) := by
      rw [show auxTermOne hp u = _ from hs0, map_add, map_mul, map_pow, map_natCast]
    rw [hD1, hx0]
    ring
  rw [e]
  have hp1 : ‖(p : K)‖ ≤ 1 := hpK.le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, mul_add]
  have hpn : 0 ≤ ‖(p : K)‖ ^ n := by positivity
  gcongr
  · calc ‖(p : K)‖ * ‖D _‖ ≤ 1 * C := mul_le_mul hp1 (hC _).2 (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  · exact (hC _).1

end PeriodModule.ExpSeriesDerivation
end
section

open scoped Classical
open IsLocalRing Nat PeriodModule.AdicLimitSeries PeriodModule.IntLocalizedAtPrime PeriodModule.ExpSeriesCoefficients PeriodModule.ExpSeriesDerivation

namespace PeriodModule.ExpSeriesCongruence
variable {p : ℕ} [Fact p.Prime]

theorem pnorm_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h]
  exact Padic.norm_p_lt_one

theorem p_mem_maximalIdeal₂ {E : LocalLiftingRing.Cf p} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : (p : A.R) ∈ maximalIdeal A.R := by
  have h := A.lam (p : LocalLiftingRing.OE E) (by
    have : ((p : LocalLiftingRing.OE E) : PadicAlgCl p) = (p : PadicAlgCl p) := by simp
    rw [this]
    exact pnorm_lt)
  rwa [map_natCast] at h

variable {R : Type} [CommRing R] [IsLocalRing R]

noncomputable def exf (hp : (p : R) ∈ maximalIdeal R) (a : R) : R :=
  if h : (p : R) ^ 2 ∣ a then auxTermOne hp h.choose else 1

theorem exf_prime_sq_mul_eq_esr (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) (u : R) :
    exf hp ((p : R) ^ 2 * u) = auxTermOne hp u := by
  have h : (p : R) ^ 2 ∣ (p : R) ^ 2 * u := dvd_mul_right _ _
  rw [exf, dif_pos h]
  have key : ∀ w, (p : R) ^ 2 * u = (p : R) ^ 2 * w → auxTermOne hp w = auxTermOne hp u := fun w hw => by
    have ht : (p : R) ^ 2 * (w - u) = 0 := by rw [mul_sub, ← hw, sub_self]
    rw [show w = u + (w - u) by ring, esr_add_eq_mul hc hp, torsion_esr_eq_one_of_prime_sq_mul_eq_zero hc hp ht, mul_one]
  exact key _ h.choose_spec

theorem term_dvd (hp : (p : R) ∈ maximalIdeal R) (u : R) (i : ℕ) :
    (p : R) ^ 2 * u ∣ (p : R) ^ (i + 1) * eterm hp u (i + 1) := by
  rcases i with _ | i
  · exact ⟨1, by simp [eterm, primePowDivFactorial_one]; ring⟩
  · exact ⟨(p : R) ^ i * wc hp (i + 2) * u ^ (i + 1), by simp only [eterm]; ring⟩

theorem esr_sub_one_mem_maximalIdeal_pow (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) (u : R) (K : ℕ)
    (ha : (p : R) ^ 2 * u ∈ maximalIdeal R ^ K) : auxTermOne hp u - 1 ∈ maximalIdeal R ^ K := by
  rcases K with _ | k
  · simp
  rw [auxTermOne, ssum_eq_partialSum_add_tail hc hp _ (k + 1), adicPartialSum, Finset.sum_range_succ']
  have h0 : (p : R) ^ 0 * eterm hp u 0 = 1 := by simp [eterm, primePowDivFactorial_zero]
  rw [h0, show ∀ a b : R, a + 1 + b - 1 = a + b by intros; ring]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun i _ => ?_) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp _))
  obtain ⟨c, hcq⟩ := term_dvd hp u i
  rw [hcq]
  exact Ideal.mul_mem_right _ _ ha

end PeriodModule.ExpSeriesCongruence

end
section

open IsLocalRing Nat PeriodModule.AdicLimitSeries PeriodModule.IntLocalizedAtPrime PeriodModule.ExpSeriesCoefficients PeriodModule.ExpSeriesCongruence

namespace PeriodModule.ExpSeriesSurjective
variable {p : ℕ} [Fact p.Prime]

theorem fac_lt (n : ℕ) (hn : n ≠ 0) : (n !).factorization p ≤ n - 1 := by
  rw [Nat.factorization_def _ (Fact.out : p.Prime)]
  have := padicValNat_factorial_lt_of_ne_zero (p := p) hn
  omega

noncomputable def expCoeffDivP (n : ℕ) : IntLocalizedAtPrime₂ p :=
  IsLocalization.mk' (IntLocalizedAtPrime₂ p) ((p : ℤ) ^ (n - 1 - (n !).factorization p))
    (⟨(ordCompl[p] n ! : ℕ), mem_compl p (fac_split p n).1⟩ : (idealSpanPrime p).primeCompl)

theorem expCoeffDivP_spec (n : ℕ) (hn : n ≠ 0) : expCoeffDivP (p := p) n * (n ! : IntLocalizedAtPrime₂ p) = (p : IntLocalizedAtPrime₂ p) ^ (n - 1) := by
  obtain ⟨-, h2, -⟩ := fac_split p n
  have h3 := fac_lt (p := p) n hn
  have hs := IsLocalization.mk'_spec (IntLocalizedAtPrime₂ p) ((p : ℤ) ^ (n - 1 - (n !).factorization p))
    (⟨(ordCompl[p] n ! : ℕ), mem_compl p (fac_split p n).1⟩ : (idealSpanPrime p).primeCompl)
  simp only [map_pow, map_natCast] at hs
  have hs' : expCoeffDivP (p := p) n * ((ordCompl[p] n ! : ℕ) : IntLocalizedAtPrime₂ p) =
      (p : IntLocalizedAtPrime₂ p) ^ (n - 1 - (n !).factorization p) := hs
  have e : ((n ! : ℕ) : IntLocalizedAtPrime₂ p) = ((ordProj[p] n ! * ordCompl[p] n ! : ℕ) : IntLocalizedAtPrime₂ p) := by rw [h2]
  rw [e, Nat.cast_mul, mul_comm ((ordProj[p] n ! : ℕ) : IntLocalizedAtPrime₂ p), ← mul_assoc, hs']
  push_cast
  rw [← pow_add, Nat.sub_add_cancel h3]

theorem expCoeff_eq_prime_mul (n : ℕ) (hn : n ≠ 0) : primePowDivFactorial p n = (p : IntLocalizedAtPrime₂ p) * expCoeffDivP (p := p) n := by
  refine mul_right_cancel₀ (natCast_localization_ne_zero p (n !) (factorial_ne_zero n)) ?_
  rw [expCoeff_mul_factorial, mul_assoc, expCoeffDivP_spec n hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [Nat.succ_sub_one]
  exact pow_succ' _ _

variable {R : Type} [CommRing R] [IsLocalRing R]

theorem ssum_const_mul (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) (d : R)
    (y : ℕ → R) : adicSeriesSum (p : R) (fun m => d * y m) = d * adicSeriesSum (p : R) y := by
  refine adicSeriesSum_eq_of_limit hc hp ?_
  have := lim_mul (lim_const d) (isLimM_partialSum_ssum hc hp y)
  refine fun K => (this K).imp fun M hM n hn => ?_
  have e : adicPartialSum (p : R) (fun m => d * y m) n = d * adicPartialSum (p : R) y n := by
    rw [adicPartialSum, adicPartialSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  exact hM n hn

theorem prime_pow_dvd_esr_sub_linear (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) (k : ℕ) (c : R) :
    (p : R) ^ (k + 3) ∣ auxTermOne hp ((p : R) ^ k * c) - 1 - (p : R) ^ (k + 2) * c := by
  have hs := ssum_eq_partialSum_add_tail hc hp (eterm hp ((p : R) ^ k * c)) 2
  have ht : (fun m => eterm hp ((p : R) ^ k * c) (2 + m)) = fun m =>
      (p : R) ^ (k + 1) * (localizedIntMap hp (expCoeffDivP (2 + m)) * ((p : R) ^ (k * (1 + m)) * c ^ (2 + m))) := by
    funext m
    rw [eterm, wc, expCoeff_eq_prime_mul (2 + m) (by omega), map_mul, map_natCast, mul_pow, ← pow_mul,
      show k * (2 + m) = k + k * (1 + m) by ring, pow_add]
    ring
  rw [auxTermOne, hs, ht, ssum_const_mul hc hp]
  refine ⟨adicSeriesSum (p : R) (fun m => localizedIntMap hp (expCoeffDivP (2 + m)) * ((p : R) ^ (k * (1 + m)) * c ^ (2 + m))), ?_⟩
  simp only [adicPartialSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, eterm, primePowDivFactorial_zero, primePowDivFactorial_one]
  ring

theorem esr_mul_esr_neg (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) (b : R) :
    auxTermOne hp b * auxTermOne hp (-b) = 1 := by
  rw [← esr_add_eq_mul hc hp, add_neg_cancel, esr_zero_eq_one hc hp]

noncomputable def dq (hp : (p : R) ∈ maximalIdeal R) (u : R) (k : ℕ) (b : R) : R :=
  open Classical in if h : (p : R) ^ (k + 2) ∣ u - auxTermOne hp b then h.choose else 0

noncomputable def logApprox (hp : (p : R) ∈ maximalIdeal R) (u : R) : ℕ → R
  | 0 => 0
  | k + 1 => logApprox hp u k + (p : R) ^ k * (auxTermOne hp (-(logApprox hp u k)) * dq hp u k (logApprox hp u k))

theorem logApprox_inv (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) (u : R)
    (hu : (p : R) ^ 2 ∣ u - 1) (k : ℕ) : (p : R) ^ (k + 2) ∣ u - auxTermOne hp (logApprox hp u k) := by
  induction k with
  | zero => simpa [logApprox, esr_zero_eq_one hc hp] using hu
  | succ k ih =>
    have hd : u - auxTermOne hp (logApprox hp u k) = (p : R) ^ (k + 2) * dq hp u k (logApprox hp u k) := by
      simp only [dq, dif_pos ih]
      exact ih.choose_spec
    obtain ⟨e, he⟩ := prime_pow_dvd_esr_sub_linear hc hp k (auxTermOne hp (-(logApprox hp u k)) * dq hp u k (logApprox hp u k))
    have hn := esr_mul_esr_neg hc hp (logApprox hp u k)
    refine ⟨-(auxTermOne hp (logApprox hp u k) * e), ?_⟩
    simp only [logApprox]
    rw [esr_add_eq_mul hc hp]
    linear_combination hd - auxTermOne hp (logApprox hp u k) * he - ((p : R) ^ (k + 2) * dq hp u k (logApprox hp u k)) * hn

theorem logApprox_eq (hp : (p : R) ∈ maximalIdeal R) (u : R) (k : ℕ) :
    logApprox hp u k = adicPartialSum (p : R) (fun j => auxTermOne hp (-(logApprox hp u j)) * dq hp u j (logApprox hp u j)) k := by
  induction k with
  | zero => simp [logApprox, adicPartialSum]
  | succ k ih =>
    rw [adicPartialSum, Finset.sum_range_succ, ← adicPartialSum, ← ih]
    rfl

theorem haus_zero (hc : IsAdicComplete (maximalIdeal R) R) (y : R) (h : ∀ k, y ∈ maximalIdeal R ^ k) : y = 0 :=
  IsHausdorff.haus hc.toIsHausdorff y fun n => by rw [smod_iff, sub_zero]; exact h n

theorem exists_esr_eq_of_prime_sq_dvd (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) (u : R)
    (hu : (p : R) ^ 2 ∣ u - 1) : ∃ B, auxTermOne hp B = u := by
  refine ⟨adicSeriesSum (p : R) (fun j => auxTermOne hp (-(logApprox hp u j)) * dq hp u j (logApprox hp u j)),
    (sub_eq_zero.1 (haus_zero hc _ fun k => ?_)).symm⟩
  rw [ssum_eq_partialSum_add_tail hc hp _ k, ← logApprox_eq, esr_add_eq_mul hc hp]
  set T := adicSeriesSum (p : R) fun m => auxTermOne hp (-(logApprox hp u (k + m))) * dq hp u (k + m) (logApprox hp u (k + m))
  rw [show u - auxTermOne hp (logApprox hp u k) * auxTermOne hp ((p : R) ^ k * T) =
    (u - auxTermOne hp (logApprox hp u k)) - auxTermOne hp (logApprox hp u k) * (auxTermOne hp ((p : R) ^ k * T) - 1) by ring]
  refine Ideal.sub_mem _ ?_ (Ideal.mul_mem_left _ _ (esr_sub_one_mem_maximalIdeal_pow hc hp _ k ?_))
  · obtain ⟨d, hd⟩ := logApprox_inv hc hp u hu k
    rw [hd]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hp _))
  · rw [show (p : R) ^ 2 * ((p : R) ^ k * T) = (p : R) ^ k * ((p : R) ^ 2 * T) by ring]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp _)

theorem exists_log_exf_eq_of_prime_sq_dvd (hc : IsAdicComplete (maximalIdeal R) R) (hp : (p : R) ∈ maximalIdeal R) (u : R)
    (hu : (p : R) ^ 2 ∣ u - 1) : ∃ a, (p : R) ^ 2 ∣ a ∧ exf hp a = u := by
  obtain ⟨B, hB⟩ := exists_esr_eq_of_prime_sq_dvd hc hp u hu
  exact ⟨(p : R) ^ 2 * B, dvd_mul_right _ _, by rw [exf_prime_sq_mul_eq_esr hc hp, hB]⟩

end PeriodModule.ExpSeriesSurjective
end
section

open IsLocalRing Nat PeriodModule.AdicLimitSeries PeriodModule.IntLocalizedAtPrime PeriodModule.ExpSeriesCoefficients PeriodModule.ExpSeriesDerivation PeriodModule.ExpSeriesCongruence PeriodModule.ExpSeriesSurjective

namespace PeriodModule

theorem adic_exponential (p : ℕ) [Fact p.Prime] : CompleteLocalExpLog p := by
  intro E _ A
  have hc := A.complete
  have hp := p_mem_maximalIdeal₂ A
  refine ⟨exf hp, ?_, ?_, ?_, ?_, ?_, ?_, fun u hu => exists_log_exf_eq_of_prime_sq_dvd hc hp u hu⟩
  · rintro a b ⟨u, rfl⟩ ⟨v, rfl⟩
    rw [← mul_add, exf_prime_sq_mul_eq_esr hc, exf_prime_sq_mul_eq_esr hc, exf_prime_sq_mul_eq_esr hc, esr_add_eq_mul hc]
  · rw [show (0 : A.R) = (p : A.R) ^ 2 * 0 by simp, exf_prime_sq_mul_eq_esr hc, esr_zero_eq_one hc]
  · rintro a ⟨u, rfl⟩
    rw [exf_prime_sq_mul_eq_esr hc, expSeries_eq_one_add_sq_mul hc, add_sub_cancel_left]
    exact dvd_mul_right _ _
  · rintro K a ha ⟨u, rfl⟩
    rw [exf_prime_sq_mul_eq_esr hc]
    exact esr_sub_one_mem_maximalIdeal_pow hc hp u K ha
  · rintro E' x a ⟨u, rfl⟩
    refine ⟨fun l => x ((p : A.R) ^ l * eterm hp u l), ?_, fun l => ?_⟩
    · have key : ∀ n, x (exf hp ((p : A.R) ^ 2 * u)) - ∑ l ∈ Finset.range n, x ((p : A.R) ^ l * eterm hp u l) =
          (p : PadicHodge.OE E') ^ n * x (adicSeriesSum (p : A.R) fun m => eterm hp u (n + m)) := fun n => by
        rw [exf_prime_sq_mul_eq_esr hc, auxTermOne, ssum_eq_partialSum_add_tail hc hp _ n, adicPartialSum, map_add, map_sum, map_mul, map_pow, map_natCast]
        ring
      refine squeeze_zero_norm (a := fun n => ‖(p : PadicHodge.Qp p)‖ ^ n) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) pnorm_lt)
      rw [key]
      have hy := (x (adicSeriesSum (p : A.R) fun m => eterm hp u (n + m))).2.2
      push_cast
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) hy
    · have h : x ((p : A.R) ^ l * eterm hp u l) * (l ! : PadicHodge.OE E') = x ((p : A.R) ^ 2 * u) ^ l := by
        rw [← map_natCast x, ← map_mul, ← map_pow]
        congr 1
        have := primePowDivFactorial_mul_factorial hp l
        rw [eterm, mul_pow, ← pow_mul, show 2 * l = l + l by ring, pow_add, ← this]
        ring
      have h2 := congrArg (fun y : PadicHodge.OE E' => (y : PadicHodge.Qp p)) h
      simpa using h2
  · rintro D x hD ⟨C, hC⟩ a ⟨u, rfl⟩
    rw [exf_prime_sq_mul_eq_esr hc]
    exact derivation_esr x.toRingHom D.toAddMonoidHom hc hp hD pnorm_lt C hC u

end PeriodModule
end
