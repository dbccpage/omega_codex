import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.Different
import Gln.Reciprocity.FontaineMazur.Traces.Galois.BoundedConductor

open Finset NumberField IsDedekindDomain FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Transfer

namespace FontaineMazurTheory.DeRham

section
variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] {p : ℕ}

theorem logRootDiscr_eq_sum_discrExponent : logRootDiscr F = ∑ p ∈ Primes.ramified F, discrExponent F p * Real.log p :=
  (Primes.logRootDiscr_eq_sum F).trans (sum_congr rfl fun _ mem => (discrExponent_mul_log (Primes.mem_ramified.1 mem).1).symm)

theorem discrExponent_mul_log_le (prime : p.Prime) : discrExponent F p * Real.log p ≤ logRootDiscr F := by
  classical
  rw [discrExponent_mul_log prime, logRootDiscr_eq_primeAverage]
  refine le_of_eq_of_le ?_ (primeAverage_mono (a := fun v => if v ∈ primesAbove F {p} then (v.differentExponent ℚ : ℝ) else 0)
    (fun v => by split_ifs <;> simp) ((primesAbove F {p}).finite_toSet.subset fun _ ne => (ite_ne_right_iff.1 ne).1))
  rw [primeAverage_eq_sum (S := primesAbove F {p}) fun _ h => if_neg h, sum_div]
  exact sum_congr rfl fun v mem => by rw [if_pos mem, mul_div_assoc]; rfl

theorem discrExponent_mul_log_le_log (prime : p.Prime) {m : ℕ} (le : p ^ (Nat.card Gal(F/ℚ)).factorization p ≤ m) :
    discrExponent F p * Real.log p ≤ Real.log p + Real.log m := by
  have := Fact.mk prime
  obtain ⟨w, rfl⟩ := exists_residueChar_eq F p
  have mem : w ∈ primeSupport (w.residueChar : 𝓞 F) := by rw [← primesAbove_singleton prime]; simp
  have h := (Int.cast_le (R := ℝ)).2 ((differentExponent_lt w).le.trans
    (w.ord_natCast_le_of_dvd (mul_ne_zero prime.ne_zero Nat.card_pos.ne') (mul_dvd_mul_left _ (Subgroup.card_subgroup_dvd_card _))))
  rw [w.ord_natCast, Nat.factorization_mul prime.ne_zero Nat.card_pos.ne', Finsupp.add_apply, prime.factorization_self] at h
  push_cast at h
  rw [differentExponent_eq prime mem, mul_le_mul_iff_right₀ (Nat.cast_pos.2 (card_inertia w ▸ Nat.card_pos))] at h
  have := prime.pos
  grw [h, one_add_mul, ← Real.log_pow, ← le, Nat.cast_pow]

end

theorem exists_divisionField {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ r first : ℕ} [prime : Fact ℓ.Prime]
    {ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) ℤ_[ℓ]} (hρ : Continuous ρ) (unramified : UnramifiedFrom first ρ.ker) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F) (_ : Algebra F Ω),
      (restrict Ω F).ker = (matrixMod ρ n).ker ∧ (∀ p ∈ Primes.ramified F, p < first) ∧
      logRootDiscr F ≤ discrExponent F ℓ * Real.log ℓ + C ∧ logRootDiscr F ≤ C * (n + 1) := by
  obtain ⟨A, hA⟩ : ∃ A, ∑ p ∈ range first, (Real.log (p : ℕ) + Real.log (matrixMod ρ 1).ker.index) = A := ⟨_, rfl⟩
  have A0 : 0 ≤ A := hA ▸ by positivity
  have B0 := Real.log_natCast_nonneg (ℓ ^ (r ^ 2 + 1))
  have l0 := Real.log_natCast_nonneg ℓ
  refine ⟨A + Real.log ℓ + Real.log (ℓ ^ (r ^ 2 + 1) : ℕ), by positivity, fun n => ?_⟩
  obtain ⟨F, _, _, _, _, eq⟩ := exists_field (matrixMod ρ n).ker (isOpen_ker_matrixMod n hρ)
  have lt (p) (mem : p ∈ Primes.ramified F) : p < first :=
    (unramified.mono le_rfl ((ker_le_ker_matrixMod ρ n).trans eq.ge)).lt_of_mem_ramified mem
  have card : Nat.card Gal(F/ℚ) = (matrixMod ρ n).ker.index := by
    rw [← eq, Subgroup.index_ker, MonoidHom.range_eq_top.2 (restrict_surjective Ω F), Subgroup.card_top]
  have away : logRootDiscr F ≤ discrExponent F ℓ * Real.log ℓ + A := by
    rw [logRootDiscr_eq_sum_discrExponent, ← hA]
    refine (sum_le_sum_of_subset_of_nonneg (insert_erase_subset ℓ _) fun p _ _ =>
      mul_nonneg (discrExponent_nonneg F p) (Real.log_natCast_nonneg p)).trans ?_
    rw [sum_insert (notMem_erase _ _), add_le_add_iff_left]
    refine (sum_le_sum fun p mem => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun p mem => mem_range.2 (lt p (mem_of_mem_erase mem))) fun _ _ _ => by positivity)
    have hp := (Primes.mem_ramified.1 (mem_of_mem_erase mem)).1
    obtain ⟨j, index⟩ := exists_index_ker_matrixMod_dvd ρ n
    exact discrExponent_mul_log_le_log F hp (Nat.le_of_dvd (Nat.pos_of_ne_zero (index_ker_le_card _).1)
      ((Nat.coprime_pow_primes _ j hp prime.out (ne_of_mem_erase mem)).dvd_of_dvd_mul_left ((Nat.ordProj_dvd ..).trans (card ▸ index))))
  have size : Nat.card Gal(F/ℚ) ≤ (ℓ ^ (r ^ 2 + 1)) ^ n := by
    have := index_inf_le ρ 1 n
    rwa [inf_of_le_left (fun g _ => ker_le_ker_characterMod 1 n rfl), ← card, Fintype.card_fin] at this
  have wild := discrExponent_mul_log_le_log F prime.out ((Nat.ordProj_le _ Nat.card_pos.ne').trans size)
  rw [Nat.cast_pow _ n, Real.log_pow] at wild
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, eq, lt, by linarith only [away, l0, B0],
    by linarith only [away, wild, B0, mul_nonneg (add_nonneg A0 l0) n.cast_nonneg]⟩

end FontaineMazurTheory.DeRham
