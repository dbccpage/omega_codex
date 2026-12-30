import Gln.Reciprocity.FontaineMazur.Character.Reduction.EulerFactors

noncomputable section

open NumberField IsDedekindDomain Module

namespace FontaineMazurTheory.Character.Euler

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F)) {p R : ℕ}

def residueDegree : ℕ := 𝔭.asIdeal.inertiaDeg ℤ

theorem residueDegree_pos : 0 < residueDegree 𝔭 := Ideal.inertiaDeg_pos _ _

theorem pow_residueDegree : 𝔭.residueChar ^ residueDegree 𝔭 = Ideal.absNorm 𝔭.asIdeal :=
  have := 𝔭.liesOver_span_residueChar
  Ideal.pow_inertiaDeg _ _

variable {𝔭} in
theorem mem_primesAbove_singleton : 𝔭 ∈ primesAbove F {p} ↔ 𝔭.residueChar = p := by
  rw [mem_primesAbove, Finset.mem_singleton]

variable (F) in
theorem sum_residueDegree_le (hp : p.Prime) : ∑ 𝔭 ∈ primesAbove F {p}, residueDegree 𝔭 ≤ finrank ℚ F := by
  have le := finsum_logNorm_le (n := p) (S := (primesAbove F {p} : Set (HeightOneSpectrum (𝓞 F))))
    fun 𝔭 h => ⟨1, one_pos, by rw [pow_one, mem_primesAbove_singleton.1 h]⟩
  rw [finsum_mem_coe_finset, ArithmeticFunction.vonMangoldt_apply_prime hp,
    Finset.sum_congr rfl fun 𝔭 h => by rw [𝔭.logNorm_eq_inertiaDeg_mul, mem_primesAbove_singleton.1 h],
    ← Finset.sum_mul] at le
  exact_mod_cast le_of_mul_le_mul_right le (Primes.log_prime_pos hp)

def fieldSums (Z : HeightOneSpectrum (𝓞 F) → Multiset ℂ) (p j : ℕ) : ℂ :=
  ∑ 𝔭 ∈ primesAbove F {p}, residueDegree 𝔭 * powerSum (residueDegree 𝔭) (Z 𝔭) j

variable {Z : HeightOneSpectrum (𝓞 F) → Multiset ℂ} (card : ∀ 𝔭, (Z 𝔭).card ≤ R)
  (norm : ∀ 𝔭, ∀ z ∈ Z 𝔭, ‖z‖ ≤ 1)
include card norm

omit [NumberField F] in
theorem norm_mul_powerSum_le (j : ℕ) :
    ‖residueDegree 𝔭 * powerSum (residueDegree 𝔭) (Z 𝔭) j‖ ≤ residueDegree 𝔭 * R := by
  rw [norm_mul, Complex.norm_natCast]
  gcongr
  exact (norm_powerSum_le (norm 𝔭) j).trans (mod_cast card 𝔭)

theorem norm_fieldSums_le (hp : p.Prime) (j : ℕ) : ‖fieldSums Z p j‖ ≤ finrank ℚ F * R := by
  refine (norm_sum_le_of_le _ fun 𝔭 _ => norm_mul_powerSum_le 𝔭 card norm j).trans ?_
  rw [← Finset.sum_mul]
  gcongr
  exact_mod_cast sum_residueDegree_le F hp

theorem hasProd_fieldSums {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun 𝔭 => ((Z 𝔭).map fun z => (1 - z * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s))⁻¹).prod)
      (eulerProduct (fieldSums Z) s) := by
  let L (𝔭 : HeightOneSpectrum (𝓞 F)) :=
    localLog (fun j => residueDegree 𝔭 * powerSum (residueDegree 𝔭) (Z 𝔭) j) 𝔭.residueChar s
  let char (𝔭 : HeightOneSpectrum (𝓞 F)) : Nat.Primes := ⟨𝔭.residueChar, 𝔭.residueChar_prime⟩
  have fibre (p : Nat.Primes) : char ⁻¹' {p} = primesAbove F {(p : ℕ)} :=
    Set.ext fun 𝔭 => (Nat.Primes.coe_nat_inj _ _).symm.trans mem_primesAbove_singleton.symm
  have summable : Summable L := by
    refine .of_norm ((summable_partition (s := fun p => char ⁻¹' {p}) (fun _ => norm_nonneg _)
      fun 𝔭 => by simp).2 ⟨fun p => ?_, ?_⟩)
    · rw [fibre]
      exact .of_finite
    refine (summable_bound hs (finrank ℚ F * R)).of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun p => ?_
    rw [fibre, Finset.tsum_subtype' _ fun 𝔭 => ‖L 𝔭‖]
    calc _ ≤ ∑ 𝔭 ∈ primesAbove F {(p : ℕ)}, residueDegree 𝔭 * R * (2 * ((p : ℕ) : ℝ) ^ (-s.re)) := by
          refine Finset.sum_le_sum fun 𝔭 h => ?_
          rw [← mem_primesAbove_singleton.1 h]
          exact norm_localLog_le 𝔭.residueChar_prime (fun j _ => norm_mul_powerSum_le 𝔭 card norm j) hs
      _ ≤ _ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          gcongr
          exact_mod_cast sum_residueDegree_le F p.2
  have sum (p : Nat.Primes) : localLog (fieldSums Z p) p s = ∑' 𝔭 : char ⁻¹' {p}, L 𝔭 := by
    rw [fibre, Finset.tsum_subtype']
    refine ((hasSum_sum fun 𝔭 _ => (summable_term 𝔭.residueChar_prime
      (fun j _ => norm_mul_powerSum_le 𝔭 card norm j) (one_pos.trans hs)).hasSum).congr_fun fun j => ?_).tsum_eq
    rw [term, fieldSums, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun 𝔭 h => by rw [term, mem_primesAbove_singleton.1 h]
  rw [eulerProduct_eq, tsum_congr sum, (summable.hasSum.tsum_fiberwise char).tsum_eq]
  refine summable.hasSum.cexp.congr_fun fun 𝔭 => ?_
  rw [← pow_residueDegree]
  exact (exp_localLog 𝔭.residueChar_prime (residueDegree_pos 𝔭) (norm 𝔭) (one_pos.trans hs)).symm

end FontaineMazurTheory.Character.Euler
