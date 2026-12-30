import Gln.ForMathlib.LFunction.Artin.PrimeSums
import Gln.ForMathlib.NumberField.Discriminant.Bounds

noncomputable section

open NumberField IsDedekindDomain Real Module
open scoped BigOperators

namespace FontaineMazurTheory.Primes

variable (F : Type) [Field F] [NumberField F]

def ramified : Finset ℕ := (discr F).natAbs.primeFactors

open Classical in
def places (p : ℕ) (g : Gal(F/ℚ)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (primesAbove F {p}).filter (ActsAsPow g⁻¹ p)

def law (p : ℕ) (g : Gal(F/ℚ)) : ℝ := (∑ 𝔭 ∈ places F p g, 𝔭.normalizedLogNorm) / log p

variable {F} {p : ℕ} {g g' : Gal(F/ℚ)} {𝔭 𝔮 : HeightOneSpectrum (𝓞 F)}

theorem mem_ramified : p ∈ ramified F ↔ p.Prime ∧ (p : ℤ) ∣ discr F := by
  simp [ramified, discr_ne_zero, Int.natCast_dvd]

theorem not_dvd_discr (hp : p.Prime) (good : p ∉ ramified F) : ¬(p : ℤ) ∣ discr F :=
  fun h => good (mem_ramified.2 ⟨hp, h⟩)

@[simp] theorem ramified_rat : ramified ℚ = ∅ := by simp [ramified, discr_rat]

theorem ramified_subset {L : Type} [Field L] [NumberField L] (i : F →+* L) :
    ramified F ⊆ ramified L := by
  let := i.toAlgebra
  intro p hp
  rw [mem_ramified] at hp ⊢
  exact ⟨hp.1, hp.2.trans (discr_dvd_discr F L)⟩

theorem mem_places : 𝔭 ∈ places F p g ↔ 𝔭.residueChar = p ∧ ActsAsPow g⁻¹ p 𝔭 := by
  simp [places]

theorem places_of_not_prime (hp : ¬p.Prime) : places F p g = ∅ :=
  Finset.eq_empty_of_forall_notMem fun 𝔭 h => hp ((mem_places.1 h).1 ▸ 𝔭.residueChar_prime)

theorem law_of_not_prime (hp : ¬p.Prime) : law F p g = 0 := by
  simp [law, places_of_not_prime hp]

theorem log_prime_pos (hp : p.Prime) : 0 < log p := log_pos (mod_cast hp.one_lt)

variable (F p g) in
theorem law_nonneg : 0 ≤ law F p g :=
  div_nonneg (Finset.sum_nonneg fun 𝔭 _ => 𝔭.normalizedLogNorm_pos.le) (log_natCast_nonneg p)

variable (F p g) in
theorem sum_places : ∑ 𝔭 ∈ places F p g, 𝔭.normalizedLogNorm = log p * law F p g := by
  by_cases hp : p.Prime
  · rw [law, mul_div_cancel₀ _ (log_prime_pos hp).ne']
  · simp [law, places_of_not_prime hp]

theorem law_pos_iff :
    0 < law F p g ↔ ∃ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.residueChar = p ∧ ActsAsPow g⁻¹ p 𝔭 := by
  simp only [← mem_places]
  refine ⟨fun h => ?_, fun ⟨𝔭, h⟩ => ?_⟩
  · by_contra! none
    simp [law, Finset.eq_empty_of_forall_notMem none] at h
  · exact div_pos (Finset.sum_pos (fun 𝔭 _ => 𝔭.normalizedLogNorm_pos) ⟨𝔭, h⟩)
      (log_prime_pos ((mem_places.1 h).1 ▸ 𝔭.residueChar_prime))

theorem prime_of_law_ne_zero (h : law F p g ≠ 0) : p.Prime := not_not.1 (mt law_of_not_prime h)

open Classical in
theorem frobeniusVonMangoldt_pow_eq_sum (hp : p.Prime) {j : ℕ} (hj : 0 < j) (σ : Gal(F/ℚ)) :
    frobeniusVonMangoldt F σ (p ^ j) =
      finrank ℚ F * ∑ 𝔭 ∈ primesAbove F {p} with ActsAsPow σ (p ^ j) 𝔭, 𝔭.normalizedLogNorm := by
  have pos : (finrank ℚ F : ℝ) ≠ 0 := mod_cast finrank_pos.ne'
  simp only [HeightOneSpectrum.normalizedLogNorm, ← Finset.sum_div, mul_div_cancel₀ _ pos]
  rw [frobeniusVonMangoldt, ← finsum_mem_coe_finset]
  refine finsum_mem_congr (Set.ext fun 𝔭 => ?_) fun _ _ => rfl
  have : (∃ i > 0, 𝔭.residueChar ^ i = p ^ j) ↔ 𝔭.residueChar = p := by
    refine ⟨fun ⟨i, hi, eq⟩ => ?_, fun eq => ⟨j, hj, by rw [eq]⟩⟩
    exact (Nat.prime_dvd_prime_iff_eq 𝔭.residueChar_prime hp).1
      (𝔭.residueChar_prime.dvd_of_dvd_pow (eq ▸ dvd_pow_self _ hi.ne'))
  simp [this]

theorem frobeniusVonMangoldt_prime (hp : p.Prime) (σ : Gal(F/ℚ)) :
    frobeniusVonMangoldt F σ p = finrank ℚ F * (log p * law F p σ⁻¹) := by
  have := frobeniusVonMangoldt_pow_eq_sum hp one_pos σ
  rw [pow_one] at this
  rw [this, ← sum_places, places, inv_inv]

variable (F p g) in
theorem law_conj (τ : Gal(F/ℚ)) : law F p (τ * g * τ⁻¹) = law F p g := by
  by_cases hp : p.Prime
  · have := frobeniusVonMangoldt_conj F g⁻¹ τ p
    rw [frobeniusVonMangoldt_prime hp, frobeniusVonMangoldt_prime hp] at this
    simpa [mul_assoc] using mul_left_cancel₀ (log_prime_pos hp).ne'
      (mul_left_cancel₀ (mod_cast finrank_pos.ne') this)
  · simp [law_of_not_prime hp]

variable (F p g g') in
theorem law_mul_comm : law F p (g * g') = law F p (g' * g) := by
  simpa [mul_assoc] using law_conj F p (g' * g) g

theorem eq_of_actsAsPow {n : ℕ} (good : 𝔭.residueChar ∉ ramified F) (h : ActsAsPow g n 𝔭)
    (h' : ActsAsPow g' n 𝔭) : g = g' :=
  AlgEquiv.ext fun x =>
    h.smul_eq_of_not_dvd_discr (K := F) h' (not_dvd_discr 𝔭.residueChar_prime good) x

theorem disjoint_places {q : ℕ} (good : p ∉ ramified F) (ne : (p, g) ≠ (q, g')) :
    Disjoint (places F p g) (places F q g') := by
  refine Finset.disjoint_left.2 fun 𝔭 h h' => ne ?_
  obtain ⟨rfl, h⟩ := mem_places.1 h
  obtain ⟨rfl, h'⟩ := mem_places.1 h'
  rw [inv_injective (eq_of_actsAsPow good h h')]

variable [IsGalois ℚ F]

def frobenius (𝔭 : HeightOneSpectrum (𝓞 F)) : Gal(F/ℚ) := (exists_actsAsPow_residueChar 𝔭).choose⁻¹

variable (𝔭) in
theorem actsAsPow_frobenius_inv : ActsAsPow (frobenius 𝔭)⁻¹ 𝔭.residueChar 𝔭 := by
  rw [frobenius, inv_inv]
  exact (exists_actsAsPow_residueChar 𝔭).choose_spec

theorem frobenius_eq_iff (good : 𝔭.residueChar ∉ ramified F) :
    frobenius 𝔭 = g ↔ ActsAsPow g⁻¹ 𝔭.residueChar 𝔭 :=
  ⟨fun h => h ▸ actsAsPow_frobenius_inv 𝔭,
    fun h => inv_injective (eq_of_actsAsPow good (actsAsPow_frobenius_inv 𝔭) h)⟩

theorem mem_places_iff (good : p ∉ ramified F) :
    𝔭 ∈ places F p g ↔ 𝔭.residueChar = p ∧ frobenius 𝔭 = g := by
  rw [mem_places]
  refine and_congr_right ?_
  rintro rfl
  exact (frobenius_eq_iff good).symm

variable (𝔭) in
theorem law_frobenius_pos : 0 < law F 𝔭.residueChar (frobenius 𝔭) :=
  law_pos_iff.2 ⟨𝔭, rfl, actsAsPow_frobenius_inv 𝔭⟩

theorem frobenius_smul (good : 𝔭.residueChar ∉ ramified F) (τ : Gal(F/ℚ)) :
    frobenius (τ • 𝔭) = τ * frobenius 𝔭 * τ⁻¹ := by
  rw [frobenius_eq_iff (by simpa)]
  simpa [mul_assoc] using (actsAsPow_conj_iff (τ := τ)).2 (actsAsPow_frobenius_inv 𝔭)

theorem exists_smul_eq_of_residueChar_eq (h : 𝔭.residueChar = 𝔮.residueChar) :
    ∃ τ : Gal(F/ℚ), τ • 𝔭 = 𝔮 := by
  have : 𝔮.asIdeal.LiesOver (.span {(𝔭.residueChar : ℤ)}) := h ▸ inferInstance
  obtain ⟨τ, eq⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (.span {(𝔭.residueChar : ℤ)})
    𝔭.asIdeal 𝔮.asIdeal Gal(F/ℚ)
  exact ⟨τ, HeightOneSpectrum.ext (by rw [asIdeal_smul, eq])⟩

theorem isConj_of_law_pos (good : p ∉ ramified F) (h : 0 < law F p g) (h' : 0 < law F p g') :
    IsConj g g' := by
  simp only [law_pos_iff, ← mem_places, mem_places_iff good] at h h'
  obtain ⟨𝔭, rfl, rfl⟩ := h
  obtain ⟨𝔮, eq, rfl⟩ := h'
  obtain ⟨τ, rfl⟩ := exists_smul_eq_of_residueChar_eq eq.symm
  exact isConj_iff.2 ⟨τ, (frobenius_smul good τ).symm⟩

theorem sum_sum_places {M : Type*} [AddCommMonoid M] (good : p ∉ ramified F)
    (f : Gal(F/ℚ) → HeightOneSpectrum (𝓞 F) → M) :
    ∑ g, ∑ 𝔭 ∈ places F p g, f g 𝔭 = ∑ 𝔭 ∈ primesAbove F {p}, f (frobenius 𝔭) 𝔭 := by
  classical
  rw [← Finset.sum_fiberwise (primesAbove F {p}) frobenius]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr ?_ (by simp +contextual)
  ext 𝔭
  simp [mem_places_iff good]

theorem sum_primesAbove (good : p ∉ ramified F) (f : Gal(F/ℚ) → ℝ) :
    ∑ 𝔭 ∈ primesAbove F {p}, 𝔭.normalizedLogNorm * f (frobenius 𝔭) =
      log p * ∑ g, law F p g * f g := by
  rw [← sum_sum_places good fun g 𝔭 => 𝔭.normalizedLogNorm * f g]
  simp only [← Finset.sum_mul, sum_places, Finset.mul_sum, mul_assoc]

variable (F) in
private theorem log_mul_sum_law (hp : p.Prime) :
    log p * ∑ g, law F p g = NumberField.vonMangoldt ℚ p := by
  have := sum_frobeniusVonMangoldt (G := Gal(F/ℚ)) ℚ F p
  simp only [frobeniusVonMangoldt_prime hp, ← Finset.mul_sum, IsGalois.card_aut_eq_finrank] at this
  rw [← mul_left_cancel₀ (mod_cast finrank_pos.ne') this]
  exact congrArg _ (Equiv.sum_comp (Equiv.inv _) _).symm

variable (F) in
theorem sum_law (hp : p.Prime) : ∑ g, law F p g = 1 := by
  have : @IsGalois ℚ _ ℚ _ DivisionRing.toRatAlgebra := IsGalois.self ℚ
  have good : p ∉ ramified ℚ := by simp
  have rat := sum_primesAbove good fun _ => 1
  simp only [mul_one, sum_normalizedLogNorm_eq_log hp (not_dvd_discr hp good)] at rat
  refine mul_left_cancel₀ (log_prime_pos hp).ne' ?_
  rw [log_mul_sum_law F hp, ← log_mul_sum_law ℚ hp, ← rat, mul_one]

variable (F p) in
theorem sum_law_le_one : ∑ g, law F p g ≤ 1 := by
  by_cases hp : p.Prime
  · exact (sum_law F hp).le
  · simp [law_of_not_prime hp]

variable (F p g) in
theorem law_le_one : law F p g ≤ 1 :=
  (Finset.single_le_sum (fun g _ => law_nonneg F p g) (Finset.mem_univ g)).trans (sum_law_le_one F p)

variable (F) in
theorem exists_law_pos (hp : p.Prime) : ∃ g, 0 < law F p g := by
  have := Fact.mk hp
  obtain ⟨𝔭, rfl⟩ := exists_residueChar_eq (K := F) p
  exact ⟨_, law_frobenius_pos 𝔭⟩

theorem sum_law_mul_eq_expect (good : p ∉ ramified F) (h : 0 < law F p g) (f : Gal(F/ℚ) → ℝ) :
    ∑ k, law F p k * f k = 𝔼 τ, f (τ * g * τ⁻¹) := by
  have conj (τ : Gal(F/ℚ)) : ∑ k, law F p k * f (τ * k * τ⁻¹) = ∑ k, law F p k * f k := by
    simpa [law_conj] using (MulAut.conj τ).toEquiv.sum_comp fun k => law F p k * f k
  calc _ = 𝔼 τ, ∑ k, law F p k * f (τ * k * τ⁻¹) := by simp [conj]
    _ = ∑ k, law F p k * 𝔼 τ, f (τ * g * τ⁻¹) := by
      rw [Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain zero | pos := (law_nonneg F p k).eq_or_lt
      · simp [← zero]
      obtain ⟨σ, rfl⟩ := isConj_iff.1 (isConj_of_law_pos good h pos)
      rw [← Finset.mul_expect]
      exact congrArg _ (Fintype.expect_equiv (.mulRight σ) _ _ (by simp [mul_assoc]))
    _ = _ := by rw [← Finset.sum_mul, sum_law F (prime_of_law_ne_zero h.ne'), one_mul]

open Classical in
theorem frobeniusVonMangoldt_pow (hp : p.Prime) (good : p ∉ ramified F) {j : ℕ} (hj : 0 < j)
    (σ : Gal(F/ℚ)) : frobeniusVonMangoldt F σ (p ^ j) =
      finrank ℚ F * (log p * ∑ g with g ^ j = σ⁻¹, law F p g) := by
  have := sum_primesAbove good fun g => if g ^ j = σ⁻¹ then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at this
  rw [frobeniusVonMangoldt_pow_eq_sum hp hj, ← this]
  congr 2
  refine Finset.filter_congr fun 𝔭 h => ?_
  obtain rfl : 𝔭.residueChar = p := by simpa using h
  have acts := (actsAsPow_frobenius_inv 𝔭).pow j
  rw [← inv_eq_iff_eq_inv, ← inv_pow]
  exact ⟨eq_of_actsAsPow good acts, fun h => h ▸ acts⟩

omit [IsGalois ℚ F] in
theorem vonMangoldt_eq_frobeniusVonMangoldt (n : ℕ) :
    NumberField.vonMangoldt F n = frobeniusVonMangoldt F (1 : Gal(F/ℚ)) n := by
  have := sum_frobeniusVonMangoldt (G := Gal(F/F)) F F n
  rw [Fintype.sum_subsingleton _ 1, Nat.card_unique, Nat.cast_one, one_mul] at this
  rw [← this]
  simp [frobeniusVonMangoldt, ActsAsPow]

open Classical in
theorem vonMangoldt_pow (hp : p.Prime) (good : p ∉ ramified F) {j : ℕ} (hj : 0 < j) :
    NumberField.vonMangoldt F (p ^ j) = finrank ℚ F * (log p * ∑ g with g ^ j = 1, law F p g) := by
  rw [vonMangoldt_eq_frobeniusVonMangoldt, frobeniusVonMangoldt_pow hp good hj, inv_one]

section Subfield

variable {L : Type} [Field L] [NumberField L] [Algebra F L]

variable (F) in
theorem actsAsPow_restrictNormalHom {σ : Gal(L/ℚ)} {n : ℕ} {𝔓 : HeightOneSpectrum (𝓞 L)}
    (h : ActsAsPow σ n 𝔓) : ActsAsPow (AlgEquiv.restrictNormalHom F σ) n (𝔓.under (𝓞 F)) := by
  intro x
  have eq : algebraMap (𝓞 F) (𝓞 L) (AlgEquiv.restrictNormalHom F σ • x) =
      σ • algebraMap (𝓞 F) (𝓞 L) x := RingOfIntegers.ext (σ.restrictNormal_commutes F x)
  simpa [eq] using h (algebraMap _ _ x)

variable (F) in
theorem law_restrictNormalHom_pos {σ : Gal(L/ℚ)} (h : 0 < law L p σ) :
    0 < law F p (AlgEquiv.restrictNormalHom F σ) := by
  obtain ⟨𝔓, rfl, h⟩ := law_pos_iff.1 h
  exact law_pos_iff.2 ⟨𝔓.under (𝓞 F), by simp, by simpa using actsAsPow_restrictNormalHom F h⟩

variable [IsGalois ℚ L]

theorem frobenius_under {𝔓 : HeightOneSpectrum (𝓞 L)} (good : 𝔓.residueChar ∉ ramified F) :
    frobenius (𝔓.under (𝓞 F)) = AlgEquiv.restrictNormalHom F (frobenius 𝔓) := by
  rw [frobenius_eq_iff (by simpa)]
  simpa using actsAsPow_restrictNormalHom F (actsAsPow_frobenius_inv 𝔓)

variable (L) in
theorem sum_law_mul_restrictNormalHom (good : p ∉ ramified F) (f : Gal(F/ℚ) → ℝ) :
    ∑ σ, law L p σ * f (AlgEquiv.restrictNormalHom F σ) = ∑ g, law F p g * f g := by
  by_cases hp : p.Prime
  swap
  · simp [law_of_not_prime hp]
  set r : Gal(L/ℚ) →* Gal(F/ℚ) := AlgEquiv.restrictNormalHom F
  have conj (τ : Gal(F/ℚ)) : ∑ σ, law L p σ * f (τ * r σ * τ⁻¹) = ∑ σ, law L p σ * f (r σ) := by
    obtain ⟨τ, rfl⟩ : ∃ σ, r σ = τ := AlgEquiv.restrictNormalHom_surjective L τ
    simpa [law_conj] using (MulAut.conj τ).toEquiv.sum_comp fun σ => law L p σ * f (r σ)
  calc _ = 𝔼 τ, ∑ σ, law L p σ * f (τ * r σ * τ⁻¹) := by simp [conj]
    _ = ∑ σ, law L p σ * ∑ g, law F p g * f g := by
      rw [Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      obtain zero | pos := (law_nonneg L p σ).eq_or_lt
      · simp [← zero]
      rw [← Finset.mul_expect, sum_law_mul_eq_expect good (law_restrictNormalHom_pos F pos)]
    _ = _ := by rw [← Finset.sum_mul, sum_law L hp, one_mul]

end Subfield

omit [IsGalois ℚ F] in
variable (F) in
theorem sum_ramificationIdx_mul (hp : p.Prime) :
    ∑ 𝔭 ∈ primesAbove F {p}, 𝔭.asIdeal.ramificationIdx ℤ * 𝔭.normalizedLogNorm = log p := by
  rw [← primeAverage_ord_natCast (K := F) p, primeAverage_eq_sum (S := primesAbove F {p}),
    Finset.sum_div]
  · refine Finset.sum_congr rfl fun 𝔭 h => ?_
    obtain rfl : 𝔭.residueChar = p := by simpa using h
    simp [𝔭.ord_residueChar, HeightOneSpectrum.normalizedLogNorm, mul_div_assoc]
  · intro 𝔭 h
    rw [𝔭.ord_natCast_of_not_dvd, Int.cast_zero]
    simpa [Nat.prime_dvd_prime_iff_eq 𝔭.residueChar_prime hp] using h

omit [IsGalois ℚ F] in
variable (F) in
theorem logRootDiscr_eq_sum : logRootDiscr F =
    ∑ p ∈ ramified F, ∑ 𝔭 ∈ primesAbove F {p}, 𝔭.differentExponent ℚ * 𝔭.normalizedLogNorm := by
  classical
  rw [logRootDiscr_eq_primeAverage, primeAverage_eq_sum (S := primesAbove F (ramified F)),
    Finset.sum_div, ← Finset.sum_fiberwise_of_maps_to (g := fun 𝔭 => 𝔭.residueChar)
      (t := ramified F) (by simp)]
  · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr ?_ fun 𝔭 _ => ?_
    · ext 𝔭
      simp +contextual [hp]
    · simp [HeightOneSpectrum.normalizedLogNorm, mul_div_assoc]
  · intro 𝔭 h
    rw [Nat.cast_eq_zero, HeightOneSpectrum.differentExponent_eq_zero_iff,
      𝔭.ramificationIdx_ringOfIntegers_rat]
    by_contra ne
    exact not_dvd_discr (F := F) 𝔭.residueChar_prime (by simpa using h)
      ((dvd_discr_iff_exists_ramificationIdx_ne_one F 𝔭.residueChar_prime).2 ⟨𝔭, rfl, ne⟩)

variable (F) in
theorem sum_log_ramified_le : ∑ p ∈ ramified F, log p ≤ 2 * logRootDiscr F := by
  rw [logRootDiscr_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨prime, dvd⟩ := mem_ramified.1 hp
  obtain ⟨𝔮, rfl, ne⟩ := (dvd_discr_iff_exists_ramificationIdx_ne_one F prime).1 dvd
  rw [← sum_ramificationIdx_mul F prime, Finset.mul_sum]
  refine Finset.sum_le_sum fun 𝔭 h => ?_
  have same : 𝔭.residueChar = 𝔮.residueChar := by simpa using h
  have : 𝔭.asIdeal.LiesOver (.span {(𝔮.residueChar : ℤ)}) := same ▸ inferInstance
  have eq := Ideal.ramificationIdx_eq_of_isGaloisGroup (.span {(𝔮.residueChar : ℤ)})
    𝔭.asIdeal 𝔮.asIdeal Gal(F/ℚ)
  have le := 𝔭.ramificationIdx_le_differentExponent_add_one (K := ℚ)
  rw [𝔭.ramificationIdx_ringOfIntegers_rat] at le
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ 𝔭.normalizedLogNorm_pos.le
  norm_cast
  omega

omit [IsGalois ℚ F] in
variable (F) in
theorem logRootDiscr_le_sum : logRootDiscr F ≤ ∑ p ∈ ramified F, (log p + log (finrank ℚ F)) := by
  rw [logRootDiscr_eq_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have prime := (mem_ramified.1 hp).1
  calc _ ≤ (1 + Nat.log p (finrank ℚ F)) * log p := by
        rw [← sum_ramificationIdx_mul F prime, Finset.mul_sum]
        refine Finset.sum_le_sum fun 𝔭 h => ?_
        obtain rfl : 𝔭.residueChar = p := by simpa using h
        rw [← mul_assoc, mul_comm (1 + _)]
        exact mul_le_mul_of_nonneg_right (mod_cast differentExponent_le_ramificationIdx_int_mul 𝔭)
          𝔭.normalizedLogNorm_pos.le
    _ ≤ _ := by
        rw [one_add_mul, ← Real.log_pow, add_le_add_iff_left]
        exact log_le_log (mod_cast pow_pos prime.pos _)
          (mod_cast Nat.pow_log_le_self p finrank_pos.ne')

end FontaineMazurTheory.Primes
