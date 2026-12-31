import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling.Kummer
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling.CongruentToOne
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling.SymbolAlgebras

namespace SteinbergRankThree.Hasse
open NumberField Module Polynomial IntermediateField

section
variable {F : Type} [Field F] [NumberField F]

theorem exists_rootField {p : F[X]} {n : ℕ} (h : p.natDegree = n + 1) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (x : K), aeval x p = 0 ∧ finrank F K ≤ n + 1 := by
  have := fact_irreducible_factor p
  have z := this.out.ne_zero
  have d := factor_dvd_of_natDegree_ne_zero (h.trans_ne n.succ_ne_zero)
  have := (AdjoinRoot.powerBasis z).finite
  exact ⟨AdjoinRoot p.factor, inferInstance, .of_module_finite F _, inferInstance, .root _, by simpa using d,
    (AdjoinRoot.powerBasis z).finrank.trans_le (h ▸ natDegree_le_of_dvd d (by rintro rfl; simp at h))⟩

theorem exists_nat_mul (x : F) : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ (n * x) := by
  obtain ⟨d, z, h⟩ := exists_integral_multiples ℤ ℚ {x}
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg <;> exact ⟨n, by simpa using z, by simpa using h⟩

theorem exists_cube_mul (x : F) : ∃ n : F, n ≠ 0 ∧ IsIntegral ℤ (n ^ 3 * x) := by
  obtain ⟨n, z, h⟩ := exists_nat_mul x
  exact ⟨n, by simpa, by convert h.nsmul (n ^ 2) using 1; simp; ring⟩

end

variable [Datum]

theorem not_isotropic : ¬Isotropic E := by
  rintro ⟨x, n, z⟩
  obtain ⟨d, rfl⟩ : ∃ d, Alg.of E d = x := ⟨basisD.repr.symm ((Alg.basis E).repr x), (Alg.basis E).ext_elem (by simp)⟩
  simp_all

theorem exists_symbol : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra E K) (ζ : K) (c j : Alg K) (b : 𝓞 E),
    finrank E K ≤ 2 ∧ IsPrimitiveRoot ζ 3 ∧ c * j = ζ • (j * c) ∧ b ≠ 0 ∧ reducedNorm₂ c = algebraMap E K b ∧ reducedNorm₂ j ≠ 0 ∧ IsIntegral ℤ (reducedNorm₂ j) := by
  obtain ⟨K, _, _, _, ζ, p, le⟩ := exists_rootField (n := 1) (natDegree_cyclotomic 3 E)
  rw [← eval_map_algebraMap, map_cyclotomic] at p
  obtain ⟨c, c0, t, s⟩ := exists_pure
  have u : reducedNorm₂ (Alg.of K c) ≠ 0 := by simpa
  obtain ⟨d, n⟩ : ∃ d, Alg.of K c * d ≠ d * Alg.of K c := by
    by_contra! h
    obtain ⟨r, e⟩ := Alg.exists_eq_algebraMap fun _ => (h _).symm
    obtain rfl : r = 0 := by simpa [t, Algebra.algebraMap_eq_smul_one] using congrArg trd e
    exact u (by rw [e, reducedNorm_algebraMap₄]; simp)
  obtain ⟨ζ, j, p, j0, h⟩ := exists_eigenvector (isRoot_cyclotomic_iff.1 p) (b := reducedNorm₂ (Alg.of K c))
    (by rw [Alg.cube, Algebra.algebraMap_eq_smul_one]; simp [t, s]) (isUnit_reducedNorm.1 u.isUnit) n
  have : reducedNorm₂ j ≠ 0 := fun z => not_isotropic (Isotropic.descend ⟨j, j0, z⟩ (Nat.not_dvd_of_pos_of_lt finrank_pos (by omega)))
  obtain ⟨m, m0, im⟩ := exists_cube_mul (divisionReducedNorm c)
  obtain ⟨n, n0, i⟩ := exists_cube_mul (reducedNorm₂ j)
  obtain ⟨b, e⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 E)).1 im
  exact ⟨K, _, ‹_›, _, ζ, algebraMap E K m • Alg.of K c, n • j, b, le, p,
    by simp only [smul_mul_smul_comm, h]; module, RingOfIntegers.coe_ne_zero_iff.1 (by simp [e, m0, c0]), by simp [e, reducedNorm_smul], by simp [reducedNorm_smul, *],
    by rwa [reducedNorm_smul]⟩

theorem reducedNorm_eq_of_cube_eq_algebraMap {x : D} {a : E} (h : x ^ 3 = algebraMap E D a) : divisionReducedNorm x = a := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  have φ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  exact φ.injective ((Odd.strictMono_pow (n := 3) (by decide)).injective (by simpa using congr(φ (divisionReducedNorm $h))))

theorem exists_cube : ∃ (b : E) (N : ℕ), b ≠ 0 ∧ 1 < N ∧ ∀ t : 𝓞 E, ∃ x : D, x ^ 3 = algebraMap E D ((1 + N * t) * b) := by
  obtain ⟨F, _, _, _, ζ, c, j, b, two, p, h, b0, nc, j0, int⟩ := exists_symbol
  obtain ⟨n, n0, dvd⟩ := exists_nat_mul (reducedNorm₂ j)⁻¹
  obtain ⟨m, m0, b', hb⟩ : ∃ m : ℕ, m ≠ 0 ∧ b ∣ m :=
    ⟨_, by simpa only [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot], Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)⟩
  refine ⟨b, (3 * n) ^ 6 * m, by simpa, one_lt_mul_of_lt_of_le (Nat.one_lt_pow (by decide) (by omega)) (by omega), fun s => ?_⟩
  obtain ⟨a, e, d, co⟩ : ∃ a : 𝓞 E, (a : E) = 1 + ((3 * n) ^ 6 * m : ℕ) * s ∧ (((3 * n) ^ 6 : ℕ) : 𝓞 E) ∣ a - 1 ∧ IsCoprime a b :=
    ⟨1 + (3 * n) ^ 6 * m * s, by simp [map_ofNat], ⟨m * s, by push_cast; ring⟩, 1, -(3 * n) ^ 6 * b' * s, by rw [hb]; ring⟩
  rw [← e]
  by_cases! cube : ∃ x : E, x ^ 3 = a * b
  · obtain ⟨x, e⟩ := cube
    exact ⟨algebraMap E D x, by rw [← e, map_pow]⟩
  obtain ⟨K, _, _, _, t, ht, three⟩ := exists_rootField (natDegree_X_pow_sub_C (n := 3) (r := algebraMap E F (a * b)))
  let _ := ((algebraMap F K).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F K := .of_algebraMap_eq' rfl
  replace ht : t ^ 3 = algebraMap E K (a * b) := by rwa [map_sub, aeval_C, aeval_X_pow, sub_eq_zero] at ht
  have iso : Isotropic K := by
    obtain ⟨𝔞, k⟩ := exists_ideal_cube (ht.trans (map_mul ..)) (co.map (algebraMap _ (𝓞 K)))
    let φ := IsScalarTower.toAlgHom E F K
    have p := p.map_of_injective (f := φ) φ.injective
    obtain ⟨x, y, z, e⟩ := exists_normForm p (e := φ (reducedNorm₂ j)) (by simpa) (int.map φ) n0 (by simpa [div_eq_mul_inv] using dvd.map φ)
      (by simpa only [map_natCast, map_sub, map_one] using map_dvd (algebraMap _ (𝓞 K)) d) k
    refine isotropic (c := Alg.map φ c) (j := Alg.map φ j) (x := x) (y := y) (z := z) (t := t) (by simpa using congrArg (Alg.map φ) h)
      (p.ne_zero three_ne_zero) (p.pow_ne_one_of_pos_of_lt (by decide) (by decide)) (by simpa) ?_ ?_
    · rintro rfl; exact cube 0 ((algebraMap E K).injective (by simpa using ht))
    · rw [reducedNorm_map₂, e, reducedNorm_map₂, nc, φ.commutes, ht, map_mul]; rfl
  have dim : finrank E E⟮t⟯ = 3 := by
    rw [adjoin.finrank (.of_finite E t), ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Nat.prime_three cube)
      (by simp [ht]) (monic_X_pow_sub_C _ three_ne_zero), natDegree_X_pow_sub_C]
  refine (iso.descend (F := E⟮t⟯) (Nat.not_dvd_of_pos_of_lt finrank_pos ?_)).exists_cube dim (t := AdjoinSimple.gen E t) (Subtype.ext ht)
  have := Nat.mul_le_mul two three
  rw [finrank_mul_finrank, ← finrank_mul_finrank E E⟮t⟯, dim] at this
  omega

theorem exists_divisionReducedNorm_eq (a : E) : ∃ x, divisionReducedNorm x = a := by
  obtain rfl | a0 := eq_or_ne a 0
  · exact ⟨0, by simp⟩
  obtain ⟨b, N, b0, l, h⟩ := exists_cube
  obtain ⟨d, t, e⟩ := exists_near a0 l.ne_bot
  choose x h using h
  have d0 := right_ne_zero_of_mul (e ▸ GaussianFoundations.Artin.one_add_ne_zero l t)
  let f : D →*₀ E := { divisionReducedNorm with map_zero' := by simp }
  refine ⟨x t / x 0 / d, ((map_div₀ f ..).trans (congrArg (· / _) (map_div₀ f ..))).trans (?_ : divisionReducedNorm _ / divisionReducedNorm _ / divisionReducedNorm _ = a)⟩
  rw [reducedNorm_eq_of_cube_eq_algebraMap (h t), reducedNorm_eq_of_cube_eq_algebraMap (h 0), ← e]
  simp [b0, d0]

end SteinbergRankThree.Hasse
