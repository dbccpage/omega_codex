import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling.HasseNormTheorem

noncomputable section
namespace SteinbergRankThree.Hasse
open NumberField GaussianFoundations.Artin Polynomial

variable {F : Type} [Field F] [NumberField F] {ζ e : F} {n : ℕ}

theorem zeta_eq {F : Type*} [Field F] {ζ : F} (h : IsPrimitiveRoot ζ 3) : 1 + ζ + ζ ^ 2 = 0 := by
  simpa [Finset.sum_range_succ] using h.geom_sum_eq_zero (by decide)

theorem exists_normForm (hζ : IsPrimitiveRoot ζ 3) (e0 : e ≠ 0) (ie : IsIntegral ℤ e) (n0 : n ≠ 0) (dvd : IsIntegral ℤ (n / e))
    {t : 𝓞 F} (d : (((3 * n) ^ 6 : ℕ) : 𝓞 F) ∣ t - 1) {𝔞 : Ideal (𝓞 F)} (h : 𝔞 ^ 3 = .span {t}) :
    ∃ x y z : F, x ^ 3 + e * y ^ 3 + e ^ 2 * z ^ 3 - 3 * e * x * y * z = t := by
  have z := zeta_eq hζ
  by_cases! cube : ∃ s, s ^ 3 = e
  · obtain ⟨s, rfl⟩ := cube
    have : s ≠ 0 := by simpa using e0
    exact ⟨(t + 2) / 3, (t - 1) / (3 * s), (t - 1) / (3 * s ^ 2), by field_simp; ring⟩
  have irr := X_pow_sub_C_irreducible_of_prime Nat.prime_three cube
  have ne : (primitiveRoots 3 F).Nonempty := ⟨ζ, (mem_primitiveRoots three_pos).2 hζ⟩
  obtain ⟨K, _, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K), IsSplittingField F K (X ^ 3 - C e) :=
    ⟨(X ^ 3 - C e).SplittingField, inferInstance, .of_module_finite F _, inferInstance, inferInstance⟩
  have := isGalois_of_isSplittingField_X_pow_sub_C ne irr K
  have := isCyclic_of_isSplittingField_X_pow_sub_C ne irr K
  obtain ⟨α, hα⟩ : ∃ α : K, α ^ 3 = algebraMap F K e := ⟨_, rootOfSplitsXPowSubC_pow e K⟩
  obtain ⟨σ, sα, iα, bij⟩ : ∃ σ : Gal(K/F), σ α = ζ • α ∧ σ⁻¹ α = ζ ^ 2 • α ∧ Function.Bijective ![1, σ, σ⁻¹] := by
    let f := (autEquivZmod irr K hζ).symm
    refine ⟨f (.ofAdd 1), by simpa using autEquivZmod_symm_apply_natCast irr K hα hζ 1,
      by rw [← map_inv]; exact autEquivZmod_symm_apply_natCast irr K hα hζ 2, ?_⟩
    rw [show ![1, f (.ofAdd 1), (f (.ofAdd 1))⁻¹] = f ∘ ![1, .ofAdd 1, (Multiplicative.ofAdd 1)⁻¹] from funext fun i => by fin_cases i <;> simp]
    exact f.bijective.comp (by decide)
  have coord (x : K) : ∃ p q s : F, algebraMap F K p + algebraMap F K q * α + algebraMap F K s * α ^ 2 = x := by
    obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval F α ((Algebra.adjoin_root_eq_top_of_isSplittingField ne irr hα).ge (Algebra.mem_top (x := x)))
    have lt := natDegree_modByMonic_lt P (monic_X_pow_sub_C e three_ne_zero) irr.ne_one
    rw [natDegree_X_pow_sub_C] at lt
    rw [← aeval_modByMonic_eq_self_of_root (q := X ^ 3 - C e) (by simp [hα]), aeval_eq_sum_range' lt]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Algebra.smul_def, pow_zero, mul_one, pow_one]
    exact ⟨_, _, _, rfl⟩
  have z' : 1 + algebraMap F K ζ + algebraMap F K ζ ^ 2 = 0 := by simpa using congrArg (algebraMap F K) z
  have e' : algebraMap F K e ≠ 0 := by simpa
  have int : IsIntegral ℤ α := .of_pow three_pos (hα ▸ ie.algebraMap)
  have tθ (p q s : F) : tr F ((1 + α + α ^ 2) / 3 * (algebraMap F K p + algebraMap F K q * α + algebraMap F K s * α ^ 2)) =
      algebraMap F K (p + e * (q + s)) := by
    simp only [tr, AddMonoidHom.mk'_apply, ← bij.sum_comp, Fin.sum_univ_three, Matrix.cons_val, AlgEquiv.one_apply, map_mul, map_add, map_div₀,
      map_pow, map_one, map_ofNat, AlgEquiv.commutes, sα, iα, Algebra.smul_def, ← hα]
    clear * - z'; grind
  let L : Level F K := {
    r := 3 * n
    θ := (1 + α + α ^ 2) / 3
    b g := g⁻¹ ((1 + (α + α ^ 2) / algebraMap F K e) / 3)
    one_lt := by omega
    tr_θ := by simpa using tθ 1 0 0
    expand x := by
      obtain ⟨p, q, s, rfl⟩ := coord x
      have k {g : Gal(K/F)} {c : F} (h : g α = c • α) : g (algebraMap F K p + algebraMap F K q * α + algebraMap F K s * α ^ 2) =
          algebraMap F K p + algebraMap F K (q * c) * α + algebraMap F K (s * c ^ 2) * α ^ 2 := by simp [h, Algebra.smul_def]; ring
      simp only [← bij.sum_comp, Fin.sum_univ_three, Matrix.cons_val, AlgEquiv.one_apply, inv_one, inv_inv, k sα, k iα, tθ]
      simp only [map_mul, map_add, map_div₀, map_pow, map_one, map_ofNat, AlgEquiv.commutes, sα, iα, Algebra.smul_def]
      field_simp
      clear * - z'; grind
    int_θ := by convert ((isIntegral_one.add int).add (int.pow 2)).nsmul n using 1; simp; ring
    int_b g := by
      rw [← map_natCast g⁻¹, ← map_mul]
      refine .map g⁻¹ ?_
      convert (isIntegral_one.nsmul n).add ((int.add (int.pow 2)).mul (dvd.algebraMap (B := K))) using 1; simp; ring
    int_card := by
      rw [← Nat.card_eq_of_bijective _ bij]
      convert (isIntegral_one (R := ℤ) (B := K)).nsmul n using 1; simp; ring }
  obtain ⟨x, f⟩ := exists_norm L d (fun φ => by have := congrArg φ z; simp at this; nlinarith [sq_nonneg (2 * φ ζ + 1)])
    (𝔞 := 𝔞.map (algebraMap _ _)) (by
      rw [Ideal.relNorm_algebraMap, ← IsGaloisGroup.card_eq_finrank' Gal(K/F) (𝓞 F) (𝓞 K), ← Nat.card_eq_of_bijective _ bij]; simpa)
  obtain ⟨p, q, s, rfl⟩ := coord x
  refine ⟨p, q, s, (algebraMap F K).injective (.trans ?_ f)⟩
  simp only [← bij.prod_comp, Fin.prod_univ_three, Matrix.cons_val, AlgEquiv.one_apply, map_mul, map_add, map_sub,
    map_pow, map_ofNat, AlgEquiv.commutes, sα, iα, Algebra.smul_def, ← hα]
  clear * - z'; grind

theorem exists_ideal_cube {a b : 𝓞 F} {t : F} (h : t ^ 3 = a * b) (c : IsCoprime a b) : ∃ 𝔞 : Ideal (𝓞 F), 𝔞 ^ 3 = .span {a} := by
  obtain ⟨t, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 (.of_pow three_pos (h ▸ (a * b).2) : IsIntegral ℤ t)
  have h : t ^ 3 = a * b := RingOfIntegers.ext (by simpa)
  obtain ⟨𝔞, e⟩ := exists_eq_pow_of_mul_eq_pow (a := Ideal.span {a}) (b := .span {b}) (c := .span {t}) (k := 3)
    (by simpa [Ideal.isCoprime_iff_sup_eq] using (Ideal.isCoprime_span_singleton_iff a b).2 c)
    (by rw [Ideal.span_singleton_pow, h, Ideal.span_singleton_mul_span_singleton])
  exact ⟨𝔞, e.symm⟩

end SteinbergRankThree.Hasse
