import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Hecke.CMField

noncomputable section

open NumberField Finset
open scoped Pointwise Classical

namespace FontaineMazurTheory.Local.Hodge.ComplexMultiplicationCharacters

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {c : Gal(F/ℚ)}

variable (c) in
def skewNorm : 𝓞 F →* 𝓞 F where
  toFun a := c • a * ∏ g ∈ univ.erase (1 : Gal(F/ℚ)), g • a
  map_one' := by simp
  map_mul' a b := by simp only [smul_mul', prod_mul_distrib]; ring

omit [IsGalois ℚ F] in
theorem skewNorm_apply (a : 𝓞 F) : skewNorm c a = c • a * ∏ g ∈ univ.erase (1 : Gal(F/ℚ)), g • a := rfl

theorem prod_smul (a : 𝓞 F) : ∏ g : Gal(F/ℚ), g • a = (Algebra.norm ℤ a : ℤ) := by
  have := Algebra.norm_eq_prod_automorphisms ℚ (a : F)
  rw [← Algebra.coe_norm_int, map_intCast] at this
  apply FaithfulSMul.algebraMap_injective (𝓞 F) F
  rw [map_prod, map_intCast, this]; rfl

theorem IsConjugation.norm_skewNorm (h : IsConjugation c) (e : F →+* ℂ) (a : 𝓞 F) :
    ‖e (skewNorm c a)‖ = Ideal.absNorm (Ideal.span {a}) := by
  let f := e.comp (algebraMap (𝓞 F) F)
  have : ‖f (c • a)‖ = ‖f ((1 : Gal(F/ℚ)) • a)‖ := (congrArg norm (h.apply e a)).trans (Complex.norm_conj _)
  change ‖f _‖ = _
  rw [skewNorm_apply, map_mul, norm_mul, this, ← norm_mul, ← map_mul, mul_prod_erase _ (· • a) (mem_univ _), prod_smul, map_intCast]
  simp [Nat.cast_natAbs]

theorem IsConjugation.skewNorm_unit (h : IsConjugation c) (u : (𝓞 F)ˣ) : skewNorm c u ^ Nat.card (Units.torsion F) = 1 := by
  have m : Units.map (skewNorm c) u ∈ Units.torsion F := (Units.mem_torsion F).2 fun v =>
    (v.norm_embedding_eq _).symm.trans ((h.norm_skewNorm _ u).trans (by rw [Ideal.span_singleton_eq_top.2 u.isUnit]; simp))
  have := congrArg ((Units.coeHom _).comp (Units.torsion F).subtype) (pow_card_eq_one' (x := (⟨_, m⟩ : Units.torsion F)))
  rwa [map_pow, map_one] at this

theorem absNorm_dvd_skewNorm {g g' : Gal(F/ℚ)} (ne : g ≠ g') (a : 𝓞 F) :
    (Ideal.absNorm (Ideal.span {a}) : 𝓞 F) ∣ skewNorm c (g • a) * skewNorm c (g' • a) := by
  rw [Ideal.absNorm_span_singleton, ← Int.cast_natCast]
  refine (Int.cast_dvd_cast _ _ Int.natAbs_dvd_self).trans ?_
  rw [← prod_smul, ← Equiv.prod_comp (Equiv.mulRight g), ← prod_erase_mul _ _ (mem_univ 1)]
  simp only [Equiv.coe_mulRight, mul_smul, one_smul]
  refine mul_dvd_mul (dvd_mul_left ..) (Dvd.dvd.mul_left ?_ _)
  simpa [mul_smul] using dvd_prod_of_mem (· • g' • a) (mem_erase.2 ⟨mt mul_inv_eq_one.1 ne, mem_univ (g * g'⁻¹)⟩)

omit [IsGalois ℚ F] in
theorem exists_generator (I : Ideal (𝓞 F)) : ∃ a, I ^ classNumber F = Ideal.span {a} := by
  rcases eq_or_ne I 0 with rfl | ne
  · exact ⟨0, by rw [zero_pow (classNumber_ne_zero F)]; simp⟩
  have m := mem_nonZeroDivisors_of_ne_zero ne
  have : ClassGroup.mk0 ⟨I, m⟩ ^ classNumber F = 1 := pow_card_eq_one
  rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at this
  exact this.principal

structure IsSkew (N : ℕ) (ψ : Ideal (𝓞 F) →* 𝓞 F) : Prop where
  congruent : ∀ (n : ℕ) (a : 𝓞 F), (n : 𝓞 F) ∣ a - 1 → (n : 𝓞 F) ∣ ψ (.span {a}) - 1
  norm_eq : ∀ I (e : F →+* ℂ), ‖e (ψ I)‖ = Ideal.absNorm I ^ N
  dvd : ∀ I {g g' : Gal(F/ℚ)}, g ≠ g' → (Ideal.absNorm I : 𝓞 F) ∣ ψ (g • I) * ψ (g' • I)
  notMem : ∀ I : Ideal (𝓞 F), I.IsPrime → (∀ g : Gal(F/ℚ), g • I ≤ I → g = 1) → ψ I ∉ I

theorem IsConjugation.exists_isSkew (h : IsConjugation c) : ∃ N ψ, IsSkew (F := F) N ψ := by
  choose gen eq using exists_generator (F := F)
  have t0 : Nat.card (Units.torsion F) ≠ 0 := Nat.card_pos.ne'
  have unit := h.skewNorm_unit
  generalize Nat.card (Units.torsion F) = t at t0 unit
  obtain ⟨ψ, value⟩ : ∃ ψ : Ideal (𝓞 F) →* 𝓞 F, ∀ {I a}, I ^ classNumber F = Ideal.span {a} → ψ I = skewNorm c a ^ t := by
    have key {I a} (e : I ^ classNumber F = Ideal.span {a}) : skewNorm c (gen I) ^ t = skewNorm c a ^ t := by
      obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.1 ((eq I).symm.trans e)
      rw [map_mul, mul_pow, unit, mul_one]
    refine ⟨⟨⟨fun I => skewNorm c (gen I) ^ t, (key (a := 1) (by rw [one_pow]; simp)).trans (by simp)⟩, fun I J => ?_⟩, key⟩
    exact (key (a := gen I * gen J) (by rw [mul_pow, eq, eq, Ideal.span_singleton_mul_span_singleton])).trans (by rw [map_mul, mul_pow])
  have moved (g : Gal(F/ℚ)) I : (g • I) ^ classNumber F = Ideal.span {g • gen I} := by
    rw [← smul_pow', eq, Ideal.smul_closure, Set.smul_set_singleton]
  refine ⟨classNumber F * t, ψ, fun n a dvd => ?_, fun I e => ?_, fun I g g' ne => ?_, fun I prime free m => ?_⟩
  · have one (g : Gal(F/ℚ)) : Ideal.Quotient.mk (.span {(n : 𝓞 F)}) (g • a) = 1 := by
      have := map_dvd (MulSemiringAction.toRingHom _ (𝓞 F) g) dvd
      rw [map_natCast, map_sub, map_one] at this
      exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 this)
    rw [value (Ideal.span_singleton_pow ..), map_pow, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    simp [skewNorm_apply, one]
  · rw [value (eq I), RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow, norm_pow, ← RingOfIntegers.coe_eq_algebraMap,
      h.norm_skewNorm, ← eq, map_pow, Nat.cast_pow, pow_mul]
  · have := absNorm_dvd_skewNorm (c := c) ne (gen I)
    rw [← eq, map_pow, Nat.cast_pow] at this
    rw [value (moved g I), value (moved g' I), ← mul_pow]
    exact dvd_pow ((dvd_pow_self _ (classNumber_ne_zero F)).trans this) t0
  have fixed (g : Gal(F/ℚ)) (m : g • gen I ∈ I) : g = 1 :=
    free g (prime.le_of_pow_le ((moved g I).trans_le ((Ideal.span_singleton_le_iff_mem _).2 m)))
  rw [value (eq I)] at m
  rcases prime.mem_or_mem (prime.mem_of_pow_mem _ m) with m | m
  · exact h.ne_one (fixed c m)
  · obtain ⟨g, hg, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m
    exact ne_of_mem_erase hg (fixed g m)

end FontaineMazurTheory.Local.Hodge.ComplexMultiplicationCharacters
