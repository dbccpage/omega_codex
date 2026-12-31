import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Steps
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Examples
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwist
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Checks.DeRhamExamples ReciprocityAllWeights.LocalGlobalCompatibility

namespace MainClauses.ArithmeticGeometry.PureGeometricRepresentations

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {R R' : Rep F ℓ r} {m : ℤ}

theorem kappa_one : kappa ℓ 1 = 1 := mul_left_cancel₀ (kappa_ne_zero 1) (by rw [← kappa_mul, mul_one, mul_one])

omit [NumberField F] in
theorem exists_isTwist (R : Rep F ℓ r) (m : ℤ) : ∃ R', IsTwist m R R' := by
  refine ⟨MonoidHom.toHomUnits ⟨⟨fun g => (kappa ℓ (g.restrictScalars ℚ))⁻¹ ^ m • (R g).val, ?_⟩, fun a b => ?_⟩, fun _ => rfl⟩
  · show (kappa ℓ 1)⁻¹ ^ m • (R 1).val = 1
    rw [kappa_one, inv_one, _root_.one_zpow, one_smul, map_one, Units.val_one]
  · show (kappa ℓ (a.restrictScalars ℚ * b.restrictScalars ℚ))⁻¹ ^ m • (R (a * b)).val = (_ • _) * (_ • _)
    rw [kappa_mul, map_mul, Units.val_mul, mul_inv, mul_zpow, smul_mul_smul_comm]

theorem comp_eq_twist (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (h : IsTwist m R R') :
    R'.comp i.autCongr.symm.toMonoidHom = twist (R.comp i.autCongr.symm.toMonoidHom) (-m) := by
  refine MonoidHom.ext fun g => Units.ext ((h (i.autCongr.symm g)).trans ?_)
  have eq : cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ ((i.autCongr.symm g).restrictScalars ℚ).toRingEquiv = FontaineMazurTheory.Checks.TateTwistExamples.chi F ℓ g :=
    Twist.cyclotomic_congr ℓ i.toRingEquiv.toRingHom (g' := g.toRingEquiv) fun x => i.apply_symm_apply (g (i x))
  rw [twist_val, kappa, eq, ← algebraMap_smul (R := ℚ_[ℓ]) (PadicAlgCl ℓ), map_zpow₀, _root_.inv_zpow',
    IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
  rfl

omit [NumberField F] in
theorem kappa_frobenius {𝔭 : Ideal (𝓞 F)} (away : (ℓ : 𝓞 F) ∉ 𝔭) {𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb)} (max : 𝔓.IsMaximal) (lies : 𝔓.LiesOver 𝔭)
    {g : Gal(CharactersWithLocalConditions.Qb/F)} {q : ℕ} (frob : ∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ q ∈ 𝔓) : (kappa ℓ (g⁻¹.restrictScalars ℚ))⁻¹ = q := by
  have no : (ℓ : 𝓞 CharactersWithLocalConditions.Qb) ∉ 𝔓 := fun mem => away (by
    rw [lies.over, Ideal.mem_comap, map_natCast]; exact mem)
  rw [← map_natCast (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)),
    ← FontaineMazurTheory.Traces.Galois.normCharacter_eq (ℓ := ℓ) (σ := g⁻¹.restrictScalars ℚ) (m := q) no frob, kappa, ← map_units_inv]
  rfl

theorem st_twist : St_twist := fun F _ i ℓ _ r R m => by
  refine ⟨exists_isTwist R m, fun R' h => ⟨fun geo => ?_, fun σ w pure => ?_⟩⟩
  · obtain ⟨a, b, c⟩ := (geometric_iff _).1 (((geometric_iff _).2 ⟨geo.1, geo.2, geo.3⟩).twist (-m))
    rw [← comp_eq_twist i h] at a b c
    exact ⟨a, b, c⟩
  · refine (pure.and_eventually (eventually_notMem ℓ F)).mono fun 𝔭 ⟨k, away⟩ 𝔓 max lies g frob α root => ?_
    have ne : Ideal.absNorm 𝔭.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 𝔭.ne_bot
    rw [h, kappa_frobenius away max lies frob] at root
    obtain ⟨β, hβ, rfl⟩ := ReciprocityAllWeights.WeightMonodromy₂.exists_root_of_smul (zpow_ne_zero m (Nat.cast_ne_zero.2 ne)) root
    rw [map_mul, norm_mul, mul_pow, k 𝔓 max lies g frob β hβ, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast,
      zpow_add₀ (Nat.cast_ne_zero.2 ne), mul_comm, mul_comm 2 m, _root_.zpow_mul, zpow_ofNat]

end MainClauses.ArithmeticGeometry.PureGeometricRepresentations
