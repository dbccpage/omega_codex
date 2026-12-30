import Gln.Reciprocity.FontaineMazur.Comparison.Ramification.Inertia

open NumberField AlgEquiv

namespace FontaineMazurTheory.Checks.ArtinExamples

attribute [local instance] FractionRing.liftAlgebra in
theorem artin {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ}
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [IsGalois K E]
    (ρ₀ : Gal(E/K) →* GL (Fin r) (PadicAlgCl ℓ))
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ))
    (hρ : ρ = ρ₀.comp (restrictNormalHom E)) :
    Continuous ρ ∧ (ramified ρ).Finite ∧ FiniteInertia ρ := by
  subst hρ
  have : NumberField E := NumberField.of_module_finite K E
  refine ⟨(continuous_of_discreteTopology (f := ρ₀)).comp
    (InfiniteGalois.restrictNormalHom_continuous E), ?_,
    fun 𝔓 _ _ => (Set.finite_range ρ₀).subset (by rintro _ ⟨σ, -, rfl⟩; exact ⟨_, rfl⟩)⟩
  refine ((Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 E))).image
    fun w => w.asIdeal.under (𝓞 K)).subset ?_
  rintro 𝔭 ⟨𝔓, h𝔓, hover, σ, hσ, hne⟩
  refine ⟨⟨𝔓.under (𝓞 E), inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField E)⟩, ?_,
    (Ideal.under_under 𝔓).trans hover.over.symm⟩
  refine (dvd_differentIdeal_iff (A := 𝓞 K) (P := 𝔓.under (𝓞 E))).2 fun hunr => hne ?_
  have h1 := card_map_inertia K E 𝔓
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (𝔓.under (𝓞 K)) (𝔓.under (𝓞 E)) Gal(E/K),
    Ideal.ramificationIdx_eq_one, Subgroup.card_eq_one, Subgroup.map_eq_bot_iff] at h1
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 (h1 hσ), map_one]

section Cyclotomic

variable (K L : Type) [Field K] [Field L] [Algebra K L] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

noncomputable def toMatrix : ℤ_[ℓ] →+* Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ) :=
  (Matrix.scalar (Fin 1)).comp ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp PadicInt.Coe.ringHom)

noncomputable def cyc : Gal(L/K) →* GL (Fin 1) (PadicAlgCl ℓ) :=
  (Units.map (toMatrix ℓ).toMonoidHom).comp
    ((cyclotomicCharacter L ℓ).comp (MulSemiringAction.toRingAut Gal(L/K) L))

theorem continuous_cyc : Continuous (cyc K L ℓ) := by
  have h : Continuous (toMatrix ℓ) := Continuous.matrix_diagonal (continuous_pi fun _ =>
    (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val)
  exact (Continuous.units_map (toMatrix ℓ).toMonoidHom h).comp (cyclotomicCharacter.continuous ℓ K L)

variable {K L ℓ} in
theorem cyc_eq_one_iff [IsAlgClosed L] [CharZero L] (σ : Gal(L/K)) :
    cyc K L ℓ σ = 1 ↔ ∀ (n : ℕ) (t : L), t ^ ℓ ^ n = 1 → σ t = t := by
  have hinj : Function.Injective (toMatrix ℓ) := fun a b hab =>
    Subtype.ext ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective (Matrix.scalar_inj.1 hab))
  have h1 : cyc K L ℓ σ = 1 ↔ cyclotomicCharacter L ℓ σ.toRingEquiv = 1 :=
    map_eq_one_iff (Units.map (toMatrix ℓ).toMonoidHom) (Units.map_injective hinj)
  rw [h1]
  refine ⟨fun h n t ht => ?_, fun h => Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)⟩
  · have := cyclotomicCharacter.spec ℓ σ.toRingEquiv t ht
    rwa [h, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ ht, pow_one] at this
  · rw [cyclotomicCharacter.toZModPow, Units.val_one, map_one]
    refine (modularCyclotomicCharacter.unique L _ σ.toRingEquiv fun t ht => ?_).symm
    have ht' := (mem_rootsOfUnity' _ _).1 ht
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ ht', pow_one]
    exact h n t ht'

theorem ramified_cyc [NumberField K] :
    ramified (cyc K (AlgebraicClosure K) ℓ) ⊆ {𝔭 | (ℓ : 𝓞 K) ∈ 𝔭} := by
  rintro 𝔭 ⟨𝔓, h𝔓, hover, σ, hσ, hne⟩
  suffices (ℓ : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 by simpa [hover.over] using this
  rw [Ne, cyc_eq_one_iff] at hne
  push Not at hne
  obtain ⟨n, t, ht, hne⟩ := hne
  have hpos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 (AlgebraicClosure K), (x : AlgebraicClosure K) = t :=
    ⟨⟨t, IsIntegral.of_pow hpos (ht ▸ isIntegral_one)⟩, rfl⟩
  have hx : x ^ ℓ ^ n = 1 := RingOfIntegers.ext (by simpa using ht)
  have h1 := geom_sum₂_mul (σ • x) x (ℓ ^ n)
  rw [← smul_pow', hx, smul_one, sub_self, mul_eq_zero, sub_eq_zero] at h1
  have h2 := congrArg (Ideal.Quotient.mk 𝔓)
    (h1.resolve_right fun h => hne (congrArg (fun z : 𝓞 (AlgebraicClosure K) => (z : AlgebraicClosure K)) h))
  have h3 : Ideal.Quotient.mk 𝔓 (σ • x) = Ideal.Quotient.mk 𝔓 x := Ideal.Quotient.eq.2 (hσ x)
  simp only [map_sum, map_mul, map_pow, h3, geom_sum₂_self, map_zero] at h2
  have hu : IsUnit (Ideal.Quotient.mk 𝔓 x) := (IsUnit.of_pow_eq_one hx hpos.ne').map _
  rw [(hu.pow _).mul_left_eq_zero, Nat.cast_pow] at h2
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact eq_zero_of_pow_eq_zero h2

theorem finite_ramified_cyc [NumberField K] : (ramified (cyc K (AlgebraicClosure K) ℓ)).Finite :=
  (Ring.HasFiniteQuotients.finite_setOf_mem (ℓ : 𝓞 K) (Nat.cast_ne_zero.2 hℓ.out.ne_zero)).subset
    (ramified_cyc K ℓ)

theorem dvd_card_cyc_inertia [Algebra ℚ L] [IsAlgClosed L] [IsGalois ℚ L] (𝔓 : Ideal (𝓞 L))
    [𝔓.IsMaximal] [𝔓.LiesOver (Ideal.span {(ℓ : ℤ)})] (k : ℕ) (E : Type) [Field E] [NumberField E]
    (hE : IsCyclotomicExtension {ℓ ^ (k + 1)} ℚ E) :
    ℓ ^ k * (ℓ - 1) ∣ Nat.card ((𝔓.inertia Gal(L/ℚ)).map (cyc ℚ L ℓ)) := by
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {ℓ ^ (k + 1)} ℚ E
  let ι : E →ₐ[ℚ] L := IsAlgClosed.lift
  let _ : Algebra E L := ι.toRingHom.toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  have := IsScalarTower.of_algebraMap_eq (R := ℚ) (S := E) (A := L) fun x => (ι.commutes x).symm
  rw [← IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime_pow ℓ k E,
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/ℚ)) _ (𝔓.under (𝓞 E)), ← map_inertia ℚ E 𝔓,
    ← Subgroup.relIndex_ker, ← Subgroup.relIndex_ker]
  refine Subgroup.relIndex_dvd_of_le_left _ fun σ hσ => ?_
  have hζ := IsCyclotomicExtension.zeta_spec (ℓ ^ (k + 1)) ℚ E
  refine AlgEquiv.coe_algHom_injective ((hζ.powerBasis ℚ).algHom_ext ?_)
  rw [hζ.powerBasis_gen ℚ]
  exact (algebraMap E L).injective ((restrictNormal_commutes σ E _).trans
    ((cyc_eq_one_iff σ).1 hσ (k + 1) _ (by rw [← map_pow, hζ.pow_eq_one, map_one])))

theorem exists_infinite_cyc_inertia [Algebra ℚ L] [IsAlgClosed L] [CharZero L] (h : IsGalois ℚ L) :
    ∃ 𝔓 : Ideal (𝓞 L), 𝔓.IsMaximal ∧ (ℓ : 𝓞 L) ∈ 𝔓 ∧ (cyc ℚ L ℓ '' 𝔓.inertia Gal(L/ℚ)).Infinite := by
  obtain ⟨𝔓, h𝔓, hover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) (Ideal.span {(ℓ : ℤ)})
  refine ⟨𝔓, h𝔓, ?_, fun hfin => ?_⟩
  · have := Ideal.mem_span_singleton_self (ℓ : ℤ)
    rw [hover.over] at this
    simpa using this
  have : Finite ((𝔓.inertia Gal(L/ℚ)).map (cyc ℚ L ℓ)) := hfin.to_subtype
  have key (k : ℕ) := Nat.le_of_dvd Nat.card_pos (dvd_of_mul_right_dvd
    (dvd_card_cyc_inertia L ℓ 𝔓 k (CyclotomicField (ℓ ^ (k + 1)) ℚ)
      (CyclotomicField.isCyclotomicExtension (ℓ ^ (k + 1)) ℚ)))
  exact (Nat.lt_pow_self hℓ.out.one_lt).not_ge (key _)

theorem cyclotomic_example : ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin 1) (PadicAlgCl ℓ)),
    Continuous ρ ∧ (ramified ρ).Finite ∧ ¬ FiniteInertia ρ ∧ (Set.range ρ).Infinite := by
  have hG (K : Type) [Field K] [NumberField K] : IsGalois K (AlgebraicClosure K) := inferInstance
  let _ : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  obtain ⟨𝔓, h𝔓, hmem, hinf⟩ := exists_infinite_cyc_inertia (AlgebraicClosure ℚ) ℓ (hG ℚ)
  exact ⟨ℚ, inferInstance, inferInstance, cyc ℚ (AlgebraicClosure ℚ) ℓ, continuous_cyc _ _ _,
    finite_ramified_cyc ℚ ℓ, fun h => hinf (h 𝔓 h𝔓 hmem), hinf.mono (Set.image_subset_range _ _)⟩

end Cyclotomic

end FontaineMazurTheory.Checks.ArtinExamples
