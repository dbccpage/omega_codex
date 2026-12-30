import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Main
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Cover.MovingConstants
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Weights

noncomputable section

open Polynomial NumberField IsDedekindDomain FontaineMazurTheory.Transfer IsCyclotomicExtension.Rat
open AlgEquiv (restrictNormalHom)

namespace FontaineMazurTheory.DeRham.Loss

variable {F F' F₁ : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] [Field F₁] [NumberField F₁] {ℓ : ℕ}

theorem exists_common_field {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (σ : F →+* Ω) (σ' : F' →+* Ω) :
    ∃ (F₁ : Type) (_ : Field F₁) (_ : NumberField F₁) (_ : IsGalois ℚ F₁) (_ : Algebra F F₁) (_ : Algebra F' F₁) (σ₁ : F₁ →+* Ω),
      σ₁.comp (algebraMap F F₁) = σ ∧ σ₁.comp (algebraMap F' F₁) = σ' := by
  have : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange := σ.toRatAlgHom.toLinearMap.finiteDimensional_range
  have : FiniteDimensional ℚ σ'.toRatAlgHom.fieldRange := σ'.toRatAlgHom.toLinearMap.finiteDimensional_range
  obtain ⟨E, le⟩ : ∃ E : FiniteGaloisIntermediateField ℚ Ω, σ.toRatAlgHom.fieldRange ⊔ σ'.toRatAlgHom.fieldRange ≤ E.1 :=
    ⟨{ toIntermediateField := IntermediateField.normalClosure ℚ ↥(σ.toRatAlgHom.fieldRange ⊔ σ'.toRatAlgHom.fieldRange) Ω
       finiteDimensional := normalClosure.is_finiteDimensional ..
       isGalois := IsGalois.normalClosure .. }, IntermediateField.le_normalClosure _⟩
  exact ⟨E, inferInstance, { to_finiteDimensional := E.finiteDimensional }, E.isGalois,
    (σ.codRestrict E.1 fun x => le_sup_left.trans le ⟨x, rfl⟩).toAlgebra,
    (σ'.codRestrict E.1 fun x => le_sup_right.trans le ⟨x, rfl⟩).toAlgebra, algebraMap E Ω, rfl, rfl⟩

theorem natCast_eq_of_pow_eq {R : Type} [CommMonoid R] {ζ : R} {N i j : ℕ} [NeZero N] (h : IsPrimitiveRoot ζ N) (eq : ζ ^ i = ζ ^ j) :
    (i : ZMod N) = j := by
  rw [ZMod.natCast_eq_natCast_iff, h.eq_orderOf]
  exact (h.isOfFinOrder (NeZero.ne N)).pow_eq_pow_iff_modEq.1 eq

section Cyclotomic

variable {n M : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ F]

variable (F) in
theorem exists_root (dvd : M ∣ n) : ∃ ζ : 𝓞 F, IsPrimitiveRoot ζ M ∧ ∀ γ : Gal(F/ℚ), γ • ζ = ζ ^ (galEquivZMod n F γ).1.val := by
  have := (IsCyclotomicExtension.zeta_spec n ℚ F).toInteger_isPrimitiveRoot.pow (NeZero.pos n) (Nat.div_mul_cancel dvd).symm
  exact ⟨_, this, fun γ => galEquivZMod_smul_of_pow_eq n F γ ((this.pow_eq_one_iff_dvd n).2 dvd)⟩

theorem cast_eq_of_mem_cluster [NeZero M] (dvd : M ∣ n) (prime : ℓ.Prime) (coprime : ℓ.Coprime M) {𝔩 : HeightOneSpectrum (𝓞 F)}
    (above : 𝔩 ∈ primeSupport (ℓ : 𝓞 F)) {γ γ₀ : Gal(F/ℚ)} (mem : γ ∈ cluster 𝔩 γ₀) :
    ((galEquivZMod n F γ).1.val : ZMod M) = (galEquivZMod n F γ₀).1.val := by
  obtain ⟨ζ, root, acts⟩ := exists_root F dvd
  have : NeZero (M : 𝓞 F ⧸ 𝔩.asIdeal) := ⟨fun h => by
    have zero := Ideal.Quotient.eq_zero_iff_mem.2 ((over_iff 𝔩 prime.ne_zero).1 above)
    have := coprime.cast (R := 𝓞 F ⧸ 𝔩.asIdeal)
    rw [map_natCast] at zero
    rw [h, zero] at this
    exact not_isCoprime_zero_zero this⟩
  have := (root.isRoot_cyclotomic (NeZero.pos M)).map (f := Ideal.Quotient.mk 𝔩.asIdeal)
  rw [map_cyclotomic, isRoot_cyclotomic_iff] at this
  refine natCast_eq_of_pow_eq this ?_
  simp only [← map_pow, ← acts]
  exact congr($((mem_cluster 𝔩).1 mem) ζ).symm

theorem natCast_mem_pow_iff (prime : ℓ.Prime) {𝔏 : HeightOneSpectrum (𝓞 F₁)} (mem : 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁)) {k : ℕ} :
    (ℓ : 𝓞 F₁) ∈ 𝔏.asIdeal ^ k ↔ k ≤ 𝔏.asIdeal.ramificationIdx ℤ := by
  rw [← 𝔏.natCast_le_ord_algebraMap_iff (K := F₁) (Nat.cast_ne_zero.2 prime.ne_zero), map_natCast, (of_over prime mem).2, Nat.cast_le]

theorem liesOver_of_mem [Fact ℓ.Prime] {I : Ideal (𝓞 F₁)} [I.IsPrime] (mem : (ℓ : 𝓞 F₁) ∈ I) : I.LiesOver (.span {(ℓ : ℤ)}) :=
  ⟨(Int.ideal_span_isMaximal_of_prime ℓ).eq_of_le Ideal.IsPrime.ne_top' (by simpa [Ideal.span_le])⟩

variable [prime : Fact ℓ.Prime] {m : ℕ} (order : n = ℓ ^ (m + 1) * M) (coprime : ℓ.Coprime M) {𝔩 : HeightOneSpectrum (𝓞 F)}
include order coprime

theorem index_eq_totient (mem : 𝔩 ∈ primeSupport (ℓ : 𝓞 F)) : 𝔩.asIdeal.ramificationIdx ℤ = (ℓ ^ (m + 1)).totient := by
  have := liesOver_of_mem ((over_iff 𝔩 prime.1.ne_zero).1 mem)
  rw [Nat.totient_prime_pow_succ prime.1]
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq n F 𝔩.asIdeal order (prime.1.coprime_iff_not_dvd.1 coprime)

theorem ord_eq_one (mem : 𝔩 ∈ primeSupport (ℓ : 𝓞 F)) {ζ : 𝓞 F} (root : IsPrimitiveRoot ζ (ℓ ^ (m + 1))) (x : 𝓞 F) :
    𝔩.ord ((ζ - 1 + ℓ ^ 2 * x : 𝓞 F) : F) = 1 := by
  have above := (over_iff 𝔩 prime.1.ne_zero).1 mem
  have prod := eval_one_cyclotomic_prime_pow (R := 𝓞 F) (p := ℓ) m
  simp only [cyclotomic_eq_prod_X_sub_primitiveRoots root, eval_prod, eval_sub, eval_X, eval_C] at prod
  have dvd {a b : 𝓞 F} (ha : IsPrimitiveRoot a (ℓ ^ (m + 1))) (hb : IsPrimitiveRoot b (ℓ ^ (m + 1))) : a - 1 ∣ b - 1 := by
    obtain ⟨i, -, rfl⟩ := ha.eq_pow_of_pow_eq_one hb.1
    exact sub_one_dvd_pow_sub_one a i
  have small : (ℓ : 𝓞 F) ^ 2 * x ∈ 𝔩.asIdeal ^ 2 := Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow above 2)
  have once : ζ - 1 + ℓ ^ 2 * x ∈ 𝔩.asIdeal ^ 1 := by
    obtain ⟨a, ha, h⟩ := Ideal.IsPrime.prod_mem_iff.1 (prod.symm ▸ above)
    exact add_mem (by rw [pow_one]; exact Ideal.mem_of_dvd _ (dvd (isPrimitiveRoot_of_mem_primitiveRoots ha) root) (sub_mem_comm_iff.1 h))
      (Ideal.pow_le_pow_right one_le_two small)
  have twice : ζ - 1 + ℓ ^ 2 * x ∉ 𝔩.asIdeal ^ 2 := fun h => by
    have := Ideal.prod_mem_prod (s := primitiveRoots (ℓ ^ (m + 1)) (𝓞 F)) (I := fun _ => 𝔩.asIdeal ^ 2) (x := (1 - ·)) fun a ha =>
      sub_mem_comm_iff.1 (Ideal.mem_of_dvd _ (dvd root (isPrimitiveRoot_of_mem_primitiveRoots ha)) ((Ideal.add_mem_iff_left _ small).1 h))
    rw [prod, Finset.prod_const, root.card_primitiveRoots, ← pow_mul, natCast_mem_pow_iff prime.1 mem, index_eq_totient order coprime mem] at this
    linarith [Nat.totient_pos.2 (NeZero.pos (ℓ ^ (m + 1)))]
  have ne : ζ - 1 + ℓ ^ 2 * x ≠ 0 := fun h => twice (h ▸ zero_mem _)
  rw [← 𝔩.natCast_le_ord_algebraMap_iff (K := F) ne] at once twice
  exact le_antisymm (Int.le_of_lt_add_one (not_le.1 twice)) once

open Filter in
variable (F) in
theorem exists_cyclotomic_coordinate [NeZero M] : ∃ z ζ : 𝓞 F, IsCoordinate ℓ z ∧ IsPrimitiveRoot ζ (ℓ ^ (m + 1)) ∧
    (∀ γ : Gal(F/ℚ), γ • ζ = ζ ^ (galEquivZMod n F γ).1.val) ∧
    ∀ 𝔩 ∈ primeSupport (ℓ : 𝓞 F), ∀ γ₀, ∃ t, ∀ γ ∈ cluster 𝔩 γ₀, γ • z = γ • ζ + t := by
  obtain ⟨ζ, root, acts⟩ := exists_root F (Dvd.intro _ order.symm)
  obtain ⟨η, root', acts'⟩ := exists_root F (Dvd.intro_left _ order.symm)
  have smul (γ : Gal(F/ℚ)) (K : ℕ) : γ • (ζ - 1 + ℓ ^ 2 * (K * η)) = γ • ζ - 1 + ℓ ^ 2 * (K * γ • η) := by
    change MulSemiringAction.toRingHom _ _ γ _ = _
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_natCast]; rfl
  have apart (γ γ' : Gal(F/ℚ)) : ∀ᶠ K : ℕ in cofinite, γ • (ζ - 1 + ℓ ^ 2 * (K * η)) = γ' • (ζ - 1 + ℓ ^ 2 * (K * η)) → γ = γ' := by
    simp only [smul]
    by_cases tame : γ • η = γ' • η
    · refine .of_forall fun K wild => (galEquivZMod n F).injective (Units.ext (ZMod.val_injective _ ?_))
      rw [tame, add_left_inj, sub_left_inj, acts, acts] at wild
      rw [acts', acts'] at tame
      have := And.intro (natCast_eq_of_pow_eq root wild) (natCast_eq_of_pow_eq root' tame)
      simp only [ZMod.natCast_eq_natCast_iff, Nat.modEq_and_modEq_iff_modEq_mul (coprime.pow_left _), ← order] at this
      exact this.eq_of_lt_of_lt (ZMod.val_lt _) (ZMod.val_lt _)
    have inj : Function.Injective fun K : ℕ => (ℓ : 𝓞 F) ^ 2 * (K * (γ • η - γ' • η)) := fun a b h => by
      simpa [prime.1.ne_zero, sub_ne_zero.2 tame] using h
    exact (inj.tendsto_cofinite.eventually (eventually_cofinite_ne (γ' • ζ - γ • ζ))).mono fun K ne eq => (ne (by linear_combination eq)).elim
  obtain ⟨K, inj⟩ := (eventually_all.2 fun γ => eventually_all.2 (apart γ)).exists
  refine ⟨_, ζ, ⟨inj, fun 𝔩 mem γ => ?_⟩, root, acts, fun 𝔩 mem γ₀ => ⟨ℓ ^ 2 * (K * γ₀ • η) - 1, fun γ h => ?_⟩⟩
  · rw [smul]
    exact ord_eq_one order coprime mem (root.map_of_injective (f := MulSemiringAction.toRingHom _ _ γ) (MulAction.injective γ)) _
  · rw [smul, acts', acts', pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).1
      (cast_eq_of_mem_cluster (Dvd.intro_left _ order.symm) prime.1 coprime mem h)) root'.1]
    ring

end Cyclotomic

variable [IsGalois ℚ F] [IsGalois ℚ F₁] [Algebra F F₁] {𝔏 : HeightOneSpectrum (𝓞 F₁)} {g : Gal(F₁/ℚ)} {z : 𝓞 F} {γ γ₀ : Gal(F/ℚ)}

theorem restrict_mul_mem_cluster (hg : g ∈ 𝔏.asIdeal.inertia Gal(F₁/ℚ)) (mem : γ ∈ cluster (𝔏.under (𝓞 F)) γ₀) :
    restrictNormalHom F g * γ ∈ cluster (𝔏.under (𝓞 F)) γ₀ := by
  rw [mem_cluster_iff_inertia] at mem ⊢
  rw [mul_assoc]
  refine mul_mem (fun x => ?_) mem
  change algebraMap (𝓞 F) (𝓞 F₁) (_ - _) ∈ 𝔏.asIdeal
  rw [map_sub, ← Transfer.smul_algebraMap]
  exact hg _

theorem eq_restrict_mul (hz : IsCoordinate ℓ z) {γ γ' : cluster (𝔏.under (𝓞 F)) γ₀}
    (h : clusterPoints z 𝔏 γ₀ γ' = g • clusterPoints z 𝔏 γ₀ γ) : γ'.1 = restrictNormalHom F g * γ.1 :=
  hz.injective <| FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 F₁) <| by simpa only [clusterPoints, Transfer.smul_algebraMap, mul_smul] using h

theorem ord_prod {ι : Type} (s : Finset ι) {x : ι → F₁} (ne : ∀ i, x i ≠ 0) : 𝔏.ord (∏ i ∈ s, x i) = ∑ i ∈ s, 𝔏.ord (x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => rw [Finset.prod_cons, Finset.sum_cons, 𝔏.ord_mul (ne i) (Finset.prod_ne_zero_iff.2 fun i _ => ne i), ih]

theorem clusterPoints_order (prime : ℓ.Prime) (mem : 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁)) (hz : IsCoordinate ℓ z) (γ₀ : Gal(F/ℚ)) :
    (∀ γ, clusterPoints z 𝔏 γ₀ γ ∈ 𝔏.asIdeal) ∧ ∏ γ, clusterPoints z 𝔏 γ₀ γ ∉ 𝔏.asIdeal ^ (𝔏.asIdeal.ramificationIdx ℤ + 1) := by
  have ord := hz.ord _ (under_over F mem)
  have ne (γ : Gal(F/ℚ)) : γ • z ≠ 0 := fun h => by simpa [h] using ord γ
  refine ⟨fun γ => ?_, ?_⟩
  · have : γ.1 • z ∈ (𝔏.under (𝓞 F)).asIdeal ^ 1 := ((𝔏.under (𝓞 F)).natCast_le_ord_algebraMap_iff (K := F) (ne γ)).1 (ord γ).ge
    rwa [pow_one] at this
  have ne' (γ) : clusterPoints z 𝔏 γ₀ γ ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 F₁))).2 (ne γ)
  have each (γ) : 𝔏.ord (algebraMap (𝓞 F₁) F₁ (clusterPoints z 𝔏 γ₀ γ)) = 𝔏.asIdeal.ramificationIdx (𝓞 F) :=
    (𝔏.ord_algebraMap ((γ.1 • z : 𝓞 F) : F)).trans (by rw [ord, mul_one])
  have tower := 𝔏.ord_algebraMap (ℓ : F)
  rw [map_natCast, (of_over prime mem).2, (of_over prime (under_over F mem)).2] at tower
  rw [← 𝔏.natCast_le_ord_algebraMap_iff (K := F₁) (Finset.prod_ne_zero_iff.2 fun γ _ => ne' γ), map_prod,
    ord_prod _ fun γ => RingOfIntegers.coe_ne_zero_iff.2 (ne' γ)]
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_cluster, nsmul_eq_mul, Nat.cast_succ]
  linarith

section Embedding

open Kummer

variable [prime : Fact ℓ.Prime]

variable (𝔏) in
structure Induces (j : 𝓞 F₁ →+* PadicAlgClosureIntegers₄ ℓ) (d : PeriodRingTheory.GalK ℚ_[ℓ] → Gal(F₁/ℚ)) : Prop where
  injective : Function.Injective j
  isUnit : ∀ x, IsUnit (j x) ↔ x ∉ 𝔏.asIdeal
  smul : ∀ h x, h • j x = j (d h • x)

open scoped Pointwise in
theorem exists_induces {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Algebra F₁ Ω] (e : Ω →+* PadicAlgCl ℓ)
    (mem : 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁)) : ∃ (g : Gal(F₁/ℚ)) (j : _), Induces 𝔏 j fun h => g⁻¹ * restrictNormalHom F₁ (decomposition e h) * g := by
  let i : F₁ →+* AlgebraicClosure ℚ_[ℓ] := e.comp (algebraMap F₁ Ω)
  let j : 𝓞 F₁ →+* PadicAlgClosureIntegers₄ ℓ := (i.comp (algebraMap (𝓞 F₁) F₁)).codRestrict (integralClosure ℤ_[ℓ] _) fun x =>
    (map_isIntegral_int i x.isIntegral_coe).tower_top
  let 𝔓 := (IsLocalRing.maximalIdeal (PadicAlgClosureIntegers₄ ℓ)).comap j
  have := liesOver_of_mem ((over_iff 𝔏 prime.1.ne_zero).1 mem)
  have := liesOver_of_mem (ℓ := ℓ) (I := 𝔓) (by rw [Ideal.mem_comap, map_natCast]; exact not_isUnit_natCast_padicAlgClIntegers)
  obtain ⟨g, eq⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (.span {(ℓ : ℤ)}) 𝔏.asIdeal 𝔓 Gal(F₁/ℚ)
  refine ⟨g, j.comp (MulSemiringAction.toRingHom _ _ g), fun x y h => MulAction.injective g (RingOfIntegers.ext (i.injective congr($(h).1))),
    fun x => ?_, fun h x => Subtype.ext ?_⟩
  · rw [← Ideal.smul_mem_pointwise_smul_iff (a := g), eq]
    exact not_not.symm
  · simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, mul_smul, smul_inv_smul]
    exact (decomposition_apply e h _).symm.trans (congrArg e (AlgEquiv.restrictNormal_commutes _ F₁ _).symm)

variable {j : 𝓞 F₁ →+* PadicAlgClosureIntegers₄ ℓ} {d : PeriodRingTheory.GalK ℚ_[ℓ] → Gal(F₁/ℚ)} (H : Induces 𝔏 j d)
include H

theorem Induces.dvd {x y : 𝓞 F₁} {e : ℕ} (hx : x ∉ 𝔏.asIdeal ^ (e + 1)) (hy : y ∈ 𝔏.asIdeal ^ e) : j x ∣ j y := by
  classical
  obtain ⟨k, Q, top, eq⟩ : ∃ k Q, 𝔏.asIdeal ⊔ Q = ⊤ ∧ Ideal.span {x} = 𝔏.asIdeal ^ k * Q :=
    ⟨_, Ideal.eq_prime_pow_mul_coprime (Ideal.span_singleton_eq_bot.not.2 fun h : x = 0 => hx (h ▸ zero_mem _)) 𝔏.asIdeal⟩
  have le : k ≤ e := not_lt.1 fun lt => hx (Ideal.pow_le_pow_right lt (Ideal.mul_le_inf (eq ▸ Ideal.mem_span_singleton_self x)).1)
  obtain ⟨s, hs, unit⟩ := SetLike.not_le_iff_exists.1 fun h : Q ≤ 𝔏.asIdeal => 𝔏.isPrime.ne_top ((sup_eq_left.2 h).symm.trans top)
  rw [← ((H.isUnit s).2 unit).dvd_mul_right, ← map_mul]
  exact _root_.map_dvd j (Ideal.mem_span_singleton.1 (eq ▸ Ideal.mul_mem_mul (Ideal.pow_le_pow_right le hy) hs))

theorem Induces.isEisenstein (mem : 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁)) (hz : IsCoordinate ℓ z) (γ₀ : Gal(F/ℚ)) (γ) :
    IsEisenstein (∏ g, (X - C (j (clusterPoints z 𝔏 γ₀ g)))) (j (clusterPoints z 𝔏 γ₀ γ)) := by
  obtain ⟨small, order⟩ := clusterPoints_order prime.1 mem hz γ₀
  refine ⟨fun h inertia i => ?_, ?_, fun h => (H.isUnit _).1 h (small γ), ?_⟩
  · have hd : d h ∈ 𝔏.asIdeal.inertia Gal(F₁/ℚ) := fun x => by
      have := PeriodRingTheory.mem_inertia.1 inertia (j x)
      rwa [H.smul, ← map_sub, H.isUnit, not_not] at this
    refine (coeff_map (MulSemiringAction.toRingHom _ _ h) i).symm.trans (congrArg (coeff · i) ?_)
    rw [Polynomial.map_prod]
    refine Fintype.prod_bijective (ι := cluster (𝔏.under (𝓞 F)) γ₀) (κ := cluster (𝔏.under (𝓞 F)) γ₀) (fun γ => ⟨_, restrict_mul_mem_cluster hd γ.2⟩)
      (Finite.injective_iff_bijective.1 fun a b e => Subtype.ext (mul_left_cancel (Subtype.mk.inj e))) _ _ fun γ => ?_
    simp only [Polynomial.map_sub, map_X, map_C, MulSemiringAction.toRingHom_apply, H.smul, clusterPoints, Transfer.smul_algebraMap, mul_smul]
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ γ) (by simp)
  · have := H.dvd order ((natCast_mem_pow_iff prime.1 mem).2 le_rfl)
    rw [map_prod, map_natCast] at this
    rw [coeff_zero_prod]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun γ _ => by simp).trans this

end Embedding

open Matrix in
theorem sum_eq_zero_of_formula [Fact ℓ.Prime] {m β ι A : Type} [Fintype m] [Fintype β] [Fintype ι] [AddCommGroup A] {a n l : ℕ}
    {T : β → Matrix m m ℤ_[ℓ]} {C : ι → Matrix m m ℤ_[ℓ]} {κ : ι → β → ℤ_[ℓ]} (formula : ∀ b, (ℓ : ℤ_[ℓ]) ^ a • T b = ∑ i, κ i b • C i)
    (le : a + n ≤ l) {r : β → ℤ} (zero : ∀ i, ∑ b, r b * (κ i b).toZModPow l = 0) (f : (m → ℤ_[ℓ]) →+ A) (kills : ∀ v : A, ℓ ^ n • v = 0)
    (v : m → ℤ_[ℓ]) : ∑ b, r b • f (T b *ᵥ v) = 0 := by
  have this (i : ι) : (ℓ : ℤ_[ℓ]) ^ (a + n) ∣ ∑ b, r b * κ i b := (pow_dvd_pow _ le).trans <| by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; simpa using zero i
  choose q hq using this
  have : ∑ b, r b • T b = ℓ ^ n • ∑ i, q i • C i := by
    ext p p'
    refine mul_left_cancel₀ (pow_ne_zero a (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)) ?_
    have formula (b) := congr($(formula b) p p')
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at formula ⊢
    simp only [zsmul_eq_mul, nsmul_eq_mul, Finset.mul_sum, mul_left_comm _ (r _ : ℤ_[ℓ]), formula]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hq, pow_add, Nat.cast_pow]
  simp only [← map_zsmul, ← map_sum, ← smul_mulVec, ← sum_mulVec, this]
  rw [smul_mulVec, map_nsmul, kills]

end FontaineMazurTheory.DeRham.Loss
