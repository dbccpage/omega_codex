import Gln.Reciprocity.FontaineMazur.EllipticCurves.Defs
import Gln.Reciprocity.FontaineMazur.EllipticCurves.FiniteField.HasseBound
import Gln.AbelianVarieties.EllipticCurves.UnramifiedBaseChange

open WeierstrassCurve NumberField IsDedekindDomain IsLocalRing Matrix Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

namespace Factors

section Local

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

theorem isMinimal_of_isUnit (h : IsUnit V.Δ) : (V.baseChange K).IsMinimal R := by
  have integral : (V.baseChange K).IsIntegral R := ⟨V, rfl⟩
  refine ⟨by simpa, fun γ _ _ => Subtype.coe_le_coe.1 ((valuation_Δ_aux R _).2.trans (Eq.ge ?_))⟩
  simp only [one_smul, valuation_Δ_aux_eq_of_isIntegral]
  rw [baseChange, map_Δ]
  exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 (not_not.2 h)

theorem not_depth {π : R} (hπ : Irreducible π) [(V.baseChange K).IsElliptic] (h : (V.baseChange K).IsMinimal R) : ¬Depth π V 12 := by
  have eq : (V.baseChange K).integralModel R = V :=
    WeierstrassCurve.map_injective (IsFractionRing.injective R K) (baseChange_integralModel_eq R (V.baseChange K))
  exact eq ▸ not_depth_of_isMinimal hπ (V.baseChange K)

theorem localPolynomial_of_isMinimal [Finite (ResidueField R)] {W : WeierstrassCurve K} [W.IsElliptic] {γ : VariableChange K}
    (eq : γ • W = V.baseChange K) (h : (V.baseChange K).IsMinimal R) : W.localPolynomial R = lpoly (V.map (residue R)) := by
  have : (V.baseChange K).IsElliptic := eq ▸ inferInstance
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨δ, same⟩ := exists_smul_of_not_depth hπ (not_depth hπ h) (not_depth_of_isMinimal hπ (W.minimal R))
    (γ := (W.exists_isMinimal R).choose * γ⁻¹) (by rw [baseChange_integralModel_eq, ← eq, mul_smul, inv_smul_smul, WeierstrassCurve.minimal])
  rw [localPolynomial_eq, reduction, ← same, ← map_variableChange, lpoly_smul]

end Local

variable {K : Type} [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K))

theorem exists_residueEquiv {O : Type} [CommRing O] [IsLocalRing O] (f : 𝓞 K →+* O) (small : ∀ a ∈ 𝔭.asIdeal, f a ∈ maximalIdeal O)
    (dense : ∀ x, ∃ a, f a - x ∈ maximalIdeal O) : ∃ e : 𝓞 K ⧸ 𝔭.asIdeal ≃+* ResidueField O, ∀ a, e (Ideal.Quotient.mk _ a) = residue O (f a) := by
  have ker : 𝔭.asIdeal = RingHom.ker ((residue O).comp f) :=
    𝔭.isMaximal.eq_of_le (RingHom.ker_ne_top _) fun a h => (residue_eq_zero_iff _).2 (small a h)
  have onto : Function.Surjective ((residue O).comp f) := residue_surjective.forall.2 fun x => (dense x).imp fun _ => Ideal.Quotient.eq.2
  exact ⟨(Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective onto), fun _ => rfl⟩

noncomputable def toLocal : 𝓞 K →+* (𝔭.valuation K).integer := (algebraMap _ K).codRestrict _ 𝔭.valuation_le_one

theorem exists_localEquiv : ∃ e : 𝓞 K ⧸ 𝔭.asIdeal ≃+* ResidueField (𝔭.valuation K).integer,
    ∀ a, e (Ideal.Quotient.mk _ a) = residue _ (toLocal 𝔭 a) :=
  exists_residueEquiv 𝔭 _ (fun a h => Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 ((𝔭.valuation_lt_one_iff_mem a).2 h))
    fun x => (𝔭.exists_valuation_sub_lt_of_integer x.2 1).imp fun _ h => Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 h

theorem residue_toLocal_eq_zero (a : 𝓞 K) : residue _ (toLocal 𝔭 a) = 0 ↔ a ∈ 𝔭.asIdeal :=
  (residue_eq_zero_iff _).trans (Valuation.Integer.not_isUnit_iff_valuation_lt_one.trans (𝔭.valuation_lt_one_iff_mem a))

variable {𝔭} {W : WeierstrassCurve K} {k : Type} [Field k] {U : WeierstrassCurve k}

theorem traceAt_eq (card : Nat.card k = Ideal.absNorm 𝔭.asIdeal) (eq : factor W 𝔭 = lpoly U) (smooth : U.Δ ≠ 0) :
    traceAt W 𝔭 = Ideal.absNorm 𝔭.asIdeal + 1 - Nat.card U.toAffine.Point := by
  rw [traceAt, eq, lpoly, if_neg smooth, card, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul]
  simp [coeff_one]

theorem isGood_iff (card : Nat.card k = Ideal.absNorm 𝔭.asIdeal) (eq : factor W 𝔭 = lpoly U) : IsGood W 𝔭 ↔ U.Δ ≠ 0 := by
  refine ⟨fun h zero => ?_, fun smooth => by rw [IsGood, traceAt_eq card eq smooth, eq, lpoly, if_neg smooth, card]⟩
  have top := congrArg (coeff · 2) (h.symm.trans eq)
  simp only [lpoly, if_pos zero, coeff_add, coeff_sub, coeff_C_mul] at top
  exact (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭).ne_bot (by simpa [coeff_X] using top)

end Factors

open Factors

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (𝔭 : HeightOneSpectrum (𝓞 K))

instance instFiniteResidueFieldSubtypeMemSubringIntegerWithZeroMultiplicativeIntValuationRingOfIntegers : Finite (ResidueField (𝔭.valuation K).integer) := (localPolynomial_adicCompletion 𝔭).1

theorem card_residueField : Nat.card (ResidueField (𝔭.valuation K).integer) = Ideal.absNorm 𝔭.asIdeal :=
  let ⟨e, _⟩ := exists_localEquiv 𝔭
  Nat.card_congr e.symm.toEquiv

theorem card_residueField_completion : Nat.card (ResidueField (𝔭.adicCompletionIntegers K)) = Ideal.absNorm 𝔭.asIdeal := by
  have value (z : K) : Valued.v (algebraMap K (𝔭.adicCompletion K) z) = 𝔭.valuation K z := 𝔭.valuedAdicCompletion_eq_valuation' z
  have mem (x : 𝔭.adicCompletionIntegers K) : x ∈ maximalIdeal _ ↔ Valued.v x.1 < 1 := Valuation.mem_maximalIdeal_iff _ _
  refine (exists_residueEquiv 𝔭 (algebraMap _ (𝔭.adicCompletionIntegers K)) (fun a h => (mem _).2 ?_) fun x => ?_).elim
    fun e _ => Nat.card_congr e.symm.toEquiv
  · exact (value a).trans_lt ((𝔭.valuation_lt_one_iff_mem a).2 h)
  obtain ⟨z, near⟩ := (𝔭.denseRange_algebraMap K).exists_dist_lt x.1 one_pos
  rw [dist_eq_norm', Valued.toNormedField.norm_lt_one_iff] at near
  have le := Valued.v.map_add_le near.le x.2
  rw [sub_add_cancel, value] at le
  obtain ⟨a, close⟩ := 𝔭.exists_valuation_sub_lt_of_integer le 1
  rw [← value, _root_.map_sub] at close
  exact ⟨a, (mem _).2 ((congrArg _ (sub_add_sub_cancel ..)).symm.trans_lt (Valued.v.map_add_lt close near))⟩

theorem natCast_residue_eq_zero (n : ℕ) : (n : ResidueField (𝔭.valuation K).integer) = 0 ↔ (n : 𝓞 K) ∈ 𝔭.asIdeal := by
  rw [← residue_toLocal_eq_zero, _root_.map_natCast, _root_.map_natCast]

variable {W 𝔭} in
theorem Factors.of_isMinimal {V : WeierstrassCurve (𝔭.valuation K).integer} {γ : VariableChange K} (eq : γ • W = V.baseChange K)
    (h : (V.baseChange K).IsMinimal (𝔭.valuation K).integer) : factor W 𝔭 = lpoly (V.map (residue _)) ∧ (IsGood W 𝔭 ↔ IsUnit V.Δ) := by
  have same : factor W 𝔭 = _ := ((localPolynomial_adicCompletion 𝔭).2 W).trans (localPolynomial_of_isMinimal eq h)
  exact ⟨same, by rw [isGood_iff (card_residueField 𝔭) same, map_Δ, residue_ne_zero_iff_isUnit]⟩

theorem exists_model : ∃ (V : WeierstrassCurve (𝔭.valuation K).integer) (γ : VariableChange K), γ • W = V.baseChange K ∧
    (V.baseChange K).IsMinimal (𝔭.valuation K).integer ∧ factor W 𝔭 = lpoly (V.map (residue _)) ∧ (IsGood W 𝔭 ↔ IsUnit V.Δ) := by
  obtain ⟨γ, h⟩ := W.exists_isMinimal (𝔭.valuation K).integer
  obtain ⟨V, eq⟩ : (γ • W).IsIntegral (𝔭.valuation K).integer := inferInstance
  exact ⟨V, γ, eq, eq ▸ h, of_isMinimal eq (eq ▸ h)⟩

theorem factor_cases : IsGood W 𝔭 ∨ factor W 𝔭 = 1 - X ∨ factor W 𝔭 = 1 + X ∨ factor W 𝔭 = 1 := by
  obtain ⟨V, -, -, -, eq, -⟩ := exists_model W 𝔭
  rw [isGood_iff (card_residueField 𝔭) eq, ← imp_iff_not_or]
  intro zero
  rw [eq, lpoly_of_Δ_eq_zero zero]
  split_ifs <;> simp

theorem traceAt_sq_le : traceAt W 𝔭 ^ 2 ≤ 4 * Ideal.absNorm 𝔭.asIdeal := by
  rcases factor_cases W 𝔭 with h | h
  · obtain ⟨V, -, -, -, eq, -⟩ := exists_model W 𝔭
    rw [isGood_iff (card_residueField 𝔭) eq] at h
    have : (V.map (residue _)).IsElliptic := ⟨h.isUnit⟩
    rw [traceAt_eq (card_residueField 𝔭) eq h, ← card_residueField]
    exact hasse _
  have := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have small : traceAt W 𝔭 ^ 2 ≤ 1 := by rcases h with h | h | h <;> simp [traceAt, h, coeff_one]
  omega

variable {𝔭} in
theorem isGood_of_notMem {V : WeierstrassCurve (𝓞 K)} (h : V.Δ ∉ 𝔭.asIdeal) : IsGood (V.baseChange K) 𝔭 ∧
    traceAt (V.baseChange K) 𝔭 = Ideal.absNorm 𝔭.asIdeal + 1 - Nat.card (V.map (Ideal.Quotient.mk 𝔭.asIdeal)).toAffine.Point := by
  have unit : IsUnit (V.map (toLocal 𝔭)).Δ := by rwa [map_Δ, ← residue_ne_zero_iff_isUnit, Ne, residue_toLocal_eq_zero]
  have : (V.baseChange K).IsElliptic := (isElliptic_of_ne (K := K) unit.ne_zero :)
  obtain ⟨eq, iff⟩ := of_isMinimal (V := V.map (toLocal 𝔭)) (one_smul _ (V.baseChange K)) (isMinimal_of_isUnit unit)
  obtain ⟨e, he⟩ := exists_localEquiv 𝔭
  let := Ideal.Quotient.field 𝔭.asIdeal
  refine ⟨iff.2 unit, traceAt_eq (k := 𝓞 K ⧸ 𝔭.asIdeal) rfl (eq.trans (.trans (congrArg _ ?_) (lpoly_map _ e))) ?_⟩
  · ext <;> exact (he _).symm
  · rwa [map_Δ, Ne, Ideal.Quotient.eq_zero_iff_mem]

theorem eventually_isGood : ∀ᶠ 𝔭 in Filter.cofinite, IsGood W 𝔭 := by
  have most (z : K) : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 K) in Filter.cofinite, z ∈ (𝔭.valuation K).integer :=
    (HeightOneSpectrum.Support.finite (𝓞 K) z).eventually_cofinite_notMem.mono fun _ h => (Valuation.mem_integer_iff _ _).2 (not_lt.1 h)
  filter_upwards [most W.a₁, most W.a₂, most W.a₃, most W.a₄, most W.a₆, most W.Δ⁻¹] with 𝔭 h₁ h₂ h₃ h₄ h₆ inverse
  obtain ⟨V, rfl⟩ : ∃ V : WeierstrassCurve (𝔭.valuation K).integer, W = V.baseChange K := ⟨⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩, rfl⟩
  have unit : IsUnit V.Δ := .of_mul_eq_one ⟨_, inverse⟩
    (Subtype.ext ((mul_inv_eq_one₀ (V.baseChange K).isUnit_Δ.ne_zero).2 (V.map_Δ (algebraMap _ K)).symm))
  exact (of_isMinimal (one_smul _ _) (isMinimal_of_isUnit unit)).2.2 unit

end FontaineMazurTheory.Elliptic
