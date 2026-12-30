import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveEquivalences
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.SemilinearMaps
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.PassageToFibre
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ChainMapsAndCones
section

open MvPowerSeries

noncomputable section
namespace Classicality
namespace TwoVariableRegularQuotients
section
variable {O : Type} [CommRing O]

theorem wr {R : Type} [CommRing R] (rs : List R)
    (h : ∀ i (hi : i < rs.length), ∀ y, rs[i] * y ∈ Ideal.ofList (rs.take i) → y ∈ Ideal.ofList (rs.take i)) :
    RingTheory.Sequence.IsWeaklyRegular R rs :=
  ⟨fun i hi => (IntegerRingPowerSeriesRegularity.regR _ _).2 (h i hi)⟩

theorem wrQ {R : Type} [CommRing R] (J : Ideal R) (rs : List R)
    (h : ∀ i (hi : i < rs.length), ∀ y, rs[i] * y ∈ Ideal.ofList (rs.take i) ⊔ J → y ∈ Ideal.ofList (rs.take i) ⊔ J) :
    RingTheory.Sequence.IsWeaklyRegular (R ⧸ J) rs :=
  ⟨fun i hi => (IntegerRingPowerSeriesRegularity.isSMulRegular_quotient_quotient_iff J _ _).2 (h i hi)⟩

theorem isWeaklyRegular_singleton_of_ne_zero {R : Type} [CommRing R] [NoZeroDivisors R] {x : R} (hx : x ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular R [x] := by
  refine wr _ fun i hi y hy => ?_
  obtain rfl : i = 0 := by simpa using hi
  simp only [List.take_zero, Ideal.ofList_nil, List.getElem_cons_zero, Ideal.mem_bot] at hy ⊢
  exact (mul_eq_zero.1 hy).resolve_left hx

theorem X_zero_sub_C_ne_zero [Nontrivial O] (c : O) : (X 0 - C c : MvPowerSeries (Fin 2) O) ≠ 0 := fun h => by
  have := congrArg (coeff (Finsupp.single (0 : Fin 2) 1)) h
  rw [map_sub, coeff_X, coeff_C, if_pos rfl, if_neg (by simp), map_zero, sub_zero] at this
  exact one_ne_zero this

theorem Xne [Nontrivial O] (i : Fin 2) : (X i : MvPowerSeries (Fin 2) O) ≠ 0 := fun h => by
  have := congrArg (coeff (Finsupp.single i 1)) h
  rw [coeff_X, if_pos rfl, map_zero] at this
  exact one_ne_zero this

variable [IsDomain O] [IsLocalRing O]

theorem regSeq3 {ϖ : O} (hϖ : ϖ ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin 2) O)
      ([X 0, X 1, C ϖ] : List (MvPowerSeries (Fin 2) O)) := by
  refine wr _ fun i hi y hy => ?_
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · simp only [List.take_zero, Ideal.ofList_nil, List.getElem_cons_zero, Ideal.mem_bot] at hy ⊢
    exact (mul_eq_zero.1 hy).resolve_left (Xne _)
  · simp at hy ⊢
    have := TwoVariableRenaming.mem_sup_span_of_X_one_mul_mem_of_exists (X 0) 0 TwoVariableRenaming.exists_renaming_C_eq_X_zero ⟨0, by simp⟩ y (by simpa using hy)
    simpa using this
  · simp at hy ⊢
    rw [TwoVariableRenaming.mem_span_X_sup_span_X_iff_constantCoeff_eq_zero] at hy ⊢
    rw [map_mul, constantCoeff_C] at hy
    exact (mul_eq_zero.1 hy).resolve_left hϖ

theorem Cne {ϖ : O} (hϖ : ϖ ≠ 0) : (C ϖ : MvPowerSeries (Fin 2) O) ≠ 0 := fun h =>
  hϖ (by simpa using congrArg constantCoeff h)

theorem regSeq2 {ϖ c : O} (hϖ : ϖ ≠ 0) (hc : ϖ ∣ c) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin 2) O)
      ([X 0 - C c, C ϖ] : List (MvPowerSeries (Fin 2) O)) := by
  refine wr _ fun i hi y hy => ?_
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · simp only [List.take_zero, Ideal.ofList_nil, List.getElem_cons_zero, Ideal.mem_bot] at hy ⊢
    exact (mul_eq_zero.1 hy).resolve_left (X_zero_sub_C_ne_zero c)
  · simp at hy ⊢
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hy
    have hd : ∀ m, ϖ ∣ coeff m z := fun m => by
      have h1 := congrArg (coeff (m + Finsupp.single 0 1)) hz
      rw [show z * (X 0 - C c) = X 0 * z - C c * z by ring, map_sub, IntegerRingPowerSeriesRegularity.coeffX, coeff_C_mul, coeff_C_mul] at h1
      have h2 : coeff m z = ϖ * coeff (m + Finsupp.single 0 1) y + c * coeff (m + Finsupp.single 0 1) z := by
        linear_combination h1
      rw [h2]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hc _)
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 (IntegerRingPowerSeriesRegularity.divC hd)
    have h3 : C ϖ * (w * (X 0 - C c)) = C ϖ * y := by rw [← hz]; ring
    rw [← mul_left_cancel₀ (Cne hϖ) h3]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem isWeaklyRegular_X_zero_X_one_quotient_C (a : O) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin 2) O ⧸ Ideal.span {(C a : MvPowerSeries (Fin 2) O)})
      ([X 0, X 1] : List (MvPowerSeries (Fin 2) O)) := by
  refine wrQ _ _ fun i hi y hy => ?_
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · simp at hy ⊢
    exact TwoVariableRenaming.mem_span_C_of_X_zero_mul_mem a y hy
  · simp at hy ⊢
    exact TwoVariableRenaming.mem_sup_span_of_X_one_mul_mem_of_exists _ _ TwoVariableRenaming.exists_renaming_C_eq_X_zero (TwoVariableRenaming.isC a) y hy

theorem isWeaklyRegular_X_one_quotient_X_zero_sub_C_sup_C (a c : O) :
    RingTheory.Sequence.IsWeaklyRegular
      (MvPowerSeries (Fin 2) O ⧸ (Ideal.span {(X 0 - C c : MvPowerSeries (Fin 2) O)} ⊔ Ideal.span {C a}))
      ([X 1] : List (MvPowerSeries (Fin 2) O)) := by
  refine wrQ _ _ fun i hi y hy => ?_
  obtain rfl : i = 0 := by simpa using hi
  simp at hy ⊢
  exact TwoVariableRenaming.mem_sup_span_of_X_one_mul_mem_of_exists _ _ (TwoVariableRenaming.exists_phi_C_eq_X_sub_C c) (TwoVariableRenaming.isC a) y hy
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
section
variable {R : Type} [CommRing R]

theorem supPow (A B : Ideal R) (r : ℕ) : (A ⊔ B) ^ r ≤ A ⊔ B ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc (A ⊔ B) ^ (r + 1) = (A ⊔ B) ^ r * (A ⊔ B) := by rw [pow_succ]
    _ ≤ (A ⊔ B ^ r) * (A ⊔ B) := Ideal.mul_mono_left ih
    _ ≤ A ⊔ B ^ (r + 1) := by
      rw [Ideal.sup_mul, Ideal.mul_sup (B ^ r) A B, pow_succ]
      apply sup_le
      · exact le_sup_of_le_left (Ideal.mul_le_left (I := A) (J := A ⊔ B))
      · apply sup_le
        · exact le_sup_of_le_left (Ideal.mul_le_right (I := B ^ r) (J := A))
        · exact le_sup_right
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem maxLe (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) [IsLocalRing (PS E 2)] {c : OE E}
    (hc : ϖ ∣ c) : maximalIdeal (PS E 2) ≤
      (Ideal.span {(X 0 - C c : PS E 2)} ⊔ Ideal.span {X 1}) ⊔ Ideal.span {C ϖ} := by
  obtain ⟨e, rfl⟩ := hc
  have hX : Ideal.span {(X 0 : PS E 2)} ⊔ Ideal.span {X 1} ≤
      (Ideal.span {(X 0 - C (ϖ * e) : PS E 2)} ⊔ Ideal.span {X 1}) ⊔ Ideal.span {C ϖ} := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) ((Ideal.span_singleton_le_iff_mem _).2
      (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    have key : (X 0 - C (ϖ * e) : PS E 2) + C e * C ϖ ∈
        (Ideal.span {(X 0 - C (ϖ * e) : PS E 2)} ⊔ Ideal.span {X 1}) ⊔ Ideal.span {C ϖ} :=
      add_mem (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    convert key using 1
    rw [map_mul]
    ring
  intro f hf
  have h1 := hX (TwoVariableRenaming.xx_le_span_X_sup_span_X (LocalLiftingRing.A.sub_constantCoeff_mem_variableIdeal f))
  obtain ⟨d, hd⟩ := IntegerRingPowerSeriesRegularity.dvd_of_max fd hϖ (LocalLiftingRing.A.mem_max.1 hf)
  rw [show f = (f - C (constantCoeff f)) + C d * C ϖ by rw [← map_mul, mul_comm d, ← hd]; ring]
  exact add_mem h1 (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))

theorem finite_quotient_twoVar_of_X_sub_C_mem (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) [IsLocalRing (PS E 2)] {c : OE E}
    (hc : ϖ ∣ c) (r : ℕ) (K : Ideal (PS E 2)) (h0 : X 0 - C c ∈ K) (h1 : X 1 ∈ K) (h2 : C (ϖ ^ r) ∈ K) :
    Finite (PS E 2 ⧸ K) := by
  have hle : maximalIdeal (PS E 2) ^ r ≤ K := by
    refine le_trans (Ideal.pow_right_mono (maxLe fd hϖ hc) r) (le_trans (supPow _ _ r) ?_)
    rw [Ideal.span_singleton_pow, ← map_pow]
    exact sup_le (sup_le ((Ideal.span_singleton_le_iff_mem _).2 h0) ((Ideal.span_singleton_le_iff_mem _).2 h1))
      ((Ideal.span_singleton_le_iff_mem _).2 h2)
  have : Finite (PS E 2 ⧸ maximalIdeal (PS E 2) ^ r) := PolarisedDeformation.ca2.fin_pow fd (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 2)) r
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective (S := maximalIdeal (PS E 2) ^ r) hle)
end
end TwoVariableRegularQuotients
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace Classicality

theorem uFacts_holds : TwoVariableRingFacts.UFacts := by
  intro l _ E ϖ _ fd hϖ
  have := noethO fd
  have hne : ϖ ≠ 0 := hϖ.ne_zero
  have hpm := IntegerRingPowerSeriesRegularity.irreducible_mem_maximalIdeal hϖ
  have hl := IntegerRingPowerSeriesRegularity.lmax (E := E)
  have hlk : ∀ k, (l : PS E 2) ^ k = C ((l : OE E) ^ k) := fun k => by rw [map_pow, map_natCast]
  have hdk : ∀ k, 0 < k → ϖ ∣ (l : OE E) ^ k := fun k hk => dvd_pow (IntegerRingPowerSeriesRegularity.irreducible_dvd_prime fd hϖ) hk.ne'
  refine ⟨inferInstance, IntegerRingPowerSeriesRegularity.isAdicComplete_powerSeries fd 2, inferInstance, IntegerRingPowerSeriesRegularity.isDiscreteValuationRing_integers₃ fd, complO' fd, IntegerRingPowerSeriesRegularity.exists_prime_eq_uniformizer_pow_mul_unit fd hϖ,
    fun o => by simp [MvPowerSeries.algebraMap_apply], IntegerRingPowerSeriesRegularity.C_mem_maximalIdeal_iff.2 hpm, LocalLiftingRing.A.mem_max.2 (by simp),
    LocalLiftingRing.A.mem_max.2 (by simp), fun k hk => LocalLiftingRing.A.mem_max.2 ?_, isUnit_iff_constantCoeff.2 (by simp),
    isUnit_iff_constantCoeff.2 (by simp), ⟨inferInstance, IntegerRingPowerSeriesRegularity.isAdicComplete_powerSeries fd 2, IntegerRingPowerSeriesRegularity.finRes fd 2, IntegerRingPowerSeriesRegularity.C_mem_maximalIdeal_iff.2 hpm,
      mem_nonZeroDivisors_of_ne_zero (TwoVariableRegularQuotients.Cne hne)⟩, TwoVariableRegularQuotients.isWeaklyRegular_singleton_of_ne_zero (TwoVariableRegularQuotients.Cne hne), TwoVariableRegularQuotients.regSeq3 hne,
    fun k hk => ?_, fun k => ?_, TwoVariableRegularQuotients.isWeaklyRegular_singleton_of_ne_zero (TwoVariableRegularQuotients.Xne 0), fun r => ⟨?_, ?_⟩, fun r => ⟨⟨fun i hi => by simp at hi⟩, ?_⟩,
    fun k hk r => ⟨?_, ?_⟩, fun f hf => ⟨TwoVariableRenaming.fC f hf ϖ, TwoVariableRenaming.phi (OE E), _, TwoVariableRenaming.fac f hf, TwoVariableRenaming.phi_X,
      TwoVariableRenaming.twoVariableRenaming_C_X⟩⟩
  · rw [hlk, map_sub, constantCoeff_X, constantCoeff_C, zero_sub]
    exact neg_mem (Ideal.pow_mem_of_mem _ hl k hk)
  · rw [hlk]
    exact TwoVariableRegularQuotients.regSeq2 hne (hdk k hk)
  · rw [hlk]
    exact TwoVariableRegularQuotients.isWeaklyRegular_singleton_of_ne_zero (TwoVariableRegularQuotients.X_zero_sub_C_ne_zero _)
  · rw [show Ideal.ofList ([] : List (PS E 2)) ⊔ Ideal.span {(C ϖ) ^ r} = Ideal.span {C (ϖ ^ r)} by simp [map_pow]]
    exact TwoVariableRegularQuotients.isWeaklyRegular_X_zero_X_one_quotient_C _
  · refine TwoVariableRegularQuotients.finite_quotient_twoVar_of_X_sub_C_mem fd hϖ (dvd_zero ϖ) r _ ?_ ?_ ?_
    · rw [map_zero, sub_zero]
      exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
    · exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
    · exact Ideal.mem_sup_left (Ideal.mem_sup_right (by rw [map_pow]; exact Ideal.mem_span_singleton_self _))
  · refine TwoVariableRegularQuotients.finite_quotient_twoVar_of_X_sub_C_mem fd hϖ (dvd_zero ϖ) r _ ?_ ?_ ?_
    · rw [map_zero, sub_zero]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    · exact Ideal.mem_sup_left (Ideal.mem_sup_right (by rw [map_pow]; exact Ideal.mem_span_singleton_self _))
  · rw [show Ideal.ofList ([X 0 - (l : PS E 2) ^ k] : List (PS E 2)) ⊔ Ideal.span {(C ϖ) ^ r} =
      Ideal.span {X 0 - C ((l : OE E) ^ k)} ⊔ Ideal.span {C (ϖ ^ r)} by
        rw [hlk, Ideal.ofList_singleton, map_pow, map_pow]]
    exact TwoVariableRegularQuotients.isWeaklyRegular_X_one_quotient_X_zero_sub_C_sup_C _ _
  · refine TwoVariableRegularQuotients.finite_quotient_twoVar_of_X_sub_C_mem fd hϖ (hdk k hk) r _ ?_ ?_ ?_
    · rw [← hlk]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    · exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
    · exact Ideal.mem_sup_left (Ideal.mem_sup_right (by rw [map_pow]; exact Ideal.mem_span_singleton_self _))

end Classicality

end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace LocalVanishingOccurrence

theorem localLength_eq_zero_iff_zeroAt {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (z : Ideal T) [z.IsPrime] :
    lgP z N = 0 ↔ ZeroAt z N := by
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  exact ⟨fun h x => let ⟨r, hr, hx⟩ := h x; ⟨r, hr, hx⟩, fun h x => let ⟨r, hr, hx⟩ := h x; ⟨r, hr, hx⟩⟩

theorem zeroAt_equiv {T N N' : Type} [CommRing T] [AddCommGroup N] [Module T N] [AddCommMonoid N'] [Module T N']
    (z : Ideal T) (f : N ≃ₗ[T] N') : ZeroAt z N ↔ ∀ y : N', ∃ b ∉ z, b • y = 0 := by
  constructor
  · intro h y
    obtain ⟨b, hb, hx⟩ := h (f.symm y)
    exact ⟨b, hb, by rw [← f.apply_symm_apply y, ← map_smul, hx, map_zero]⟩
  · intro h x
    obtain ⟨b, hb, hx⟩ := h (f x)
    exact ⟨b, hb, f.injective (by rw [map_smul, hx, map_zero])⟩

theorem zeroAt_semi {S S' N N' : Type} [CommRing S] [CommRing S'] [AddCommGroup N] [Module S N] [AddCommMonoid N']
    [Module S' N'] (z : Ideal S') (ψ : S ≃+* S') (E : N ≃+ N') (hE : ∀ (c : S) x, E (c • x) = ψ c • E x) :
    ZeroAt (z.comap ψ.toRingHom) N ↔ ∀ y : N', ∃ b ∉ z, b • y = 0 := by
  constructor
  · intro h y
    obtain ⟨b, hb, hx⟩ := h (E.symm y)
    refine ⟨ψ b, hb, ?_⟩
    rw [← E.apply_symm_apply y, ← hE, hx, map_zero]
  · intro h x
    obtain ⟨b, hb, hx⟩ := h (E x)
    refine ⟨ψ.symm b, fun h' => hb (by change ψ (ψ.symm b) ∈ z at h'; rwa [RingEquiv.apply_symm_apply] at h'), E.injective ?_⟩
    rw [hE, RingEquiv.apply_symm_apply, hx, map_zero]

theorem isUnit_mul_not_mem_prime {T : Type} [CommRing T] (z : Ideal T) [z.IsPrime] (b : T) (hb : b ∉ z) (c : T) (hc : IsUnit c) :
    c * b ∉ z := fun h => ((Ideal.IsPrime.mem_or_mem ‹_› h).elim
  (fun h' => Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h' hc)) hb)

theorem locZero {S N : Type} [CommRing S] [AddCommMonoid N] [Module S N] (s : S) (z : Ideal (Localization.Away s))
    [z.IsPrime] : (∀ y : LocalizedModule (Submonoid.powers s) N, ∃ b ∉ z, b • y = 0) ↔
      ∀ x : N, ∃ b ∉ z.comap (algebraMap S (Localization.Away s)), b • x = 0 := by
  constructor
  · intro h x
    obtain ⟨b, hb, hbx⟩ := h (LocalizedModule.mk x 1)
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj (Submonoid.powers s) b
    have h1 : LocalizedModule.mk (a • x) (1 : Submonoid.powers s) = 0 := by
      rw [← LocalizedModule.smul'_mk, ← algebraMap_smul (Localization.Away s), ← hat, mul_comm, mul_smul, hbx, smul_zero]
    rw [← LocalizedModule.zero_mk (1 : Submonoid.powers s), LocalizedModule.mk_eq] at h1
    obtain ⟨w, hw⟩ := h1
    refine ⟨(w : S) * a, ?_, ?_⟩
    · show algebraMap S _ ((w : S) * a) ∉ z
      rw [map_mul, ← hat, ← mul_assoc, mul_comm _ b, mul_comm]
      rw [mul_comm]
      refine fun hz => isUnit_mul_not_mem_prime z b hb _ ((IsLocalization.map_units _ w).mul (IsLocalization.map_units _ t)) ?_
      convert hz using 1; ring
    · have hw' : w • a • x = 0 := by simpa using hw
      rw [mul_smul]; exact hw'
  · intro h m
    induction m using LocalizedModule.induction_on with
    | h x t =>
      obtain ⟨a, ha, hax⟩ := h x
      exact ⟨algebraMap S _ a, ha, by rw [algebraMap_smul, LocalizedModule.smul'_mk, hax, LocalizedModule.zero_mk]⟩

theorem patchedFunctorToTowerLimit_of (hK : ConeLimitIsoStatement.ConeLimitCohomologyIso) : Classicality.T.PatchedFunctorToTowerLimit := by
  intro A Γ 𝒢 Δ Tp Y _ _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ e 𝔇 φ ε t u p 𝒦 M z _ hPat hiso
  unfold DeltaFunctor.Van
  refine forall_congr' fun j => ?_
  rw [localLength_eq_zero_iff_zeroAt, zeroAt_equiv z (hiso j).some]
  refine (locZero (N := Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j) _ z).trans ?_
  rw [← Ideal.comap_comap]
  obtain ⟨E, hE⟩ := hK A Γ 𝒢 Δ Tp Y U R 𝒳 P 𝒜 ℬ e 𝔇 φ ε t u M j hPat
  exact (zeroAt_semi _ _ E hE).symm

end LocalVanishingOccurrence
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedCochainQuotient
open ChangeOfWeight CategoryTheory Filter
open InducedTransportedMaps InducedTransportedMaps
section
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {e : ∀ n (M : ModuleCat.{0} A), ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
  (hb : ∀ n X, Function.Bijective (e n X)) (n : ℕ)

theorem tq_fm_of_comm (hE : IsExt 𝒳₀ 𝒳 e) {M₁ M₂ N₁ N₂ : Type} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂] (a : M₁ →+ N₁)
    (ha : ∀ o x, a (algebraMap O A o • x) = algebraMap O A o • a x) (b : M₂ →+ N₂)
    (hb' : ∀ o x, b (algebraMap O A o • x) = algebraMap O A o • b x) (φ : M₂ →ₗ[A] M₁) (ψ : N₂ →ₗ[A] N₁)
    (h : ∀ x, a (φ x) = ψ (b x)) (v) : tq hb n a ha (fm (𝒳.F n) φ v) = fm (𝒳.F n) ψ (tq hb n b hb' v) := by
  rw [← tq_aH_eq_fm hb n hE φ, ← tq_aH_eq_fm hb n hE ψ, tq_tq_eq_tq_comp, tq_tq_eq_tq_comp]
  exact tq_congr_of_forall_eq hb n _ _ _ _ (fun x => h x) v
end

section
variable {A Δ : Type} [CommRing A] [Monoid Δ] {N N₀ : ProfiniteCoefficientModule A Δ}
def quotientAddMap (G : N.X →+ N₀.X) {k i : ℕ} (h : ∀ v ∈ N.F k, G v ∈ N₀.F i) : (N.q k).X →+ (N₀.q i).X :=
  QuotientAddGroup.map (N.F k).toAddSubgroup (N₀.F i).toAddSubgroup G fun v hv => h v hv

theorem qG_quotient_mk (G : N.X →+ N₀.X) {k i : ℕ} (h : ∀ v ∈ N.F k, G v ∈ N₀.F i) (v : N.X) :
    quotientAddMap G h (Submodule.Quotient.mk v) = Submodule.Quotient.mk (G v) := rfl

theorem qG_map_smul (G : N.X →+ N₀.X) {k i : ℕ} (h : ∀ v ∈ N.F k, G v ∈ N₀.F i) (c : A) (hc : ∀ v, G (c • v) = c • G v)
    (x : (N.q k).X) : quotientAddMap G h (c • x) = c • quotientAddMap G h x := by
  induction x using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (hc v)

theorem qG_comm_act (G : N.X →+ N₀.X) {k i : ℕ} (h : ∀ v ∈ N.F k, G v ∈ N₀.F i) (hd : ∀ δ v, G (N.act δ v) = N₀.act δ (G v))
    (δ : Δ) (x : (N.q k).X) : quotientAddMap G h ((N.q k).act δ x) = (N₀.q i).act δ (quotientAddMap G h x) := by
  induction x using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (hd δ v)

theorem qG_comm_transition (G : N.X →+ N₀.X) {k i k' i' : ℕ} (h : ∀ v ∈ N.F k, G v ∈ N₀.F i) (h' : ∀ v ∈ N.F k', G v ∈ N₀.F i')
    (hk : k ≤ k') (hi : i ≤ i') (x : (N.q k').X) : quotientAddMap G h ((quotientTransition N hk).1 x) = (quotientTransition N₀ hi).1 (quotientAddMap G h' x) := by
  induction x using Submodule.Quotient.induction_on with
  | H v => rfl
end

section
variable {O A Γ 𝒢 σ Y : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {e : ∀ n (M : ModuleCat.{0} A), ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
  (hb : ∀ n X, Function.Bijective (e n X)) (hE : IsExt 𝒳₀ 𝒳 e) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (Λ : Set A)
  {N N₀ : ProfiniteCoefficientModule A P.Δ} (G : N.X →+ N₀.X) (hg : ∀ o v, G (algebraMap O A o • v) = algebraMap O A o • G v)
  (hd : ∀ δ v, G (N.act δ v) = N₀.act δ (G v)) (hL : ∀ c ∈ Λ, ∀ v, G (c • v) = c • G v)

def uI (n k i : ℕ) (h : ∀ v ∈ N.F k, G v ∈ N₀.F i) : (indRep P (𝒳.F n) (N.q k)).V →+ (indRep P (𝒳.F n) (N₀.q i)).V :=
  inducedTransportedMap hb hE n P (quotientAddMap G h) (fun o x => qG_map_smul G h _ (hg o) x) (qG_comm_act G h hd)

theorem inducedQuotientMap_equivariant (n k i : ℕ) (h : ∀ v ∈ N.F k, G v ∈ N₀.F i) (γ : Γ) (v) :
    uI hb hE P G hg hd n k i h ((indRep P (𝒳.F n) (N.q k)).ρ γ v) = (indRep P (𝒳.F n) (N₀.q i)).ρ γ (uI hb hE P G hg hd n k i h v) :=
  inducedTransportedMap_group_action hb hE n P _ _ _ γ v

def cT (n k i : ℕ) (h : ∀ v ∈ N.F k, G v ∈ N₀.F i) :
    NonnegCochainMap (complexRestrictScalars (ModuleSplittingStatements.ScalarSubring σ 𝒳 Λ n).subtype (cyC 𝒜 ℬ (indRep P (𝒳.F n) (N.q k))))
      (complexRestrictScalars (ModuleSplittingStatements.ScalarSubring σ 𝒳 Λ n).subtype (cyC 𝒜 ℬ (indRep P (𝒳.F n) (N₀.q i)))) where
  f j := { toFun := InducedCochainScalarMaps.cochP 𝒜.fr ℬ.fr (uI hb hE P G hg hd n k i h) (inducedQuotientMap_equivariant hb hE P G hg hd n k i h) j
           map_add' := map_add _
           map_smul' := fun c v => InducedCochainScalarMaps.cochainPostcomp_smul 𝒜.fr ℬ.fr _ _ j c.1 c.1
             (fun w => inducedTransportedMap_comm_of_mem_generatedSubring hb hE n P _ _ _ Λ (fun c hc x => qG_map_smul G h c (hL c hc) x) c.1 c.2 w) v }
  comm j v := InducedCochainScalarMaps.cochainPostcomp_comm_d 𝒜.fr ℬ.fr _ (inducedQuotientMap_equivariant hb hE P G hg hd n k i h) j v

theorem uI_comm_transition (n : ℕ) {k i k' i' : ℕ} (h : ∀ v ∈ N.F k, G v ∈ N₀.F i) (h' : ∀ v ∈ N.F k', G v ∈ N₀.F i')
    (hk : k ≤ k') (hi : i ≤ i') (w) : uI hb hE P G hg hd n k i h ((indMap P (𝒳.F n) (quotientTransition N hk)).hom w) =
      (indMap P (𝒳.F n) (quotientTransition N₀ hi)).hom (uI hb hE P G hg hd n k' i' h' w) :=
  Subtype.ext (funext fun x => tq_fm_of_comm hb n hE _ _ _ _ _ _ (qG_comm_transition G h h' hk hi) _)

open scoped Classical in
theorem coefficientChangeMap_val₂ {T : Type} [CommRing T] {N₁ N₂ : Rep.{0} T Γ} (u : N₁ ⟶ N₂) (j : ℕ) (v : (cyC 𝒜 ℬ N₁).X j) (y) :
    ((coefficientChangeMap 𝒜 ℬ u).f j v).1 y = if 𝒜.fr.mem (Set.range y) then u.hom (v.1 y) else 0 := rfl

open scoped Classical in
theorem cochP_comm_transition (n : ℕ) {k i k' i' : ℕ} (h : ∀ v ∈ N.F k, G v ∈ N₀.F i) (h' : ∀ v ∈ N.F k', G v ∈ N₀.F i')
    (hk : k ≤ k') (hi : i ≤ i') (j : ℕ) (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (N.q k'))).X j) :
    InducedCochainScalarMaps.cochP 𝒜.fr ℬ.fr (uI hb hE P G hg hd n k i h) (inducedQuotientMap_equivariant hb hE P G hg hd n k i h) j
      ((coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (quotientTransition N hk))).f j v) =
    (coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (quotientTransition N₀ hi))).f j
      (InducedCochainScalarMaps.cochP 𝒜.fr ℬ.fr (uI hb hE P G hg hd n k' i' h') (inducedQuotientMap_equivariant hb hE P G hg hd n k' i' h') j v) := by
  refine Subtype.ext (funext fun y => ?_)
  refine (congrArg (uI hb hE P G hg hd n k i h) (coefficientChangeMap_val₂ 𝒜 ℬ _ j v y)).trans ((?_ : _ = _).trans (coefficientChangeMap_val₂ 𝒜 ℬ _ j _ y).symm)
  split_ifs
  · exact uI_comm_transition hb hE P G hg hd n h h' hk hi _
  · exact map_zero _

def aT (τ : ℕ → ℕ) (hτ : Monotone τ) (ht : Tendsto τ atTop atTop) (hF : ∀ i, ∀ v ∈ N.F (τ i), G v ∈ N₀.F i) :
    ComplexTower₂.AdditiveTowerHom (ModuleSplittingStatements.ScalarSubring σ 𝒳 Λ) (𝒳.cy P 𝒜 ℬ N) (𝒳.cy P 𝒜 ℬ N₀) where
  h := { σ := τ
         mono := hτ
         f := fun n i => cT hb hE P 𝒜 ℬ Λ G hg hd hL n (τ i) i (hF i)
         comm := fun n i i' h j v => cochP_comm_transition hb hE P 𝒜 ℬ G hg hd n (hF i) (hF i') (hτ h) h j v }
  cf := ht
end
end InducedCochainQuotient
namespace InducedCochainQuotient
open ChangeOfWeight CategoryTheory Filter
def mkD (k : ℕ → ℕ) (i : ℕ) : ℕ := (Finset.range (i + 1)).sup k + i

theorem mkD_mono (k : ℕ → ℕ) : Monotone (mkD k) := fun i i' h =>
  Nat.add_le_add (Finset.sup_mono (Finset.range_subset_range.2 (by omega))) h

theorem mkD_ge (k : ℕ → ℕ) (i : ℕ) : k i ≤ mkD k i :=
  (Finset.le_sup (f := k) (Finset.mem_range.2 (Nat.lt_succ_self i))).trans (Nat.le_add_right _ _)

theorem mkD_ge' (k : ℕ → ℕ) (i : ℕ) : i ≤ mkD k i := Nat.le_add_left _ _

theorem mkD_tends (k : ℕ → ℕ) : Tendsto (mkD k) atTop atTop :=
  tendsto_atTop_mono (mkD_ge' k) tendsto_id

section
variable {A R Γ 𝒢 σ Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem cochain_ext {M : FiniteCoefficientModule A P.Δ} {j : ℕ} (v w : (cyC 𝒜 ℬ (indRep P F M)).X j) (h : ∀ y x, ((v.1 y).1 x) = ((w.1 y).1 x)) :
    v = w := Subtype.ext (funext fun y => Subtype.ext (funext fun x => h y x))

open scoped Classical in
theorem coefficientChangeMap_v {T : Type} [CommRing T] {N₁ N₂ : Rep.{0} T Γ} (u : N₁ ⟶ N₂) (j : ℕ) (v : (cyC 𝒜 ℬ N₁).X j) (y) :
    ((coefficientChangeMap 𝒜 ℬ u).f j v).1 y = u.hom (v.1 y) := by
  rw [InducedCochainQuotient.coefficientChangeMap_val₂]
  split_ifs with hm
  · rfl
  · rw [v.2.2 y (Or.inl hm), map_zero]

theorem indMap_v {M M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (f : IndS P F M) (x : 𝒢) :
    ((indMap P F φ).hom f).1 x = fm F φ.1 (f.1 x) := rfl
end

section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem al_smul_apply (n : ℕ) (a : A) {M : FiniteCoefficientModule A P.Δ} {j : ℕ} (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) M)).X j) (y) (x : 𝒢) :
    (((𝒳.al σ a n • v).1 y).1 x) = fm (𝒳.F n) (a • LinearMap.id) ((v.1 y).1 x) := by
  rw [𝒳.smul]
  show ((indA P (𝒳.F n) M (MvPolynomial.C (𝒳.s n a))) (v.1 y)).1 x = _
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
end
end InducedCochainQuotient
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TowerPowerSeriesStructure
open ChangeOfWeight CategoryTheory Filter
open InducedTransportedMaps InducedTransportedMaps InducedCochainQuotient InducedCochainQuotient
section
variable {O A Γ 𝒢 σ Y : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {e : ∀ n (M : ModuleCat.{0} A), ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
  (hb : ∀ n X, Function.Bijective (e n X)) (hE : IsExt 𝒳₀ 𝒳 e) {P : HeckeMonoidDatum Γ 𝒢 σ} (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  {N N₀ : ProfiniteCoefficientModule A P.Δ} {Yv : A} {Λ : Set A} (D : ModuleSplittingStatements.MData O N N₀ Yv Λ)

def τE (l : ℕ) : ℕ → ℕ := mkD fun i => Classical.choose (D.elF l i)
def τI : ℕ → ℕ := mkD fun i => Classical.choose (D.ιF i)

theorem hFE (l i : ℕ) : ∀ v ∈ N.F (τE D l i), D.el l v ∈ N₀.F i := fun v hv =>
  Classical.choose_spec (D.elF l i) v (N.anti (mkD_ge _ i) hv)

theorem hFI (i : ℕ) : ∀ v ∈ N₀.F (τI D i), D.ι v ∈ N.F i := fun v hv =>
  Classical.choose_spec (D.ιF i) v (N₀.anti (mkD_ge _ i) hv)

def eT (l : ℕ) : ComplexTower₂.AdditiveTowerHom (ModuleSplittingStatements.ScalarSubring σ 𝒳 Λ) (𝒳.cy P 𝒜 ℬ N) (𝒳.cy P 𝒜 ℬ N₀) :=
  aT hb hE P 𝒜 ℬ Λ (D.el l) (fun o v => D.elL l _ (D.lamO o) v) (D.elA l) (D.elL l) (τE D l) (mkD_mono _) (mkD_tends _)
    (hFE D l)

def iT : ComplexTower₂.AdditiveTowerHom (ModuleSplittingStatements.ScalarSubring σ 𝒳 Λ) (𝒳.cy P 𝒜 ℬ N₀) (𝒳.cy P 𝒜 ℬ N) :=
  aT hb hE P 𝒜 ℬ Λ D.ι (fun o v => D.ιL _ (D.lamO o) v) D.ιA D.ιL (τI D) (mkD_mono _) (mkD_tends _) (hFI D)

def L0 : N.X →ₗ[A] N₀.X where
  toFun := D.el 0
  map_add' := map_add _
  map_smul' := D.el0

def φ0 (i : ℕ) : FiniteCoefficientModule.Hom (N.q (τE D 0 i)) (N₀.q i) :=
  ⟨Submodule.mapQ _ _ (L0 D) (hFE D 0 i), fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (p := N₀.F i) (D.el 0 (N.act δ v)) = Submodule.Quotient.mk (N₀.act δ (D.el 0 v))
      rw [D.elA]⟩

def r0 (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) : (𝒳.tw P N).Hom (𝒳.tw P N₀) where
  σ := τE D 0
  mono := mkD_mono _
  f n i := indMap P (𝒳.F n) (φ0 D i)
  comm n i i' h v := Subtype.ext (funext fun x => by
    show fm (𝒳.F n) (φ0 D i).1 (fm (𝒳.F n) (quotientTransition N (mkD_mono _ h)).1 (v.1 x)) =
      fm (𝒳.F n) (quotientTransition N₀ h).1 (fm (𝒳.F n) (φ0 D i').1 (v.1 x))
    refine (functorMap_comp₂ _ _ _ _).trans (Eq.trans ?_ (functorMap_comp₂ _ _ _ _).symm)
    congr 2; exact Submodule.linearMap_qext _ rfl)

def e0 : (𝒳.cy P 𝒜 ℬ N).Hom (𝒳.cy P 𝒜 ℬ N₀) := (r0 (𝒳 := 𝒳) D).cy (fun _ h => h) fun _ _ h => h
end
end TowerPowerSeriesStructure
namespace TowerPowerSeriesStructure
open ChangeOfWeight CategoryTheory Filter
open InducedTransportedMaps InducedTransportedMaps InducedCochainQuotient InducedCochainQuotient TowerPowerSeriesStructure
section
variable {O A Γ 𝒢 σ Y : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {e : ∀ n (M : ModuleCat.{0} A), ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
  (hb : ∀ n X, Function.Bijective (e n X)) (hE : IsExt 𝒳₀ 𝒳 e) {P : HeckeMonoidDatum Γ 𝒢 σ} (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  {N N₀ : ProfiniteCoefficientModule A P.Δ} {Yv : A} {Λ : Set A} (D : ModuleSplittingStatements.MData O N N₀ Yv Λ)

theorem eT_v (l n i j : ℕ) (v) (y) (x : 𝒢) : (((((eT hb hE 𝒜 ℬ D l).h.f n i).f j v).1 y).1 x) =
    tq hb n (quotientAddMap (D.el l) (hFE D l i)) (fun o z => qG_map_smul _ _ _ (fun w => D.elL l _ (D.lamO o) w) z) ((v.1 y).1 x) := rfl

theorem iT_apply₂ (n i j : ℕ) (v) (y) (x : 𝒢) : (((((iT hb hE 𝒜 ℬ D).h.f n i).f j v).1 y).1 x) =
    tq hb n (quotientAddMap D.ι (hFI D i)) (fun o z => qG_map_smul _ _ _ (fun w => D.ιL _ (D.lamO o) w) z) ((v.1 y).1 x) := rfl

theorem tr_v {M : ProfiniteCoefficientModule A P.Δ} (n : ℕ) {i i' : ℕ} (h : i ≤ i') (j : ℕ) (v : ((𝒳.cy P 𝒜 ℬ M).X n i').X j) (y) (x : 𝒢) :
    (((((𝒳.cy P 𝒜 ℬ M).tr n h).f j v).1 y).1 x) = fm (𝒳.F n) (quotientTransition M h).1 ((v.1 y).1 x) := by
  rw [show (((𝒳.cy P 𝒜 ℬ M).tr n h).f j v).1 y = _ from coefficientChangeMap_v 𝒜 ℬ _ j v y]; rfl

include hE in
theorem tower_transition_apply_eq_transportedMap {M : ProfiniteCoefficientModule A P.Δ} (n : ℕ) {i i' : ℕ} (h : i ≤ i') (j : ℕ) (v : ((𝒳.cy P 𝒜 ℬ M).X n i').X j) (y) (x : 𝒢) :
    (((((𝒳.cy P 𝒜 ℬ M).tr n h).f j v).1 y).1 x) = tq hb n (aH (quotientTransition M h).1) (aH_algebraMap_smul _) ((v.1 y).1 x) :=
  (tr_v 𝒜 ℬ n h j v y x).trans (tq_aH_eq_fm hb n hE _ _).symm

theorem tq_tq_eq_tq_tq (n : ℕ) {M₁ M₂ M₃ M₄ M₅ : Type} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃] [AddCommGroup M₄] [Module A M₄] [AddCommGroup M₅] [Module A M₅]
    (a : M₂ →+ M₃) (ha : ∀ o x, a (algebraMap O A o • x) = algebraMap O A o • a x)
    (b : M₁ →+ M₂) (hb' : ∀ o x, b (algebraMap O A o • x) = algebraMap O A o • b x)
    (c : M₄ →+ M₃) (hc : ∀ o x, c (algebraMap O A o • x) = algebraMap O A o • c x)
    (d : M₁ →+ M₄) (hd : ∀ o x, d (algebraMap O A o • x) = algebraMap O A o • d x)
    (h : ∀ z, a (b z) = c (d z)) (v) : tq hb n a ha (tq hb n b hb' v) = tq hb n c hc (tq hb n d hd v) := by
  rw [tq_tq_eq_tq_comp, tq_tq_eq_tq_comp]; exact tq_congr_of_forall_eq hb n _ _ _ _ h v

theorem tq_tq_tq_eq_tq (n : ℕ) {M₁ M₂ M₃ M₄ M₅ : Type} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃] [AddCommGroup M₄] [Module A M₄] [AddCommGroup M₅] [Module A M₅]
    (a : M₃ →+ M₄) (ha : ∀ o x, a (algebraMap O A o • x) = algebraMap O A o • a x)
    (b : M₂ →+ M₃) (hb' : ∀ o x, b (algebraMap O A o • x) = algebraMap O A o • b x)
    (c : M₁ →+ M₂) (hc : ∀ o x, c (algebraMap O A o • x) = algebraMap O A o • c x)
    (d : M₁ →+ M₄) (hd : ∀ o x, d (algebraMap O A o • x) = algebraMap O A o • d x)
    (h : ∀ z, a (b (c z)) = d z) (v) : tq hb n a ha (tq hb n b hb' (tq hb n c hc v)) = tq hb n d hd v := by
  rw [tq_tq_eq_tq_comp, tq_tq_eq_tq_comp]; exact tq_congr_of_forall_eq hb n _ _ _ _ h v

theorem levelFunctorMap_zero_apply {M₁ M₂ : Type} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂] (n : ℕ) (v) :
    fm (𝒳.F n) (0 : M₁ →ₗ[A] M₂) v = 0 := by
  have := 𝒳.add n
  unfold fm; rw [show (ModuleCat.ofHom (0 : M₁ →ₗ[A] M₂)) = 0 from rfl, Functor.map_zero]; rfl

theorem e0_v (n i j : ℕ) (v) (y) (x : 𝒢) : (((((e0 (𝒳 := 𝒳) 𝒜 ℬ D).f n i).f j v).1 y).1 x) =
    fm (𝒳.F n) (φ0 D i).1 ((v.1 y).1 x) := by
  exact congrArg (fun w : IndS P (𝒳.F n) (N₀.q i) => w.1 x) (coefficientChangeMap_v 𝒜 ℬ (indMap P (𝒳.F n) (φ0 D i)) j v y)

theorem he0 : (e0 (𝒳 := 𝒳) 𝒜 ℬ D).σ = (eT hb hE 𝒜 ℬ D 0).h.σ ∧ ∀ n i j (v : ((𝒳.cy P 𝒜 ℬ N).X n ((e0 (𝒳 := 𝒳) 𝒜 ℬ D).σ i)).X j)
    (v' : ((𝒳.cy P 𝒜 ℬ N).X n ((eT hb hE 𝒜 ℬ D 0).h.σ i)).X j), HEq v v' →
    ((e0 (𝒳 := 𝒳) 𝒜 ℬ D).f n i).f j v = (((eT hb hE 𝒜 ℬ D 0).h.f n i).f j v') := by
  refine ⟨rfl, fun n i j v v' hv => ?_⟩
  obtain rfl := eq_of_heq hv
  refine cochain_ext P (𝒳.F n) 𝒜 ℬ _ _ fun y x => ?_
  refine (e0_v 𝒜 ℬ D n i j v y x).trans (((tq_aH_eq_fm hb n hE (φ0 D i).1 _).symm.trans ?_).trans (eT_v hb hE 𝒜 ℬ D 0 n i j v y x).symm)
  refine tq_congr_of_forall_eq hb n _ _ _ _ (fun z => ?_) _
  induction z using Submodule.Quotient.induction_on with
  | H w => rfl

include D in
theorem zero_f (i : ℕ) : ∀ᶠ n in (U : Filter ℕ), ∀ j (v : ((𝒳.cy P 𝒜 ℬ N₀).X n i).X j), 𝒳.al σ Yv n • v = 0 := by
  refine Eventually.of_forall fun n j v => cochain_ext P (𝒳.F n) 𝒜 ℬ _ _ fun y x => ?_
  refine (al_smul_apply 𝒳 P 𝒜 ℬ n Yv v y x).trans ?_
  have : (Yv • LinearMap.id : (N₀.q i).X →ₗ[A] (N₀.q i).X) = 0 := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    show Submodule.Quotient.mk (p := N₀.F i) (Yv • w) = 0
    rw [D.zero]; rfl
  rw [this]; exact levelFunctorMap_zero_apply n _

theorem sh_f (l i : ℕ) : ∃ (i' : ℕ) (h₁ : (eT hb hE 𝒜 ℬ D (l + 1)).h.σ i ≤ i') (h₂ : (eT hb hE 𝒜 ℬ D l).h.σ i ≤ i'),
    ∀ᶠ n in (U : Filter ℕ), ∀ j (v : ((𝒳.cy P 𝒜 ℬ N).X n i').X j),
    (((eT hb hE 𝒜 ℬ D (l + 1)).h.f n i).f j (((𝒳.cy P 𝒜 ℬ N).tr n h₁).f j (𝒳.al σ Yv n • v))) =
      (((eT hb hE 𝒜 ℬ D l).h.f n i).f j (((𝒳.cy P 𝒜 ℬ N).tr n h₂).f j v)) := by
  refine ⟨max (τE D (l + 1) i) (τE D l i), le_max_left _ _, le_max_right _ _, Eventually.of_forall fun n j v => ?_⟩
  refine cochain_ext P (𝒳.F n) 𝒜 ℬ _ _ fun y x => ?_
  refine (eT_v hb hE 𝒜 ℬ D _ n i j _ y x).trans (Eq.trans ?_ (eT_v hb hE 𝒜 ℬ D l n i j _ y x).symm)
  erw [tower_transition_apply_eq_transportedMap hb hE 𝒜 ℬ n _ j _ y x, tower_transition_apply_eq_transportedMap hb hE 𝒜 ℬ n _ j v y x, al_smul_apply 𝒳 P 𝒜 ℬ n Yv v y x]
  rw [← tq_aH_eq_fm hb n hE (Yv • LinearMap.id), tq_tq_eq_tq_comp]
  refine tq_tq_eq_tq_tq hb n (M₅ := PUnit) _ _ _ _ _ _ _ _ (fun z => ?_) _
  induction z using Submodule.Quotient.induction_on with
  | H w =>
    show Submodule.Quotient.mk (p := N₀.F i) (D.el (l + 1) (Yv • w)) = Submodule.Quotient.mk (D.el l w)
    rw [D.sh]

theorem con_f (l i : ℕ) : ∃ (i' : ℕ) (h₁ : (iT hb hE 𝒜 ℬ D).h.σ ((eT hb hE 𝒜 ℬ D l).h.σ i) ≤ i') (h₂ : i ≤ i'),
    ∀ᶠ n in (U : Filter ℕ), ∀ j (v : ((𝒳.cy P 𝒜 ℬ N₀).X n i').X j),
    (((eT hb hE 𝒜 ℬ D l).h.f n i).f j (((iT hb hE 𝒜 ℬ D).h.f n _).f j (((𝒳.cy P 𝒜 ℬ N₀).tr n h₁).f j v))) =
      if l = 0 then ((𝒳.cy P 𝒜 ℬ N₀).tr n h₂).f j v else 0 := by
  refine ⟨max (τI D (τE D l i)) i, le_max_left _ _, le_max_right _ _, Eventually.of_forall fun n j v => ?_⟩
  by_cases hl : l = 0
  · subst hl
    rw [if_pos rfl]
    refine cochain_ext P (𝒳.F n) 𝒜 ℬ _ _ fun y x => ?_
    refine (eT_v hb hE 𝒜 ℬ D 0 n i j _ y x).trans ?_
    erw [iT_apply₂ hb hE 𝒜 ℬ D n _ j _ y x, tower_transition_apply_eq_transportedMap hb hE 𝒜 ℬ n _ j v y x, tower_transition_apply_eq_transportedMap hb hE 𝒜 ℬ n _ j v y x]
    refine tq_tq_tq_eq_tq hb n (M₅ := PUnit) _ _ _ _ _ _ _ _ (fun z => ?_) _
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      show Submodule.Quotient.mk (p := N₀.F i) (D.el 0 (D.ι w)) = Submodule.Quotient.mk w
      rw [D.con, if_pos rfl]
  · rw [if_neg hl]
    refine cochain_ext P (𝒳.F n) 𝒜 ℬ _ _ fun y x => ?_
    refine (eT_v hb hE 𝒜 ℬ D l n i j _ y x).trans ?_
    erw [iT_apply₂ hb hE 𝒜 ℬ D n _ j _ y x, tower_transition_apply_eq_transportedMap hb hE 𝒜 ℬ n _ j v y x]
    refine (tq_tq_tq_eq_tq hb n (M₅ := PUnit) _ _ _ _ _ _ 0 (fun (o : O) z => (smul_zero (algebraMap O A o)).symm) (fun z => ?_) _).trans (transportedMap_zero hb n _)
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      show Submodule.Quotient.mk (p := N₀.F i) (D.el l (D.ι w)) = 0
      rw [D.con, if_neg hl]; rfl
end
end TowerPowerSeriesStructure
namespace TowerPowerSeriesStructure
open ChangeOfWeight CategoryTheory Filter
open InducedTransportedMaps InducedTransportedMaps InducedCochainQuotient InducedCochainQuotient TowerPowerSeriesStructure TowerPowerSeriesStructure

theorem transportedMap_sum {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
    [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
    {e : ∀ n (M : ModuleCat.{0} A), ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
    (hb : ∀ n X, Function.Bijective (e n X)) (n : ℕ) {M N ι : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (s : Finset ι) (g : ι → M →+ N) (hg : ∀ l o x, g l (algebraMap O A o • x) = algebraMap O A o • g l x)
    (hs : ∀ o x, (∑ l ∈ s, g l) (algebraMap O A o • x) = algebraMap O A o • (∑ l ∈ s, g l) x) (v) :
    tq hb n (∑ l ∈ s, g l) hs v = ∑ l ∈ s, tq hb n (g l) (hg l) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine (tq_congr_of_forall_eq hb n _ 0 _ (fun (o : O) z => (smul_zero (algebraMap O A o)).symm) (fun z => by simp) v).trans ?_
    rw [transportedMap_zero, Finset.sum_empty]
  | insert a s ha ih =>
    refine (tq_congr_of_forall_eq hb n _ (g a + ∑ l ∈ s, g l) _ (fun o x => by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, hg, Finset.smul_sum, smul_add]) (fun z => by
        rw [Finset.sum_insert ha]) v).trans ?_
    rw [Finset.sum_insert ha, transportedMap_add hb n (g a) (∑ l ∈ s, g l) (hg a) (fun o x => by simp only [AddMonoidHom.finsetSum_apply, hg, Finset.smul_sum]),
      ih (fun o x => by simp only [AddMonoidHom.finsetSum_apply, hg, Finset.smul_sum])]

section
variable {A R Γ 𝒢 σ Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
theorem ev_sum {M : FiniteCoefficientModule A P.Δ} {j : ℕ} {ι : Type} (s : Finset ι) (c : ι → (cyC 𝒜 ℬ (indRep P F M)).X j) (y) (x : 𝒢) :
    (((∑ l ∈ s, c l).1 y).1 x) = ∑ l ∈ s, ((c l).1 y).1 x :=
  map_sum ({ toFun := fun v => (v.1 y).1 x, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    (cyC 𝒜 ℬ (indRep P F M)).X j →+ FX P F M) c s
end

section
variable {O A Γ 𝒢 σ Y : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {e : ∀ n (M : ModuleCat.{0} A), ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
  (hb : ∀ n X, Function.Bijective (e n X)) (hE : IsExt 𝒳₀ 𝒳 e) {P : HeckeMonoidDatum Γ 𝒢 σ} (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  {N N₀ : ProfiniteCoefficientModule A P.Δ} {Yv : A} {Λ : Set A} (D : ModuleSplittingStatements.MData O N N₀ Yv Λ)

def kS (i : ℕ) : ℕ := Classical.choose (D.sum i)
theorem pow_smul_mem_and_sub_sum_mem_filtration (i : ℕ) : ∀ v, Yv ^ kS D i • v ∈ N.F i ∧ v - ∑ l ∈ Finset.range (kS D i), Yv ^ l • D.ι (D.el l v) ∈ N.F i :=
  Classical.choose_spec (D.sum i)
def iS (i : ℕ) : ℕ := i + ∑ l ∈ Finset.range (kS D i), τE D l (τI D i)
theorem le_iS (i : ℕ) : i ≤ iS D i := Nat.le_add_right _ _
theorem hlS (i : ℕ) : ∀ l < kS D i, τE D l (τI D i) ≤ iS D i := fun l hl =>
  le_add_left (Finset.single_le_sum (f := fun l => τE D l (τI D i)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hl))
def cmp (i : ℕ) (l : Fin (kS D i)) : (N.q (iS D i)).X →+ (N.q i).X :=
  (aH ((Yv ^ (l : ℕ)) • LinearMap.id : (N.q i).X →ₗ[A] (N.q i).X)).comp ((quotientAddMap D.ι (hFI D i)).comp ((quotientAddMap (D.el l) (hFE D l (τI D i))).comp
    (aH (quotientTransition N (hlS D i l l.2)).1)))
theorem cmp_o (i : ℕ) (l : Fin (kS D i)) (o : O) (x) : cmp D i l (algebraMap O A o • x) = algebraMap O A o • cmp D i l x := by
  simp only [cmp, AddMonoidHom.comp_apply]
  rw [aH_algebraMap_smul, qG_map_smul _ _ _ (fun w => D.elL l _ (D.lamO o) w), qG_map_smul _ _ _ (fun w => D.ιL _ (D.lamO o) w), aH_algebraMap_smul]

theorem al_pow (n m : ℕ) : 𝒳.al σ Yv n ^ m = 𝒳.al σ (Yv ^ m) n := by rw [map_pow, Pi.pow_apply]

theorem term_v (i n j : ℕ) (v : ((𝒳.cy P 𝒜 ℬ N).X n (iS D i)).X j) (y) (x : 𝒢) (l : Fin (kS D i)) :
    (((𝒳.al σ Yv n ^ (l : ℕ) • (show ((𝒳.cy P 𝒜 ℬ N).X n i).X j from ((iT hb hE 𝒜 ℬ D).h.f n i).f j
      (((eT hb hE 𝒜 ℬ D l).h.f n (τI D i)).f j (((𝒳.cy P 𝒜 ℬ N).tr n (hlS D i l l.2)).f j v)))).1 y).1 x) =
    tq hb n (cmp D i l) (cmp_o D i l) ((v.1 y).1 x) := by
  rw [al_pow]
  refine (al_smul_apply 𝒳 P 𝒜 ℬ n _ _ y x).trans ?_
  erw [iT_apply₂ hb hE 𝒜 ℬ D n i j _ y x, eT_v hb hE 𝒜 ℬ D l n _ j _ y x, tower_transition_apply_eq_transportedMap hb hE 𝒜 ℬ n _ j v y x]
  rw [← tq_aH_eq_fm hb n hE ((Yv ^ (l : ℕ)) • LinearMap.id), tq_tq_eq_tq_comp, tq_tq_eq_tq_comp, tq_tq_eq_tq_comp]
  exact tq_congr_of_forall_eq hb n _ _ _ _ (fun _ => rfl) _

theorem sum_f (i : ℕ) : ∃ (k i' : ℕ) (h : i ≤ i') (hl : ∀ l < k, (eT hb hE 𝒜 ℬ D l).h.σ ((iT hb hE 𝒜 ℬ D).h.σ i) ≤ i'),
    ∀ᶠ n in (U : Filter ℕ), ∀ j (v : ((𝒳.cy P 𝒜 ℬ N).X n i').X j),
      (∀ x : ((𝒳.cy P 𝒜 ℬ N).X n i).X j, 𝒳.al σ Yv n ^ k • x = 0) ∧ ((𝒳.cy P 𝒜 ℬ N).tr n h).f j v =
        ∑ l : Fin k, 𝒳.al σ Yv n ^ (l : ℕ) • (show ((𝒳.cy P 𝒜 ℬ N).X n i).X j from ((iT hb hE 𝒜 ℬ D).h.f n i).f j
          (((eT hb hE 𝒜 ℬ D l).h.f n _).f j (((𝒳.cy P 𝒜 ℬ N).tr n (hl l l.2)).f j v))) := by
  refine ⟨kS D i, iS D i, le_iS D i, hlS D i, Eventually.of_forall fun n j v => ⟨fun x => ?_, ?_⟩⟩
  · rw [al_pow]
    refine cochain_ext P (𝒳.F n) 𝒜 ℬ _ _ fun y z => ?_
    refine (al_smul_apply 𝒳 P 𝒜 ℬ n _ x y z).trans ?_
    have : ((Yv ^ kS D i) • LinearMap.id : (N.q i).X →ₗ[A] (N.q i).X) = 0 := by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
      exact (Submodule.Quotient.mk_eq_zero _).2 (pow_smul_mem_and_sub_sum_mem_filtration D i w).1
    rw [this]; exact levelFunctorMap_zero_apply n _
  · refine cochain_ext P (𝒳.F n) 𝒜 ℬ _ _ fun y x => ?_
    erw [tower_transition_apply_eq_transportedMap hb hE 𝒜 ℬ n _ j v y x, ev_sum]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ => (term_v hb hE 𝒜 ℬ D i n j v y x l).symm)
    rw [← transportedMap_sum hb n Finset.univ (cmp D i) (cmp_o D i) (fun o z => by
        simp only [AddMonoidHom.finsetSum_apply, cmp_o, Finset.smul_sum])]
    refine tq_congr_of_forall_eq hb n _ _ _ _ (fun z => ?_) _
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      show Submodule.Quotient.mk (p := N.F i) w = (∑ l : Fin (kS D i), cmp D i l) (Submodule.Quotient.mk w)
      refine Eq.trans ?_ (AddMonoidHom.finsetSum_apply _ _ _).symm
      have hc : ∀ l : Fin (kS D i), cmp D i l (Submodule.Quotient.mk w) =
          (N.F i).mkQ (Yv ^ (l : ℕ) • D.ι (D.el l w)) := fun l => rfl
      refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ => (hc l).symm)
      rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.eq,
        Fin.sum_univ_eq_sum_range (fun l => Yv ^ l • D.ι (D.el l w))]
      exact (pow_smul_mem_and_sub_sum_mem_filtration D i w).2
end
end TowerPowerSeriesStructure
namespace TowerPowerSeriesStructure
open ChangeOfWeight
open TowerPowerSeriesStructure TowerPowerSeriesStructure TowerPowerSeriesStructure

theorem towerOfModuleDatum_holds : ModuleSplittingStatements.TowerOfModuleDatum := by
  intro O Γ 𝒢 σ Y _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ A _ _ 𝒳 e N N₀ Yv Λ hE hb D
  exact ⟨{ e := eT hb hE 𝒜 ℬ D
           ι := iT hb hE 𝒜 ℬ D
           e0 := e0 𝒜 ℬ D
           he0 := he0 hb hE 𝒜 ℬ D
           zero := zero_f 𝒜 ℬ D
           sh := sh_f hb hE 𝒜 ℬ D
           con := con_f hb hE 𝒜 ℬ D
           sum := sum_f hb hE 𝒜 ℬ D }⟩
end TowerPowerSeriesStructure
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace QuotientModuleSplitting
open ChangeOfWeight
structure Pre {A Δ : Type} [CommRing A] [Monoid Δ] (O : Type) [CommRing O] [Algebra O A] (K : ProfiniteCoefficientModule A Δ) (Yv : A)
    (Λ : Set A) : Type where
  E : ℕ → K.X →+ K.X
  lamO : ∀ o, algebraMap O A o ∈ Λ
  lin : ∀ l, ∀ c ∈ Λ, ∀ v, E l (c • v) = c • E l v
  act : ∀ l δ v, E l (K.act δ v) = K.act δ (E l v)
  fil : ∀ l i, ∃ k, ∀ v ∈ K.F k, E l v ∈ K.F i
  sh : ∀ l v, E (l + 1) (Yv • v) = E l v
  con : ∀ l v, E l (E 0 v) = if l = 0 then E 0 v else 0
  y0 : ∀ v, E 0 (Yv • v) = 0
  e0 : ∀ (a : A) v, ∃ w, E 0 (a • v) - a • E 0 v = Yv • w
  id0 : ∀ v, ∃ w, E 0 v - v = Yv • w
  sum : ∀ i, ∃ k, ∀ v, Yv ^ k • v ∈ K.F i ∧ v - ∑ l ∈ Finset.range k, Yv ^ l • E 0 (E l v) ∈ K.F i

section
variable {A Δ : Type} [CommRing A] [Monoid Δ] {O : Type} [CommRing O] [Algebra O A] {K : ProfiniteCoefficientModule A Δ} {Yv : A} {Λ : Set A}

theorem mk_smul (K : ProfiniteCoefficientModule A Δ) (x : A) (v : K.X) : (Submodule.Quotient.mk (x • v) : (filteredQuotientSMul K x).X) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩

theorem mk_surj (K : ProfiniteCoefficientModule A Δ) (x : A) (z : (filteredQuotientSMul K x).X) : ∃ v : K.X, (Submodule.Quotient.mk v : (filteredQuotientSMul K x).X) = z :=
  Submodule.Quotient.mk_surjective _ z

theorem mem_F (K : ProfiniteCoefficientModule A Δ) (x : A) (i : ℕ) (v : K.X) (h : v ∈ K.F i) :
    (Submodule.Quotient.mk v : (filteredQuotientSMul K x).X) ∈ (filteredQuotientSMul K x).F i := ⟨v, h, rfl⟩

theorem F_mem (K : ProfiniteCoefficientModule A Δ) (x : A) (i : ℕ) (z : (filteredQuotientSMul K x).X) (h : z ∈ (filteredQuotientSMul K x).F i) :
    ∃ v ∈ K.F i, (Submodule.Quotient.mk v : (filteredQuotientSMul K x).X) = z := by
  obtain ⟨v, hv, rfl⟩ := h; exact ⟨v, hv, rfl⟩
end

section
variable {A Δ : Type} [CommRing A] [Monoid Δ] {O : Type} [CommRing O] [Algebra O A] {K : ProfiniteCoefficientModule A Δ} {Yv : A} {Λ : Set A}
  (D : Pre O K Yv Λ)

def iota : (filteredQuotientSMul K Yv).X →+ K.X :=
  QuotientAddGroup.lift (LinearMap.range (LinearMap.lsmul A K.X Yv)).toAddSubgroup (D.E 0) fun v hv => by
    obtain ⟨w, rfl⟩ := hv; exact D.y0 w

theorem iota_mk (v : K.X) : iota D (Submodule.Quotient.mk v) = D.E 0 v := rfl

def coeffMapToQuotient (l : ℕ) : K.X →+ (filteredQuotientSMul K Yv).X := (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X Yv))).toAddMonoidHom.comp (D.E l)

theorem elq_eq_quotient_mk (l : ℕ) (v : K.X) : coeffMapToQuotient D l v = Submodule.Quotient.mk (D.E l v) := rfl

def toM : ModuleSplittingStatements.MData O K (filteredQuotientSMul K Yv) Yv Λ where
  el := coeffMapToQuotient D
  ι := iota D
  lamO := D.lamO
  elL l c hc v := by rw [elq_eq_quotient_mk, D.lin l c hc]; rfl
  ιL c hc z := by
    obtain ⟨v, rfl⟩ := mk_surj K Yv z
    exact D.lin 0 c hc v
  el0 a v := by
    obtain ⟨w, hw⟩ := D.e0 a v
    exact (Submodule.Quotient.eq _).2 ⟨w, hw.symm⟩
  elA l δ v := by rw [elq_eq_quotient_mk, D.act]; rfl
  ιA δ z := by
    obtain ⟨v, rfl⟩ := mk_surj K Yv z
    exact D.act 0 δ v
  elF l i := by
    obtain ⟨k, hk⟩ := D.fil l i
    exact ⟨k, fun v hv => mem_F K Yv i _ (hk v hv)⟩
  ιF i := by
    obtain ⟨k, hk⟩ := D.fil 0 i
    refine ⟨k, fun z hz => ?_⟩
    obtain ⟨v, hv, rfl⟩ := F_mem K Yv k z hz
    exact hk v hv
  zero z := by
    obtain ⟨v, rfl⟩ := mk_surj K Yv z
    exact mk_smul K Yv v
  sh l v := by rw [elq_eq_quotient_mk, elq_eq_quotient_mk, D.sh]
  con l z := by
    obtain ⟨v, rfl⟩ := mk_surj K Yv z
    rw [iota_mk, elq_eq_quotient_mk, D.con]
    by_cases hl : l = 0
    · rw [if_pos hl]
      obtain ⟨w, hw⟩ := D.id0 v
      exact ((Submodule.Quotient.eq (LinearMap.range (LinearMap.lsmul A K.X Yv))).2 ⟨w, hw.symm⟩).trans (if_pos hl).symm
    · rw [if_neg hl]; exact (Submodule.Quotient.mk_zero _).trans (if_neg hl).symm
  sum i := by
    obtain ⟨k, hk⟩ := D.sum i
    exact ⟨k, hk⟩
end

section
variable {A Δ : Type} [CommRing A] [Monoid Δ] {O : Type} [CommRing O] [Algebra O A] {K : ProfiniteCoefficientModule A Δ} {Yv : A} {Λ : Set A}
  (D : Pre O K Yv Λ) (c : A) (hc : c ∈ Λ)

def QuotientCoefficientMap (l : ℕ) : (filteredQuotientSMul K c).X →+ (filteredQuotientSMul K c).X :=
  QuotientAddGroup.map (LinearMap.range (LinearMap.lsmul A K.X c)).toAddSubgroup
    (LinearMap.range (LinearMap.lsmul A K.X c)).toAddSubgroup (D.E l) fun v hv => by
      obtain ⟨w, rfl⟩ := hv; exact ⟨D.E l w, (D.lin l c hc w).symm⟩

theorem eq_mk (l : ℕ) (v : K.X) : QuotientCoefficientMap D c hc l (Submodule.Quotient.mk v) = Submodule.Quotient.mk (D.E l v) := rfl

theorem eq_mkQ (l : ℕ) (v : K.X) : QuotientCoefficientMap D c hc l (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X c)) v) =
    Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X c)) (D.E l v) := rfl

def down : Pre O (filteredQuotientSMul K c) Yv Λ where
  E := QuotientCoefficientMap D c hc
  lamO := D.lamO
  lin l a ha z := by
    obtain ⟨v, rfl⟩ := mk_surj K c z
    exact congrArg (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X c))) (D.lin l a ha v)
  act l δ z := by
    obtain ⟨v, rfl⟩ := mk_surj K c z
    exact congrArg (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X c))) (D.act l δ v)
  fil l i := by
    obtain ⟨k, hk⟩ := D.fil l i
    refine ⟨k, fun z hz => ?_⟩
    obtain ⟨v, hv, rfl⟩ := F_mem K c k z hz
    exact mem_F K c i _ (hk v hv)
  sh l z := by
    obtain ⟨v, rfl⟩ := mk_surj K c z
    exact congrArg (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X c))) (D.sh l v)
  con l z := by
    obtain ⟨v, rfl⟩ := mk_surj K c z
    have h := congrArg (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X c))) (D.con l v)
    by_cases hl : l = 0
    · rw [if_pos hl] at h; exact h.trans (if_pos hl).symm
    · rw [if_neg hl, map_zero] at h; exact h.trans (if_neg hl).symm
  y0 z := by
    obtain ⟨v, rfl⟩ := mk_surj K c z
    exact (congrArg (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X c))) (D.y0 v)).trans (map_zero _)
  e0 a z := by
    obtain ⟨v, rfl⟩ := mk_surj K c z
    obtain ⟨w, hw⟩ := D.e0 a v
    refine ⟨Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X c)) w, ?_⟩
    have h := congrArg (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X c))) hw
    rw [map_sub, LinearMap.map_smul (Submodule.mkQ _) a, LinearMap.map_smul (Submodule.mkQ _) Yv] at h
    exact h
  id0 z := by
    obtain ⟨v, rfl⟩ := mk_surj K c z
    obtain ⟨w, hw⟩ := D.id0 v
    refine ⟨Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X c)) w, ?_⟩
    have h := congrArg (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A K.X c))) hw
    rw [map_sub, LinearMap.map_smul (Submodule.mkQ _) Yv] at h
    exact h
  sum i := by
    obtain ⟨k, hk⟩ := D.sum i
    refine ⟨k, fun z => ?_⟩
    obtain ⟨v, rfl⟩ := mk_surj K c z
    refine ⟨⟨_, (hk v).1, (map_smul _ _ _)⟩, ⟨_, (hk v).2, ?_⟩⟩
    rw [map_sub, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [map_smul]; rfl

def descendAlongList : ∀ (cs : List A) {K : ProfiniteCoefficientModule A Δ}, (∀ c ∈ cs, c ∈ Λ) → Pre O K Yv Λ → Pre O (cs.foldl filteredQuotientSMul K) Yv Λ
  | [], _, _, D => D
  | c :: cs, _, h, D => descendAlongList cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) (down D c (h c List.mem_cons_self))
end
end QuotientModuleSplitting
namespace QuotientModuleSplitting
open ChangeOfWeight
open scoped TensorProduct
section
variable {O A₀ A Γ σ : Type} [CommRing O] [CommRing A₀] [CommRing A] [Algebra O A₀] [Algebra O A] [Group Γ]
  {U : Ultrafilter ℕ} {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] (φ : PowerSeries A₀ ≃ₐ[O] A)
  (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) (n : ℕ)

def Gd : Set (MvPolynomial σ (TensorExtensionRing O A (R₀ n))) :=
  {p | ∃ p₀ ∈ ModuleSplittingStatements.ScalarSubring σ 𝒳 (Set.range fun a => φ (PowerSeries.C a)) n, ∃ p₁, p = p₀ + 𝒳.al σ (φ PowerSeries.X) n * p₁}

theorem goodPolynomials_add_mem {p q} (hp : p ∈ Gd (σ := σ) φ 𝒳 n) (hq : q ∈ Gd φ 𝒳 n) : p + q ∈ Gd φ 𝒳 n := by
  obtain ⟨p₀, hp₀, p₁, rfl⟩ := hp
  obtain ⟨q₀, hq₀, q₁, rfl⟩ := hq
  exact ⟨p₀ + q₀, add_mem hp₀ hq₀, p₁ + q₁, by ring⟩

theorem goodPolynomials_mul_mem {p q} (hp : p ∈ Gd (σ := σ) φ 𝒳 n) (hq : q ∈ ModuleSplittingStatements.ScalarSubring σ 𝒳 (Set.range fun a => φ (PowerSeries.C a)) n) :
    p * q ∈ Gd φ 𝒳 n := by
  obtain ⟨p₀, hp₀, p₁, rfl⟩ := hp
  exact ⟨p₀ * q, mul_mem hp₀ hq, p₁ * q, by ring⟩

theorem good_base_case {p} (hp : p ∈ ModuleSplittingStatements.ScalarSubring σ 𝒳 (Set.range fun a => φ (PowerSeries.C a)) n) : p ∈ Gd φ 𝒳 n :=
  ⟨p, hp, 0, by ring⟩

theorem inl_S (x : R₀ n) : MvPolynomial.C (TensorExtensionRing.inl O A (R₀ n) x) ∈ ModuleSplittingStatements.ScalarSubring σ 𝒳 (Set.range fun a => φ (PowerSeries.C a)) n :=
  Subring.subset_closure (Or.inl ⟨Pi.single (M := fun m => MvPolynomial σ (R₀ m)) n (MvPolynomial.C x), by simp [piPolynomialInclusion]⟩)

theorem C_inr_mem_generatedSubring (hs : ∀ n, 𝒳.s n = TensorExtensionRing.inr O A (R₀ n)) (c : A₀) : MvPolynomial.C (TensorExtensionRing.inr O A (R₀ n) (φ (PowerSeries.C c))) ∈
    ModuleSplittingStatements.ScalarSubring σ 𝒳 (Set.range fun a => φ (PowerSeries.C a)) n :=
  Subring.subset_closure (Or.inr ⟨_, ⟨c, rfl⟩, by simp [PrimeToPFunctor.al, hs]⟩)

theorem X_S (i : σ) : (MvPolynomial.X i : MvPolynomial σ (TensorExtensionRing O A (R₀ n))) ∈ ModuleSplittingStatements.ScalarSubring σ 𝒳 (Set.range fun a => φ (PowerSeries.C a)) n :=
  Subring.subset_closure (Or.inl ⟨Pi.single (M := fun m => MvPolynomial σ (R₀ m)) n (MvPolynomial.X i), by simp [piPolynomialInclusion]⟩)

theorem cRE (hs : ∀ n, 𝒳.s n = TensorExtensionRing.inr O A (R₀ n)) (r : TensorExtensionRing O A (R₀ n)) : MvPolynomial.C (σ := σ) r ∈ Gd φ 𝒳 n := by
  refine TensorProduct.induction_on (motive := fun r : R₀ n ⊗[O] A => MvPolynomial.C (σ := σ) (r : TensorExtensionRing O A (R₀ n)) ∈ Gd φ 𝒳 n) r ?_ ?_ ?_
  · exact good_base_case φ 𝒳 n (by rw [map_zero]; exact zero_mem _)
  · intro x a
    obtain ⟨ψ, rfl⟩ := φ.surjective a
    have key : ψ = PowerSeries.C (PowerSeries.constantCoeff ψ) + PowerSeries.X * PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) ψ) := by
      conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const ψ]
      ring
    refine ⟨MvPolynomial.C (TensorExtensionRing.inl O A (R₀ n) x) * MvPolynomial.C (TensorExtensionRing.inr O A (R₀ n) (φ (PowerSeries.C (PowerSeries.constantCoeff ψ)))),
      mul_mem (inl_S φ 𝒳 n x) (C_inr_mem_generatedSubring φ 𝒳 n hs _),
      MvPolynomial.C (TensorExtensionRing.inl O A (R₀ n) x * TensorExtensionRing.inr O A (R₀ n) (φ (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) ψ))), ?_⟩
    show _ = _ + MvPolynomial.C (𝒳.s n (φ PowerSeries.X)) * _
    rw [hs, ← map_mul, ← map_mul, ← map_add]
    congr 1
    show (x ⊗ₜ[O] φ ψ : R₀ n ⊗[O] A) = ((x ⊗ₜ[O] (1 : A)) * ((1 : R₀ n) ⊗ₜ[O] φ (PowerSeries.C (PowerSeries.constantCoeff ψ))) +
      ((1 : R₀ n) ⊗ₜ[O] φ PowerSeries.X) * ((x ⊗ₜ[O] (1 : A)) * ((1 : R₀ n) ⊗ₜ[O] φ (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) ψ))) : R₀ n ⊗[O] A)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← TensorProduct.tmul_add]
    congr 1
    conv_lhs => rw [key]
    rw [map_add, map_mul]
  · intro p q hp hq
    have := goodPolynomials_add_mem φ 𝒳 n hp hq
    exact (show MvPolynomial.C (σ := σ) ((p + q : R₀ n ⊗[O] A) : TensorExtensionRing O A (R₀ n)) =
      MvPolynomial.C (p : TensorExtensionRing O A (R₀ n)) + MvPolynomial.C (q : TensorExtensionRing O A (R₀ n)) from map_add _ _ _) ▸ this
end

theorem spl : ModuleSplittingStatements.PowerSeriesRingSplitting := by
  intro O A₀ A Γ σ _ _ _ _ _ _ U R₀ _ _ φ 𝒳 hs b
  have h : ∀ n (p : MvPolynomial σ (TensorExtensionRing O A (R₀ n))), p ∈ Gd φ 𝒳 n := fun n p => by
    induction p using MvPolynomial.induction_on with
    | C r => exact cRE φ 𝒳 n hs r
    | add p q hp hq => exact goodPolynomials_add_mem φ 𝒳 n hp hq
    | mul_X p i hp => exact goodPolynomials_mul_mem φ 𝒳 n hp (X_S φ 𝒳 n i)
  choose b₀ hb₀ b₁ hb₁ using fun n => h n (b n)
  exact ⟨b₀, b₁, hb₀, funext fun n => by rw [hb₁ n]; rfl⟩
end QuotientModuleSplitting
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PowerSeriesCoefficientExtraction
open ChangeOfWeight IsLocalRing PowerSeries
section
variable {O A₀ A : Type} [CommRing O] [CommRing A₀] [CommRing A] [Algebra O A₀] [Algebra O A] (φ : PowerSeries A₀ ≃ₐ[O] A)

def ConstantOfCoeff (l : ℕ) : A →+ A where
  toFun a := φ (C (coeff l (φ.symm a)))
  map_zero' := by simp
  map_add' a b := by simp

theorem Ek_apply₂ (l : ℕ) (a : A) : ConstantOfCoeff φ l a = φ (C (coeff l (φ.symm a))) := rfl

def auxiliaryTransform (a : A) : A := φ (mk fun k => coeff (k + 1) (φ.symm a))

theorem Ek_C_mul (l : ℕ) (c : A₀) (a : A) : ConstantOfCoeff φ l (φ (C c) * a) = φ (C c) * ConstantOfCoeff φ l a := by
  rw [Ek_apply₂, Ek_apply₂, map_mul, AlgEquiv.symm_apply_apply, coeff_C_mul, map_mul, map_mul]

theorem Ek_succ_X_mul (l : ℕ) (a : A) : ConstantOfCoeff φ (l + 1) (φ X * a) = ConstantOfCoeff φ l a := by
  rw [Ek_apply₂, Ek_apply₂, map_mul, AlgEquiv.symm_apply_apply, coeff_succ_X_mul]

theorem coeffProj_zero_X_mul (a : A) : ConstantOfCoeff φ 0 (φ X * a) = 0 := by
  rw [Ek_apply₂, map_mul, AlgEquiv.symm_apply_apply, coeff_zero_X_mul, map_zero, map_zero]

theorem Ek_C_eq_ite (l : ℕ) (c : A₀) : ConstantOfCoeff φ l (φ (C c)) = if l = 0 then φ (C c) else 0 := by
  rw [Ek_apply₂, AlgEquiv.symm_apply_apply, coeff_C]
  split_ifs <;> simp

theorem Ek_Ek_zero (l : ℕ) (a : A) : ConstantOfCoeff φ l (ConstantOfCoeff φ 0 a) = if l = 0 then ConstantOfCoeff φ 0 a else 0 := Ek_C_eq_ite φ l _

theorem coeffProj_zero_coeffProj (l : ℕ) (a : A) : ConstantOfCoeff φ 0 (ConstantOfCoeff φ l a) = ConstantOfCoeff φ l a := by
  rw [show ConstantOfCoeff φ l a = φ (C (coeff l (φ.symm a))) from rfl, Ek_C_eq_ite, if_pos rfl]

theorem split (a : A) : a = ConstantOfCoeff φ 0 a + φ X * auxiliaryTransform φ a := by
  conv_lhs => rw [← φ.apply_symm_apply a, eq_X_mul_shift_add_const (φ.symm a)]
  rw [map_add, map_mul, add_comm, Ek_apply₂, coeff_zero_eq_constantCoeff_apply]; rfl

theorem Ek_shf_eq_succ (l : ℕ) (a : A) : ConstantOfCoeff φ l (auxiliaryTransform φ a) = ConstantOfCoeff φ (l + 1) a := by
  rw [Ek_apply₂, Ek_apply₂, auxiliaryTransform, AlgEquiv.symm_apply_apply, coeff_mk]

theorem coeffProj_zero_map_mul (a b : A) : ConstantOfCoeff φ 0 (a * b) = ConstantOfCoeff φ 0 a * ConstantOfCoeff φ 0 b := by
  rw [Ek_apply₂, Ek_apply₂, Ek_apply₂, map_mul, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_mul]

theorem coeffProj_mul_eq_sum_antidiagonal (l : ℕ) (a b : A) : ConstantOfCoeff φ l (a * b) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal l, ConstantOfCoeff φ p.1 a * ConstantOfCoeff φ p.2 b := by
  rw [Ek_apply₂, map_mul, coeff_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_mul, map_mul]; rfl

theorem algebraMap_eq_map_C_algebraMap (o : O) : algebraMap O A o = φ (C (algebraMap O A₀ o)) := by
  rw [← φ.commutes o, PowerSeries.algebraMap_apply]

theorem Ek_iterate_shf (k : ℕ) : ∀ (l : ℕ) (a : A), ConstantOfCoeff φ l ((auxiliaryTransform φ)^[k] a) = ConstantOfCoeff φ (l + k) a := by
  induction k with
  | zero => intro l a; rfl
  | succ k ih => intro l a; rw [Function.iterate_succ_apply, ih, Ek_shf_eq_succ]; rfl

theorem sub_sum_X_pow_mul_Ek (k : ℕ) (a : A) : a - ∑ l ∈ Finset.range k, φ X ^ l * ConstantOfCoeff φ l a = φ X ^ k * (auxiliaryTransform φ)^[k] a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, Function.iterate_succ_apply', show ConstantOfCoeff φ k a = ConstantOfCoeff φ 0 ((auxiliaryTransform φ)^[k] a) by
      rw [Ek_iterate_shf, zero_add]]
    have hs := split φ ((auxiliaryTransform φ)^[k] a)
    linear_combination (φ X ^ k) * hs

section
variable [IsLocalRing A]
theorem Y_mem : φ X ∈ maximalIdeal A := by
  refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_
  obtain ⟨b, hb⟩ := (hu.map φ.symm.toMonoidHom).exists_right_inv
  have h := congrArg constantCoeff hb
  rw [map_mul, map_one] at h
  have h0 : (0 : A₀) = 1 := by
    rw [← h]; simp [show φ.symm.toMonoidHom (φ X) = X from φ.symm_apply_apply X]
  apply one_ne_zero (α := A)
  rw [← map_one φ, ← map_one (C (R := A₀)), ← h0, map_zero, map_zero]

theorem coeffProj_zero_mem_maximalIdeal (a : A) (ha : a ∈ maximalIdeal A) : ConstantOfCoeff φ 0 a ∈ maximalIdeal A := by
  have h := split φ a
  rw [eq_sub_of_add_eq h.symm]
  exact sub_mem ha (Ideal.mul_mem_right _ _ (Y_mem φ))

theorem Ek_mem_maximalIdeal_pow (r : ℕ) : ∀ a ∈ maximalIdeal A ^ r, ∀ l, ConstantOfCoeff φ l a ∈ maximalIdeal A ^ (r - l) := by
  induction r with
  | zero => intro a _ l; rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]; trivial
  | succ r ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy l => ?_) (fun x y hx hy l => ?_)
    · rw [coeffProj_mul_eq_sum_antidiagonal]
      refine Ideal.sum_mem _ fun p hp => ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      by_cases hq : p.2 = 0
      · have h2 : ConstantOfCoeff φ p.2 y ∈ maximalIdeal A := hq ▸ coeffProj_zero_mem_maximalIdeal φ y hy
        have := Ideal.mul_mem_mul (ih x hx p.1) h2
        rw [← pow_succ] at this
        exact Ideal.pow_le_pow_right (by omega) this
      · exact Ideal.pow_le_pow_right (by omega) (Ideal.mul_mem_right _ _ (ih x hx p.1))
    · rw [map_add]; exact add_mem (hx l) (hy l)
end
end
end PowerSeriesCoefficientExtraction
namespace PowerSeriesCoefficientExtraction
open ChangeOfWeight IsLocalRing PowerSeries
open PowerSeriesCoefficientExtraction
section
variable {O B₀ A₀ A Mo Δ : Type} [CommRing O] [CommRing B₀] [CommRing A₀] [CommRing A]
  [Algebra O A₀] [Algebra O A] [Monoid Δ] (φ : PowerSeries A₀ ≃ₐ[O] A) {M : ProfiniteCoefficientModule A Δ}
  (e : M.X ≃ₗ[A] (↥(Set.univ : Set Mo) → A))

def CoordinatewiseCoefficientMap (l : ℕ) : M.X →+ M.X where
  toFun v := e.symm fun j => ConstantOfCoeff φ l (e v j)
  map_zero' := by simp; rfl
  map_add' v w := by rw [← map_add]; congr 1; funext j; simp

theorem EM_v (l : ℕ) (v : M.X) (j : ↥(Set.univ : Set Mo)) : e (CoordinatewiseCoefficientMap φ e l v) j = ConstantOfCoeff φ l (e v j) := by simp [CoordinatewiseCoefficientMap]

theorem e_sum {ι : Type} (s : Finset ι) (g : ι → M.X) (j : ↥(Set.univ : Set Mo)) : e (∑ l ∈ s, g l) j = ∑ l ∈ s, e (g l) j := by
  rw [map_sum, Finset.sum_apply]
end

section
variable {O B₀ A₀ A Mo Δ : Type} [CommRing O] [CommRing B₀] [CommRing A₀] [CommRing A] [IsLocalRing A]
  [Algebra O A₀] [Algebra O A] [Monoid Δ] (φ : PowerSeries A₀ ≃ₐ[O] A) {M : ProfiniteCoefficientModule A Δ}
  (e : M.X ≃ₗ[A] (↥(Set.univ : Set Mo) → A)) {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ} (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f₀ : B₀ →+* A₀)

theorem Ek_C_pow_mul (l r : ℕ) (c : A₀) (a : A) : ConstantOfCoeff φ l (φ (PowerSeries.C c) ^ r * a) = φ (PowerSeries.C c) ^ r * ConstantOfCoeff φ l a := by
  rw [← map_pow, ← map_pow, Ek_C_mul]

theorem EM_act (hG : CompleteLocalCoefficient A (φ (PowerSeries.C (f₀ ϖ))))
    (he2 : ∀ δ μ (j : ↥(Set.univ : Set Mo)) (r : ℕ) (T : Finset ↥(Set.univ : Set Mo)),
      (∀ l : ↥(Set.univ : Set Mo), deg l ≤ deg j + C * r → l ∈ T) →
      ((φ : PowerSeries A₀ →+* A).comp (PowerSeries.C.comp f₀)) ϖ ^ r ∣
        e (M.act δ μ) j - ∑ l ∈ T, ((φ : PowerSeries A₀ →+* A).comp (PowerSeries.C.comp f₀)) (𝔞.a δ j l) * e μ l)
    (l : ℕ) (δ : Δ) (v : M.X) : CoordinatewiseCoefficientMap φ e l (M.act δ v) = M.act δ (CoordinatewiseCoefficientMap φ e l v) := by
  haveI := hG.noe
  apply e.injective; funext j
  rw [← sub_eq_zero]
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) (maximalIdeal.isMaximal A).ne_top
  rw [← Ideal.mem_bot, ← hK, Submodule.mem_iInf]
  intro r
  let T : Finset ↥(Set.univ : Set Mo) := ((𝔞.fin (deg j + C * r)).preimage Subtype.val_injective.injOn).toFinset
  have hT : ∀ l' : ↥(Set.univ : Set Mo), deg l' ≤ deg j + C * r → l' ∈ T := fun l' h => by simp [T, h]
  obtain ⟨t, ht⟩ := he2 δ v j r T hT
  obtain ⟨t', ht'⟩ := he2 δ (CoordinatewiseCoefficientMap φ e l v) j r T hT
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe] at ht ht'
  have h1 : e (CoordinatewiseCoefficientMap φ e l (M.act δ v)) j = φ (PowerSeries.C (f₀ ϖ)) ^ r * ConstantOfCoeff φ l t +
      ∑ l' ∈ T, φ (PowerSeries.C (f₀ (𝔞.a δ j l'))) * ConstantOfCoeff φ l (e v l') := by
    rw [EM_v, show e (M.act δ v) j = φ (PowerSeries.C (f₀ ϖ)) ^ r * t +
      ∑ l' ∈ T, φ (PowerSeries.C (f₀ (𝔞.a δ j l'))) * e v l' by rw [← ht]; ring, map_add, Ek_C_pow_mul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun l' _ => Ek_C_mul φ l _ _)
  have h2 : e (M.act δ (CoordinatewiseCoefficientMap φ e l v)) j = φ (PowerSeries.C (f₀ ϖ)) ^ r * t' +
      ∑ l' ∈ T, φ (PowerSeries.C (f₀ (𝔞.a δ j l'))) * ConstantOfCoeff φ l (e v l') := by
    rw [← Finset.sum_congr rfl fun (l' : ↥(Set.univ : Set Mo)) _ => congrArg (φ (PowerSeries.C (f₀ (𝔞.a δ j l'))) * ·) (EM_v φ e l v l'), ← ht']; ring
  rw [h1, h2, show ∀ a b c : A, a * b + c - (a * t' + c) = a * (b - t') from fun a b c => by ring]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hG.mem r)
end
end PowerSeriesCoefficientExtraction
namespace PowerSeriesCoefficientExtraction
open ChangeOfWeight IsLocalRing PowerSeries
open PowerSeriesCoefficientExtraction PowerSeriesCoefficientExtraction
section
variable {O B₀ A₀ A Mo Δ : Type} [CommRing O] [CommRing B₀] [CommRing A₀] [CommRing A] [IsLocalRing A]
  [Algebra O A₀] [Algebra O A] [Monoid Δ] (φ : PowerSeries A₀ ≃ₐ[O] A) {M : ProfiniteCoefficientModule A Δ}
  (e : M.X ≃ₗ[A] (↥(Set.univ : Set Mo) → A)) {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ} (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f₀ : B₀ →+* A₀)
  (he1 : ∀ i μ, μ ∈ M.F i ↔ ∀ j : ↥(Set.univ : Set Mo), e μ j ∈ maximalIdeal A ^ ((i - deg j) / C))
  (he2 : ∀ δ μ (j : ↥(Set.univ : Set Mo)) (r : ℕ) (T : Finset ↥(Set.univ : Set Mo)),
      (∀ l : ↥(Set.univ : Set Mo), deg l ≤ deg j + C * r → l ∈ T) →
      ((φ : PowerSeries A₀ →+* A).comp (PowerSeries.C.comp f₀)) ϖ ^ r ∣
        e (M.act δ μ) j - ∑ l ∈ T, ((φ : PowerSeries A₀ →+* A).comp (PowerSeries.C.comp f₀)) (𝔞.a δ j l) * e μ l)
  (hG : CompleteLocalCoefficient A (φ (PowerSeries.C (f₀ ϖ))))

theorem exp_le (i d l : ℕ) (hC : 0 < C) : (i - d) / C ≤ (i + C * l - d) / C - l := by
  by_cases hd : d ≤ i
  · rw [show i + C * l - d = (i - d) + C * l by omega, Nat.add_mul_div_left _ _ hC]; omega
  · rw [show i - d = 0 by omega, Nat.zero_div]; exact Nat.zero_le _

def monomialModuleCoefficientData : QuotientModuleSplitting.Pre O M (φ X) (Set.range fun a => φ (PowerSeries.C a)) where
  E := CoordinatewiseCoefficientMap φ e
  lamO o := ⟨algebraMap O A₀ o, (algebraMap_eq_map_C_algebraMap φ o).symm⟩
  lin l c hc v := by
    obtain ⟨c₀, rfl⟩ := hc
    refine e.injective (funext fun j => ?_)
    rw [EM_v, map_smul, Pi.smul_apply, smul_eq_mul, Ek_C_mul, map_smul, Pi.smul_apply, smul_eq_mul, EM_v]
  act l δ v := EM_act φ e 𝔞 f₀ hG he2 l δ v
  fil l i := ⟨i + C * l, fun v hv => (he1 i _).2 fun j => by
    rw [EM_v]
    exact Ideal.pow_le_pow_right (exp_le i _ l 𝔞.pos) (Ek_mem_maximalIdeal_pow φ _ _ ((he1 _ v).1 hv j) l)⟩
  sh l v := e.injective (funext fun j => by rw [EM_v, map_smul, Pi.smul_apply, smul_eq_mul, Ek_succ_X_mul, EM_v])
  con l v := e.injective (funext fun j => by
    rw [EM_v, EM_v, Ek_Ek_zero]
    split_ifs
    · rw [EM_v]
    · simp)
  y0 v := e.injective (funext fun j => by rw [EM_v, map_smul, Pi.smul_apply, smul_eq_mul, coeffProj_zero_X_mul, map_zero]; rfl)
  e0 a v := ⟨e.symm fun j => -(auxiliaryTransform φ a * ConstantOfCoeff φ 0 (e v j)), e.injective (funext fun j => by
    simp only [map_sub, Pi.sub_apply, map_smul, Pi.smul_apply, smul_eq_mul, EM_v, LinearEquiv.apply_symm_apply, coeffProj_zero_map_mul]
    linear_combination (-(ConstantOfCoeff φ 0 (e v j))) * split φ a)⟩
  id0 v := ⟨e.symm fun j => -(auxiliaryTransform φ (e v j)), e.injective (funext fun j => by
    simp only [map_sub, Pi.sub_apply, map_smul, Pi.smul_apply, smul_eq_mul, EM_v, LinearEquiv.apply_symm_apply]
    linear_combination (-1 : A) * split φ (e v j))⟩
  sum i := ⟨i, fun v => ⟨(he1 i _).2 fun j => by
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      exact Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Y_mem φ) i)),
    (he1 i _).2 fun j => by
      rw [map_sub, Pi.sub_apply, e_sum, Finset.sum_congr rfl fun l _ => show e (φ X ^ l • CoordinatewiseCoefficientMap φ e 0 (CoordinatewiseCoefficientMap φ e l v)) j =
        φ X ^ l * ConstantOfCoeff φ l (e v j) by rw [map_smul, Pi.smul_apply, smul_eq_mul, EM_v, EM_v, coeffProj_zero_coeffProj], sub_sum_X_pow_mul_Ek]
      exact Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Y_mem φ) i))⟩⟩
end

theorem modP_holds : ModuleSplittingStatements.ModP := by
  intro O B₀ A₀ A Mo Δ _ _ _ _ _ _ _ _ φ ϖ deg C 𝔞 f₀ M xs hG hM
  obtain ⟨e, he1, he2⟩ := hM
  exact ⟨QuotientModuleSplitting.toM (QuotientModuleSplitting.descendAlongList _ (fun c hc => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hc; exact ⟨x, rfl⟩) (monomialModuleCoefficientData φ e 𝔞 f₀ he1 he2 hG))⟩
end PowerSeriesCoefficientExtraction
end Classicality
end
end
section

namespace Classicality
theorem powOfE_holds : T.PowOfE := ModuleSplittingStatements.asm TowerPowerSeriesStructure.towerOfModuleDatum_holds PowerSeriesCoefficientExtraction.modP_holds QuotientModuleSplitting.spl
end Classicality

end
