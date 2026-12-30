import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.GenericPointSpecialisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteMorphismPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.NearbyCycles
section
open IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericDenseCutDown

theorem genDenseH (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
    [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
    (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι] (hι : 𝒪.subtype.comp ι = algebraMap O Ω)
    (A : Type) [CommRing A] [Algebra O A] [Algebra.FiniteType O A] (χ : A →+* ResidueField 𝒪)
    (hχ : χ.comp (algebraMap O A) = (residue 𝒪).comp ι) (𝔭 : Ideal A) (h𝔭 : 𝔭.IsPrime)
    (hle : 𝔭 ≤ RingHom.ker χ) (hc : 𝔭.comap (algebraMap O A) = ⊥) (h : A) (hh : h ∉ 𝔭) :
    ∃ 𝔭' : Ideal A, 𝔭'.IsPrime ∧ 𝔭' ≤ RingHom.ker χ ∧ 𝔭'.comap (algebraMap O A) = ⊥ ∧ h ∉ 𝔭' ∧
      Algebra.IsAlgebraic O (A ⧸ 𝔭') := by
  have hN : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing O A
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let S : Set (Ideal A) := {q | q.IsPrime ∧ q ≤ RingHom.ker χ ∧ q.comap (algebraMap O A) = ⊥ ∧ h ∉ q}
  obtain ⟨P, ⟨hPp, hPle, hPc, hPh⟩, hPmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A) S ⟨𝔭, h𝔭, hle, hc, hh⟩
  refine ⟨P, hPp, hPle, hPc, hPh, ?_⟩
  let f : A ⧸ P →+* ResidueField 𝒪 := Ideal.Quotient.lift P χ (fun a ha => hPle ha)
  have hf : f.comp (algebraMap O (A ⧸ P)) = (residue 𝒪).comp ι := by
    ext a
    exact RingHom.congr_fun hχ a
  have hinj : Function.Injective (algebraMap O (A ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [IsScalarTower.algebraMap_apply O A (A ⧸ P), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at ha
    have : a ∈ Ideal.comap (algebraMap O A) P := ha
    rwa [hPc, Ideal.mem_bot] at this
  have hmax := UnitaryShimuraModels.SpecialisationLifting.ker_isMaximal 𝒪 ι hι f hf
  have hϖ0 : algebraMap O (A ⧸ P) ϖ ≠ 0 := fun h => hϖ.ne_zero (hinj (by simpa using h))
  have hh0 : Ideal.Quotient.mk P h ≠ 0 := fun h0 => hPh (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hϖk : algebraMap O (A ⧸ P) ϖ ∈ RingHom.ker f := by
    rw [RingHom.mem_ker]
    have h1 : f (algebraMap O (A ⧸ P) ϖ) = residue 𝒪 (ι ϖ) := RingHom.congr_fun hf ϖ
    rw [h1, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    exact fun h => hϖ.not_isUnit (isUnit_of_map_unit ι ϖ h)
  refine UnitaryShimuraModels.SpecialisationLifting.isAlgebraic_of_isolated hinj ϖ hϖ (RingHom.ker f) ?_
  by_contra hmin
  have : IsNoetherianRing (A ⧸ P) := inferInstance
  have hmin' : RingHom.ker f ∉ (Ideal.span {algebraMap O (A ⧸ P) ϖ * Ideal.Quotient.mk P h}).minimalPrimes := by
    intro hm
    apply hmin
    refine ⟨⟨hmax.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr hϖk⟩, fun q hq hqm => hm.2 ⟨hq.1, ?_⟩ hqm⟩
    exact (Ideal.span_singleton_le_iff_mem q).mpr
      (q.mul_mem_right _ ((Ideal.span_singleton_le_iff_mem q).mp hq.2))
  obtain ⟨r, hrp, hrm, hr0, hrϖ⟩ := UnitaryShimuraModels.SpecialisationLifting.exists_prime_not_mem (RingHom.ker f) _
    (mul_ne_zero hϖ0 hh0) (Ideal.mul_mem_right _ _ hϖk) hmin'
  have hrϖ' : algebraMap O (A ⧸ P) ϖ ∉ r := fun h' => hrϖ (r.mul_mem_right _ h')
  have hrh : Ideal.Quotient.mk P h ∉ r := fun h' => hrϖ (r.mul_mem_left _ h')
  have hJ : r.comap (algebraMap O (A ⧸ P)) = ⊥ := by
    by_contra hne
    have hJp : (r.comap (algebraMap O (A ⧸ P))).IsPrime := Ideal.comap_isPrime _ _
    have hJm := hJp.isMaximal hne
    have : ϖ ∈ r.comap (algebraMap O (A ⧸ P)) := by
      rw [IsLocalRing.eq_maximalIdeal hJm]
      exact (mem_maximalIdeal _).mpr hϖ.not_isUnit
    exact hrϖ' this
  have hmem : r.comap (Ideal.Quotient.mk P) ∈ S := by
    refine ⟨Ideal.comap_isPrime _ _, fun a ha => ?_, ?_, hrh⟩
    · exact hrm ha
    · rw [Ideal.comap_comap]
      exact hJ
  refine hPmax _ hmem (lt_of_le_of_ne (fun a ha => ?_) fun h => hr0 ?_)
  · have : Ideal.Quotient.mk P a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    show Ideal.Quotient.mk P a ∈ r
    rw [this]; exact r.zero_mem
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ r.comap (Ideal.Quotient.mk P) := hx
    rw [← h] at ha
    exact (Ideal.mem_bot).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr ha)

end GenericDenseCutDown
end NearbyCycles
end
end
section
open NumberField IsLocalRing
open scoped nonZeroDivisors
noncomputable section
namespace NearbyCycles
namespace ValuationSubringConstruction

theorem twoSum (L : Type) [Field L] [NumberField L] (x : L) :
    ∃ r₁ r₂ r₃ r₄ : 𝓞 L, (r₁ : L) + (r₄ : L) = 1 ∧ (r₁ : L) * x = r₂ ∧ (r₃ : L) * x = r₄ := by
  let I : FractionalIdeal (𝓞 L)⁰ L :=
    FractionalIdeal.spanSingleton _ 1 ⊔ FractionalIdeal.spanSingleton _ x
  have h1I : (1 : L) ∈ I := by
    show (1 : L) ∈ ((I : Submodule (𝓞 L) L))
    rw [FractionalIdeal.coe_sup]
    exact Submodule.mem_sup_left (by rw [FractionalIdeal.coe_spanSingleton]; exact Submodule.mem_span_singleton_self 1)
  have hxI : x ∈ I := by
    show x ∈ ((I : Submodule (𝓞 L) L))
    rw [FractionalIdeal.coe_sup]
    exact Submodule.mem_sup_right (by rw [FractionalIdeal.coe_spanSingleton]; exact Submodule.mem_span_singleton_self x)
  have hI0 : I ≠ 0 := by
    intro h; rw [h] at h1I
    exact one_ne_zero ((FractionalIdeal.mem_zero_iff _).mp h1I)
  have hmul : I * I⁻¹ = 1 := mul_inv_cancel₀ hI0
  have h1 : (1 : L) ∈ ((I * I⁻¹ : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) := by
    rw [hmul]; exact FractionalIdeal.one_mem_one _
  rw [FractionalIdeal.coe_mul, FractionalIdeal.coe_sup, FractionalIdeal.coe_spanSingleton,
    FractionalIdeal.coe_spanSingleton, Submodule.sup_mul, Submodule.mem_sup] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_span_singleton_mul.mp ha
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_span_singleton_mul.mp hb
  have hu' : u ∈ I⁻¹ := hu
  have hv' : v ∈ I⁻¹ := hv
  rw [FractionalIdeal.mem_inv_iff hI0] at hu' hv'
  obtain ⟨r₁, e₁⟩ := (FractionalIdeal.mem_one_iff _).mp (hu' 1 h1I)
  obtain ⟨r₂, e₂⟩ := (FractionalIdeal.mem_one_iff _).mp (hu' x hxI)
  obtain ⟨r₃, e₃⟩ := (FractionalIdeal.mem_one_iff _).mp (hv' 1 h1I)
  obtain ⟨r₄, e₄⟩ := (FractionalIdeal.mem_one_iff _).mp (hv' x hxI)
  have e₁' : (r₁ : L) = u := by rw [← mul_one u]; exact e₁
  have e₃' : (r₃ : L) = v := by rw [← mul_one v]; exact e₃
  refine ⟨r₁, r₂, r₃, r₄, ?_, ?_, ?_⟩
  · have e₄' : (r₄ : L) = v * x := e₄
    rw [e₁', e₄', ← hab, one_mul, mul_comm v x]
  · rw [e₁']; exact e₂.symm
  · rw [e₃']; exact e₄.symm


section
variable {O K : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [Field K] [CharZero K]
  [Algebra.IsAlgebraic ℚ K] [Algebra O K] [IsFractionRing O K] [IsIntegrallyClosed O]

omit [IsDomain O] [IsLocalRing O] [CharZero K] [Algebra.IsAlgebraic ℚ K] in
theorem intMem {y : K} (hy : IsIntegral ℤ y) : ∃ a : O, algebraMap O K a = y :=
  IsIntegrallyClosed.isIntegral_iff.mp (hy.tower_top)

variable (K) in
abbrev adjoinElement₂ (y : K) : IntermediateField ℚ K := IntermediateField.adjoin ℚ {y}

instance finiteDimensional_nfld (y : K) : FiniteDimensional ℚ (adjoinElement₂ K y) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)

instance numberField_nfld (y : K) : NumberField (adjoinElement₂ K y) := ⟨⟩

omit [Algebra.IsAlgebraic ℚ K] in
theorem isIntegral_coe_ringOfIntegers (L : IntermediateField ℚ K) (r : 𝓞 L) : IsIntegral ℤ ((r : L) : K) :=
  (RingOfIntegers.isIntegral_coe r).algebraMap

variable (O) in
theorem valOr (y : K) : (∃ a : O, algebraMap O K a = y) ∨ (∃ a : O, algebraMap O K a = y⁻¹) := by
  obtain ⟨r₁, r₂, r₃, r₄, h14, h12, h34⟩ := twoSum (adjoinElement₂ K y) ⟨y, IntermediateField.mem_adjoin_simple_self ℚ y⟩
  obtain ⟨a₁, e₁⟩ := intMem (O := O) (isIntegral_coe_ringOfIntegers _ r₁)
  obtain ⟨a₂, e₂⟩ := intMem (O := O) (isIntegral_coe_ringOfIntegers _ r₂)
  obtain ⟨a₃, e₃⟩ := intMem (O := O) (isIntegral_coe_ringOfIntegers _ r₃)
  obtain ⟨a₄, e₄⟩ := intMem (O := O) (isIntegral_coe_ringOfIntegers _ r₄)
  have k14 : ((r₁ : adjoinElement₂ K y) : K) + ((r₄ : adjoinElement₂ K y) : K) = 1 := by
    have := congrArg Subtype.val h14; simpa using this
  have k12 : ((r₁ : adjoinElement₂ K y) : K) * y = ((r₂ : adjoinElement₂ K y) : K) := by
    have := congrArg Subtype.val h12; simpa using this
  have k34 : ((r₃ : adjoinElement₂ K y) : K) * y = ((r₄ : adjoinElement₂ K y) : K) := by
    have := congrArg Subtype.val h34; simpa using this
  have hinj := IsFractionRing.injective O K
  have hsum : a₁ + a₄ = 1 := hinj (by rw [map_add, map_one, e₁, e₄, k14])
  rcases isUnit_or_isUnit_of_add_one hsum with hu | hu
  · left
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    refine ⟨a₂ * b, ?_⟩
    have hb' : algebraMap O K a₁ * algebraMap O K b = 1 := by rw [← map_mul, hb, map_one]
    rw [map_mul, e₂, ← k12, ← e₁, mul_comm (algebraMap O K a₁) y, mul_assoc, hb', mul_one]
  · right
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, inv_zero, map_zero]⟩
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    refine ⟨a₃ * b, ?_⟩
    have hb' : algebraMap O K a₄ * algebraMap O K b = 1 := by rw [← map_mul, hb, map_one]
    have h3 : algebraMap O K a₃ = algebraMap O K a₄ * y⁻¹ := by
      rw [e₄, ← k34, ← e₃, mul_assoc, mul_inv_cancel₀ hy, mul_one]
    rw [map_mul, h3, mul_comm (algebraMap O K a₄) y⁻¹, mul_assoc, hb', mul_one]

variable (O K) in
def vsub : ValuationSubring K where
  toSubring := (algebraMap O K).range
  mem_or_inv_mem' y := (valOr O y).imp (fun ⟨a, h⟩ => ⟨a, h⟩) (fun ⟨a, h⟩ => ⟨a, h⟩)

theorem mem_vsub {y : K} : y ∈ vsub O K ↔ ∃ a : O, algebraMap O K a = y := Iff.rfl

end

end ValuationSubringConstruction
end NearbyCycles
end
end
section
open NumberField IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ExistsDiscreteValuationRing

section
variable {K : Type} [Field K] [CharZero K] (V : ValuationSubring K)
  (hint : ∀ y : K, IsIntegral ℤ y → y ∈ V) (L : IntermediateField ℚ K) [NumberField L]

def intHom : 𝓞 L →+* V := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict V.toSubring
  (fun r => hint _ (ValuationSubringConstruction.isIntegral_coe_ringOfIntegers L r))

omit [NumberField L] in
theorem intHom_val (r : 𝓞 L) : ((intHom V hint L r : V) : K) = ((r : L) : K) := rfl

omit [NumberField L] in
theorem intHom_inj : Function.Injective (intHom V hint L) := by
  intro a b h
  have h' := congrArg (fun t : V => (t : K)) h
  simp only [intHom_val] at h'
  exact RingOfIntegers.coe_injective (Subtype.val_injective h')

theorem repr {y : K} (hyV : y ∈ V) (hyL : y ∈ L) :
    ∃ r s : 𝓞 L, IsUnit (intHom V hint L s) ∧ ((s : L) : K) * y = ((r : L) : K) := by
  obtain ⟨r₁, r₂, r₃, r₄, h14, h12, h34⟩ := ValuationSubringConstruction.twoSum L ⟨y, hyL⟩
  have k14 : ((r₁ : L) : K) + ((r₄ : L) : K) = 1 := by
    have := congrArg Subtype.val h14; simpa using this
  have k12 : ((r₁ : L) : K) * y = ((r₂ : L) : K) := by
    have := congrArg Subtype.val h12; simpa using this
  have k34 : ((r₃ : L) : K) * y = ((r₄ : L) : K) := by
    have := congrArg Subtype.val h34; simpa using this
  have hsum : intHom V hint L r₁ + intHom V hint L r₄ = 1 := Subtype.ext (by exact k14)
  rcases isUnit_or_isUnit_of_add_one hsum with hu | hu
  · exact ⟨r₂, r₁, hu, k12⟩
  · refine ⟨r₄, r₃, ?_, k34⟩
    have : intHom V hint L r₄ = intHom V hint L r₃ * ⟨y, hyV⟩ := Subtype.ext (by exact k34.symm)
    rw [this] at hu
    exact isUnit_of_mul_isUnit_left hu
end


section
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (V : ValuationSubring K)
  (hint : ∀ y : K, IsIntegral ℤ y → y ∈ V)

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
theorem isUnit_of_notMem_maximalIdeal {x : V} (h : x ∉ maximalIdeal V) : IsUnit x := by
  by_contra h'; exact h ((mem_maximalIdeal x).mpr h')

include hint in
theorem exists_discreteValuationRing_containing_finite (F : Finset K) (hF : ∀ y ∈ F, y ∈ V) (a : K) (haF : a ∈ F) (ha0 : a ≠ 0)
    (ham : (⟨a, hF a haF⟩ : V) ∈ maximalIdeal V) :
    ∃ (O₀ : Type) (_ : CommRing O₀) (_ : IsDomain O₀) (_ : IsDiscreteValuationRing O₀) (ι : O₀ →+* V),
      Function.Injective ι ∧ IsLocalHom ι ∧ ∀ y ∈ F, ∃ z, (ι z : K) = y := by
  let L := IntermediateField.adjoin ℚ (F : Set K)
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : NumberField L := ⟨⟩
  let j := intHom V hint L
  let q : Ideal (𝓞 L) := (maximalIdeal V).comap j
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have hcoe0 : ∀ s : 𝓞 L, IsUnit (j s) → ((s : L) : K) ≠ 0 := fun s hs h0 => by
    have : j s = 0 := Subtype.ext (by rw [intHom_val]; exact h0)
    rw [this] at hs; exact not_isUnit_zero hs
  obtain ⟨r, s, hs, hrs⟩ := repr V hint L (hF a haF) (IntermediateField.subset_adjoin ℚ _ haF)
  have hq : q ≠ ⊥ := by
    intro hq
    have hr : r ∈ q := by
      show j r ∈ maximalIdeal V
      have : j r = j s * ⟨a, hF a haF⟩ := Subtype.ext (by exact hrs.symm)
      rw [this]; exact Ideal.mul_mem_left _ _ ham
    rw [hq, Ideal.mem_bot] at hr
    rw [hr] at hrs
    exact mul_ne_zero (hcoe0 s hs) ha0 (by simpa using hrs)
  let O₀ := Localization.AtPrime q
  have : IsDiscreteValuationRing O₀ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) hq O₀
  have hg : ∀ y : q.primeCompl, IsUnit (j y) := fun y => isUnit_of_notMem_maximalIdeal V y.2
  let ι : O₀ →+* V := IsLocalization.lift hg
  have hια : ∀ t, ι (algebraMap (𝓞 L) O₀ t) = j t := IsLocalization.lift_eq hg
  have key : ∀ z : O₀, ∃ (r : 𝓞 L) (s : q.primeCompl), z * algebraMap (𝓞 L) O₀ s = algebraMap (𝓞 L) O₀ r := by
    intro z
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    exact ⟨r, s, IsLocalization.mk'_spec _ _ _⟩
  have key' : ∀ (z : O₀) (r : 𝓞 L) (s : q.primeCompl), z * algebraMap (𝓞 L) O₀ s = algebraMap (𝓞 L) O₀ r →
      ι z * j s = j r := fun z r s h => by rw [← hια, ← hια, ← map_mul, h]
  refine ⟨O₀, inferInstance, inferInstance, inferInstance, ι, ?_, ⟨fun z hz => ?_⟩, fun y hy => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, s, h⟩ := key z
    have h1 := key' z r s h
    rw [hz, zero_mul] at h1
    have hr : r = 0 := intHom_inj V hint L (by rw [← h1, map_zero])
    rw [hr, map_zero] at h
    exact (IsLocalization.map_units O₀ s).mul_left_eq_zero.mp h
  · obtain ⟨r, s, h⟩ := key z
    have h1 := key' z r s h
    have hr : r ∈ q.primeCompl := fun hr => (mem_maximalIdeal _).mp hr (h1 ▸ hz.mul (hg s))
    have hu : IsUnit (z * algebraMap (𝓞 L) O₀ s) := h ▸ IsLocalization.map_units O₀ ⟨r, hr⟩
    exact isUnit_of_mul_isUnit_left hu
  · obtain ⟨r, s, hs, hrs⟩ := repr V hint L (hF y hy) (IntermediateField.subset_adjoin ℚ _ hy)
    have hs' : s ∈ q.primeCompl := fun h => (mem_maximalIdeal _).mp h hs
    refine ⟨IsLocalization.mk' O₀ r ⟨s, hs'⟩, ?_⟩
    have h1 := key' _ r ⟨s, hs'⟩ (IsLocalization.mk'_spec _ _ _)
    have h2 : ((ι (IsLocalization.mk' O₀ r ⟨s, hs'⟩) : V) : K) * ((s : L) : K) = ((r : L) : K) :=
      congrArg (fun t : V => (t : K)) h1
    rw [← hrs, mul_comm ((s : L) : K) y] at h2
    exact mul_right_cancel₀ (hcoe0 s hs) h2
end

end ExistsDiscreteValuationRing
end NearbyCycles
end
end
section
open IsLocalRing
noncomputable section
namespace NearbyCycles
namespace AlgebraicityAndEvaluation

section
variable {K : Type} [Field K] (V : ValuationSubring K)

theorem gens {n : ℕ} (P : Ideal (MvPolynomial (Fin n) V)) :
    ∃ G : Finset (MvPolynomial (Fin n) V), (∀ g ∈ G, g ∈ P) ∧
      Ideal.map (MvPolynomial.map V.subtype) P ≤ Ideal.span ((MvPolynomial.map V.subtype) '' (G : Set _)) := by
  classical
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (Ideal.map (MvPolynomial.map V.subtype) P :
    Ideal (MvPolynomial (Fin n) K))
  have hts : (t : Set (MvPolynomial (Fin n) K)) ⊆
      (Submodule.span (MvPolynomial (Fin n) K) ((MvPolynomial.map V.subtype) '' (P : Set (MvPolynomial (Fin n) V))) :
        Set (MvPolynomial (Fin n) K)) := by
    intro x hx
    have : x ∈ Ideal.map (MvPolynomial.map V.subtype) P := ht ▸ Submodule.subset_span hx
    exact this
  obtain ⟨T, hT, htT⟩ := Submodule.subset_span_finite_of_subset_span hts
  obtain ⟨G, hGP, rfl⟩ := Finset.subset_set_image_iff.mp hT
  refine ⟨G, fun g hg => hGP hg, ?_⟩
  rw [← ht, Finset.coe_image] at *
  exact Submodule.span_le.mpr htT

theorem eval_map_subtype_eq_coe_eval {n : ℕ} (b : Fin n → V) (g : MvPolynomial (Fin n) V) :
    MvPolynomial.eval (V.subtype ∘ b) (MvPolynomial.map V.subtype g) = ((MvPolynomial.eval b g : V) : K) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left V.subtype (RingHom.id V) b g
  rw [RingHom.comp_id] at this
  exact this.symm

theorem isAlgK [CharZero K] [Algebra.IsAlgebraic ℚ K] (O₀ : Type) [CommRing O₀] [Algebra O₀ K] : Algebra.IsAlgebraic O₀ K := by
  have h0 : Function.Injective (algebraMap ℤ O₀) := by
    intro x y hxy
    have := congrArg (algebraMap O₀ K) hxy
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    simpa using this
  refine ⟨fun x => ?_⟩
  have hQ : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
  have hZ : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr hQ
  exact hZ.extendScalars h0
end

end AlgebraicityAndEvaluation
end NearbyCycles
end
end
section
open IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PolynomialPointLift

theorem polyLift {K : Type} [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (V : ValuationSubring K) (hint : ∀ y : K, IsIntegral ℤ y → y ∈ V) (a : V) (ha0 : a ≠ 0)
    (ham : a ∈ maximalIdeal V) {n : ℕ} (P : Ideal (MvPolynomial (Fin n) V)) [P.IsPrime]
    (hPc : P.comap MvPolynomial.C = ⊥) (ā : Fin n → ResidueField V)
    (hā : ∀ f ∈ P, MvPolynomial.eval ā (MvPolynomial.map (residue V) f) = 0)
    (H : MvPolynomial (Fin n) V) (hH : H ∉ P) :
    ∃ b : Fin n → V, (∀ f ∈ P, MvPolynomial.eval b f = 0) ∧ (∀ i, residue V (b i) = ā i) ∧
      MvPolynomial.eval b H ≠ 0 := by
  classical
  obtain ⟨G, hGP, hG⟩ := AlgebraicityAndEvaluation.gens V P
  let F : Finset K := insert (a : K) ((insert H G).biUnion fun g => g.coeffs.image Subtype.val)
  have hF : ∀ y ∈ F, y ∈ V := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact a.2
    · obtain ⟨g, -, hy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy
      exact c.2
  obtain ⟨O₀, _, _, _, ι, hιi, hιl, hιF⟩ := ExistsDiscreteValuationRing.exists_discreteValuationRing_containing_finite V hint F hF a (Finset.mem_insert_self _ _)
    (fun h => ha0 (Subtype.ext h)) ham
  have hlift : ∀ g ∈ insert H G, ∃ g₀ : MvPolynomial (Fin n) O₀, MvPolynomial.map ι g₀ = g := by
    intro g hg
    have : g ∈ Set.range (MvPolynomial.map ι : MvPolynomial (Fin n) O₀ →+* _) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨z, hz⟩ := hιF (c : K) (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ hc⟩))
      exact ⟨z, Subtype.ext hz⟩
    exact this
  obtain ⟨H₀, hH₀⟩ := hlift H (Finset.mem_insert_self _ _)
  let μ : MvPolynomial (Fin n) O₀ →+* MvPolynomial (Fin n) V := MvPolynomial.map ι
  let P₀ : Ideal (MvPolynomial (Fin n) O₀) := P.comap μ
  have : P₀.IsPrime := Ideal.comap_isPrime _ _
  let A₀ := MvPolynomial (Fin n) O₀ ⧸ P₀
  letI : Algebra O₀ K := (V.subtype.comp ι).toAlgebra
  have hinjK : Function.Injective (algebraMap O₀ K) := Subtype.val_injective.comp hιi
  have : FaithfulSMul O₀ K := (faithfulSMul_iff_algebraMap_injective O₀ K).mpr hinjK
  have : Algebra.IsAlgebraic O₀ K := AlgebraicityAndEvaluation.isAlgK O₀
  let χ₀ : A₀ →+* ResidueField V := Ideal.Quotient.lift P₀
    (MvPolynomial.eval₂Hom ((residue V).comp ι) ā) (fun F hF => by
      have := hā _ hF
      rw [MvPolynomial.map_map, MvPolynomial.eval_map] at this
      exact this)
  have hχ₀ : χ₀.comp (algebraMap O₀ A₀) = (residue V).comp ι := by
    ext c
    show MvPolynomial.eval₂Hom ((residue V).comp ι) ā (MvPolynomial.C c) = _
    simp
  have hinjA : Function.Injective (algebraMap O₀ A₀) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc' : MvPolynomial.C c ∈ P₀ := Ideal.Quotient.eq_zero_iff_mem.mp hc
    have hc'' : ι c ∈ P.comap MvPolynomial.C := by
      show MvPolynomial.C (ι c) ∈ P
      have : μ (MvPolynomial.C c) = MvPolynomial.C (ι c) := MvPolynomial.map_C _ _
      rw [← this]; exact hc'
    rw [hPc, Ideal.mem_bot] at hc''
    exact hιi (by rw [hc'', map_zero])
  have hcomap : (⊥ : Ideal A₀).comap (algebraMap O₀ A₀) = ⊥ := by
    ext c
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun h => hinjA (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
  have hh : Ideal.Quotient.mk P₀ H₀ ∉ (⊥ : Ideal A₀) := fun h => hH (by
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h
    rw [← hH₀]; exact h)
  obtain ⟨𝔭', h𝔭p, h𝔭le, h𝔭c, h𝔭h, h𝔭a⟩ := GenericDenseCutDown.genDenseH O₀ K V ι rfl A₀ χ₀ hχ₀ ⊥
    Ideal.isPrime_bot bot_le hcomap _ hh
  have := h𝔭p
  have hinj' : Function.Injective (algebraMap O₀ (A₀ ⧸ 𝔭')) := by
    rw [injective_iff_map_eq_zero]; intro r hr
    rw [IsScalarTower.algebraMap_apply O₀ A₀ (A₀ ⧸ 𝔭'), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at hr
    have : r ∈ 𝔭'.comap (algebraMap O₀ A₀) := hr
    rwa [h𝔭c, Ideal.mem_bot] at this
  let χ'' : A₀ ⧸ 𝔭' →+* ResidueField V := Ideal.Quotient.lift 𝔭' χ₀ (fun x hx => h𝔭le hx)
  obtain ⟨ψ, hψ1, hψ2⟩ := UnitaryShimuraModels.SpecialisationLifting.core O₀ K V ι hιi (A₀ ⧸ 𝔭') hinj' χ''
    (RingHom.ext fun r => RingHom.congr_fun hχ₀ r)
  let Ψ : MvPolynomial (Fin n) O₀ →+* V := ψ.comp ((Ideal.Quotient.mk 𝔭').comp (Ideal.Quotient.mk P₀))
  let b : Fin n → V := fun i => Ψ (MvPolynomial.X i)
  have hΨe : MvPolynomial.eval₂Hom ι b = Ψ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [MvPolynomial.eval₂Hom_C]
      exact (RingHom.congr_fun hψ1 c).symm
    · intro i; rw [MvPolynomial.eval₂Hom_X']
  have hΨ : ∀ F, MvPolynomial.eval b (μ F) = Ψ F := by
    intro F
    rw [MvPolynomial.eval_map, ← hΨe]; rfl
  have hΨ0 : ∀ F ∈ P₀, Ψ F = 0 := by
    intro F hF
    show ψ (Ideal.Quotient.mk 𝔭' (Ideal.Quotient.mk P₀ F)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hF, map_zero, map_zero]
  refine ⟨b, fun f hf => ?_, fun i => ?_, ?_⟩
  · have hev : ∀ g ∈ G, MvPolynomial.eval (V.subtype ∘ b) (MvPolynomial.map V.subtype g) = 0 := by
      intro g hg
      obtain ⟨g₀, hg₀⟩ := hlift g (Finset.mem_insert_of_mem hg)
      have hg₀P : g₀ ∈ P₀ := by
        show μ g₀ ∈ P
        rw [show μ g₀ = g from hg₀]; exact hGP g hg
      rw [AlgebraicityAndEvaluation.eval_map_subtype_eq_coe_eval, ← hg₀, show MvPolynomial.map ι g₀ = μ g₀ from rfl, hΨ, hΨ0 g₀ hg₀P]
      rfl
    have hle : Ideal.map (MvPolynomial.map V.subtype) P ≤
        RingHom.ker (MvPolynomial.eval (V.subtype ∘ b)) :=
      hG.trans (Ideal.span_le.mpr (by rintro _ ⟨g, hg, rfl⟩; exact hev g hg))
    have h1 := hle (Ideal.mem_map_of_mem _ hf)
    rw [RingHom.mem_ker, AlgebraicityAndEvaluation.eval_map_subtype_eq_coe_eval] at h1
    exact Subtype.ext h1
  · have := RingHom.congr_fun hψ2 (Ideal.Quotient.mk 𝔭' (Ideal.Quotient.mk P₀ (MvPolynomial.X i)))
    rw [RingHom.comp_apply] at this
    rw [show b i = ψ (Ideal.Quotient.mk 𝔭' (Ideal.Quotient.mk P₀ (MvPolynomial.X i))) from rfl, this]
    show MvPolynomial.eval₂Hom ((residue V).comp ι) ā (MvPolynomial.X i) = ā i
    rw [MvPolynomial.eval₂Hom_X']
  · rw [← hH₀, show MvPolynomial.map ι H₀ = μ H₀ from rfl, hΨ]
    intro h0
    have hne : Ideal.Quotient.mk 𝔭' (Ideal.Quotient.mk P₀ H₀) ≠ 0 :=
      fun h => h𝔭h (Ideal.Quotient.eq_zero_iff_mem.mp h)
    apply CompatibilityTheory.Ideal.comap_ne_bot_of_algebraic_mem hne (show _ ∈ RingHom.ker ψ from h0)
      (Algebra.IsAlgebraic.isAlgebraic (R := O₀) _)
    rw [RingHom.comap_ker, hψ1]
    exact (RingHom.injective_iff_ker_eq_bot ι).mp hιi

end PolynomialPointLift
end NearbyCycles
end
end
section
open IsLocalRing
noncomputable section
namespace NearbyCycles
namespace AffinePointLift

section
variable {O K : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [Field K] [IsAlgClosed K] [CharZero K]
  [Algebra.IsAlgebraic ℚ K] [Algebra O K] [IsFractionRing O K] [IsIntegrallyClosed O]

variable (O K) in
def imgHom : O →+* ValuationSubringConstruction.vsub O K where
  toFun a := ⟨algebraMap O K a, a, rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

variable (O K) in
def imgEquiv : O ≃+* ValuationSubringConstruction.vsub O K := RingEquiv.ofBijective (imgHom O K)
  ⟨fun x y h => IsFractionRing.injective O K (congrArg Subtype.val h),
   fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

omit [IsAlgClosed K] in
theorem imgEquiv_val (a : O) : ((imgEquiv O K a : ValuationSubringConstruction.vsub O K) : K) = algebraMap O K a := rfl

variable (K) in
include K in
theorem affLift (hO : ¬ IsField O) (B : Type) [CommRing B] [Algebra O B] [Algebra.FiniteType O B]
    (χ : B →+* ResidueField O) (hχ : χ.comp (algebraMap O B) = residue O) (𝔮 : Ideal B) [𝔮.IsPrime]
    (h𝔮 : 𝔮 ≤ RingHom.ker χ) (hc : 𝔮.comap (algebraMap O B) = ⊥) (h : B) (hh : h ∉ 𝔮) :
    ∃ ψ : B →+* O, ψ.comp (algebraMap O B) = RingHom.id O ∧ (residue O).comp ψ = χ ∧ ψ h ≠ 0 := by
  classical
  let V := ValuationSubringConstruction.vsub O K
  let e := imgEquiv O K
  have hint : ∀ y : K, IsIntegral ℤ y → y ∈ V := fun y hy => ValuationSubringConstruction.intMem hy
  obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h' => hO (isField_iff_maximalIdeal_eq.mpr h'))
  have ha0 : e x ≠ 0 := fun h' => hx0 (e.injective (by rw [h', map_zero]))
  have ham : e x ∈ maximalIdeal V := (mem_maximalIdeal _).mpr fun hu =>
    (mem_maximalIdeal x).mp hxm (by simpa using hu.map e.symm)
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType O B)
  let πV : MvPolynomial (Fin n) V →+* B := π.toRingHom.comp (MvPolynomial.map (e.symm : V →+* O))
  have hπV : Function.Surjective πV := hπ.comp (MvPolynomial.map_surjective _ e.symm.surjective)
  have hπC : ∀ c : V, πV (MvPolynomial.C c) = algebraMap O B (e.symm c) := by
    intro c
    show π (MvPolynomial.map (e.symm : V →+* O) (MvPolynomial.C c)) = _
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
  let P : Ideal (MvPolynomial (Fin n) V) := 𝔮.comap πV
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have hPc : P.comap MvPolynomial.C = ⊥ := by
    ext c
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    constructor
    · intro hc'
      have : e.symm c ∈ 𝔮.comap (algebraMap O B) := by
        show algebraMap O B (e.symm c) ∈ 𝔮
        rw [← hπC]; exact hc'
      rw [hc, Ideal.mem_bot] at this
      simpa using congrArg e this
    · rintro rfl; rw [map_zero]; exact P.zero_mem
  have : IsLocalHom (e : O →+* V) := inferInstance
  let Φ : MvPolynomial (Fin n) V →+* ResidueField V := (ResidueField.map (e : O →+* V)).comp (χ.comp πV)
  let ā : Fin n → ResidueField V := fun i => Φ (MvPolynomial.X i)
  have hΦC : ∀ c : V, Φ (MvPolynomial.C c) = residue V c := by
    intro c
    show ResidueField.map (e : O →+* V) (χ (πV (MvPolynomial.C c))) = _
    rw [hπC, ← RingHom.comp_apply χ, hχ, ResidueField.map_residue]
    simp
  have hΦ : MvPolynomial.eval₂Hom (residue V) ā = Φ :=
    MvPolynomial.ringHom_ext (fun c => by rw [MvPolynomial.eval₂Hom_C, hΦC]) (fun i => by
      rw [MvPolynomial.eval₂Hom_X'])
  have hā : ∀ f ∈ P, MvPolynomial.eval ā (MvPolynomial.map (residue V) f) = 0 := by
    intro f hf
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, hΦ]
    show ResidueField.map (e : O →+* V) (χ (πV f)) = 0
    rw [RingHom.mem_ker.mp (h𝔮 hf), map_zero]
  obtain ⟨H, rfl⟩ := hπV h
  obtain ⟨b, hb1, hb2, hb3⟩ := PolynomialPointLift.polyLift V hint (e x) ha0 ham P (by exact hPc) ā hā H hh
  let q : MvPolynomial (Fin n) V ⧸ RingHom.ker πV →+* V :=
    Ideal.Quotient.lift _ (MvPolynomial.eval b) (fun f hf => hb1 f (by
      show πV f ∈ 𝔮
      rw [RingHom.mem_ker.mp hf]; exact 𝔮.zero_mem))
  let ψ : B →+* O := (e.symm : V →+* O).comp (q.comp (RingHom.quotientKerEquivOfSurjective hπV).symm.toRingHom)
  have hψ : ∀ f, ψ (πV f) = e.symm (MvPolynomial.eval b f) := by
    intro f
    have : (RingHom.quotientKerEquivOfSurjective hπV).symm (πV f) = Ideal.Quotient.mk _ f := by
      rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk]
    show e.symm (q ((RingHom.quotientKerEquivOfSurjective hπV).symm (πV f))) = _
    rw [this]; rfl
  have hres : (residue V).comp (MvPolynomial.eval b) = Φ :=
    MvPolynomial.ringHom_ext (fun c => by rw [RingHom.comp_apply, MvPolynomial.eval_C, hΦC])
      (fun i => by rw [RingHom.comp_apply, MvPolynomial.eval_X, hb2])
  refine ⟨ψ, ?_, ?_, ?_⟩
  · ext r
    have : algebraMap O B r = πV (MvPolynomial.C (e r)) := by rw [hπC, RingEquiv.symm_apply_apply]
    rw [RingHom.comp_apply, this, hψ, MvPolynomial.eval_C, RingEquiv.symm_apply_apply]; rfl
  · ext y
    obtain ⟨f, rfl⟩ := hπV y
    rw [RingHom.comp_apply, hψ]
    apply (ResidueField.map (e : O →+* V)).injective
    rw [ResidueField.map_residue]
    have h1 := RingHom.congr_fun hres f
    rw [RingHom.comp_apply] at h1
    simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    rw [h1]; rfl
  · rw [hψ]
    intro h0
    exact hb3 (by simpa using congrArg e h0)
end

end AffinePointLift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles

theorem liftQ : PointLiftingOverAlgebraicNumbers := by
  intro O K _ _ _ _ _ _ hO A x U hU
  have tr : Trait O K := inferInstance
  have := tr.dom
  have := tr.fr
  have := tr.icl
  have := tr.cl
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  obtain ⟨ϖ, hϖm, hϖ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h' => hO (isField_iff_maximalIdeal_eq.mpr h'))
  obtain ⟨_, ⟨W, hW, rfl⟩, hpW, -⟩ := A.M.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (x.1.base (closedPoint (ResidueField O)))) isOpen_univ
  have hW' : IsAffineOpen W := hW
  let gB : Spec Γ(A.M, W) ⟶ Sp O := hW'.fromSpec ≫ A.f
  obtain ⟨φ, hφ⟩ := Spec.map_surjective gB
  let _ : Algebra O Γ(A.M, W) := φ.hom.toAlgebra
  have hg : specMapOfRingHom₂ (algebraMap O Γ(A.M, W)) = gB := hφ
  have hlft : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have : Algebra.FiniteType O Γ(A.M, W) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hlft
  have hzW : Set.range x.1.base ⊆ (W : Set A.M) := by
    rintro _ ⟨t, rfl⟩; rw [Subsingleton.elim t (closedPoint _)]; exact hpW
  let zW := IsOpenImmersion.lift (Scheme.Opens.ι (X := A.M) W) x.1 (by simpa using hzW)
  have hzW' : zW ≫ (Scheme.Opens.ι (X := A.M) W) = x.1 := IsOpenImmersion.lift_fac _ _ _
  let z' := zW ≫ hW'.isoSpec.hom
  have hz' : z' ≫ hW'.fromSpec = x.1 := by
    simp only [z', Category.assoc, hW'.isoSpec_hom_fromSpec, hzW']
  obtain ⟨χ', hχ'⟩ := Spec.map_surjective z'
  have hχ : χ'.hom.comp (algebraMap O Γ(A.M, W)) = residue O := by
    have : CommRingCat.ofHom (algebraMap O Γ(A.M, W)) ≫ χ' = CommRingCat.ofHom (residue O) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hχ']
      show z' ≫ specMapOfRingHom₂ (algebraMap O Γ(A.M, W)) = specMapOfRingHom₂ (residue O)
      rw [hg, ← Category.assoc, hz', x.2]
    exact congrArg CommRingCat.Hom.hom this
  let T : Set (PrimeSpectrum Γ(A.M, W)) := hW'.fromSpec.base ⁻¹' (U : Set A.M)
  have hgen : ∀ p : PrimeSpectrum Γ(A.M, W), p.asIdeal.comap (algebraMap O Γ(A.M, W)) = ⊥ ↔
      hW'.fromSpec.base p ∈ Set.range A.g.base := by
    intro p
    rw [GenericFibreRange₂.genFib hinj]
    have e2 : A.f.base (hW'.fromSpec.base p) = (specMapOfRingHom₂ (algebraMap O Γ(A.M, W))).base p := by rw [hg]; rfl
    rw [e2]; rfl
  have hd : Dense (T ∩ {p | p.asIdeal.comap (algebraMap O Γ(A.M, W)) = ⊥}) := by
    have h1 : Dense ((U : Set A.M) ∩ Set.range A.g.base) := hU.inter_of_isOpen_left A.dense U.isOpen
    have h2 := h1.preimage hW'.fromSpec.isOpenEmbedding.isOpenMap
    exact h2.mono (fun p hp => ⟨hp.1, (hgen p).mpr hp.2⟩)
  have ht : ∀ p : PrimeSpectrum Γ(A.M, W), p.asIdeal.comap (algebraMap O Γ(A.M, W)) = ⊥ ↔
      algebraMap O Γ(A.M, W) ϖ ∉ p.asIdeal := by
    intro p
    constructor
    · intro h hm
      have : ϖ ∈ p.asIdeal.comap (algebraMap O Γ(A.M, W)) := hm
      rw [h, Ideal.mem_bot] at this
      exact hϖ0 this
    · intro hn
      rcases tr.two _ (Ideal.comap_isPrime (algebraMap O Γ(A.M, W)) p.asIdeal) with h | h
      · exact h
      · exact absurd (show ϖ ∈ p.asIdeal.comap (algebraMap O Γ(A.M, W)) from h ▸ hϖm) hn
  have : (RingHom.ker χ'.hom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨𝔮, h𝔮p, h𝔮m, h𝔮c, h, hh, hD⟩ := PrimeBelowDenseGenericPoint.denseGen (O := O) (K := K) _ ht T
    (U.isOpen.preimage hW'.fromSpec.continuous) hd (RingHom.ker χ'.hom)
  have := h𝔮p
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := AffinePointLift.affLift K hO Γ(A.M, W) χ'.hom hχ 𝔮 h𝔮m h𝔮c h hh
  refine ⟨⟨Spec.map (CommRingCat.ofHom ψ) ≫ hW'.fromSpec, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc]
    change Spec.map (CommRingCat.ofHom ψ) ≫ gB = _
    rw [← hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ1, CommRingCat.ofHom_id, Spec.map_id]
  · apply Subtype.ext
    show specMapOfRingHom₂ (residue O) ≫ (Spec.map (CommRingCat.ofHom ψ) ≫ hW'.fromSpec) = x.1
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ2, CommRingCat.ofHom_hom, hχ', hz']
  · let pt := (specMapOfRingHom₂ (algebraMap O K) ≫ Spec.map (CommRingCat.ofHom ψ)).base (closedPoint K)
    have hpt : h ∉ pt.asIdeal := by
      intro hm
      have h1 : algebraMap O K (ψ h) ∈ maximalIdeal K := hm
      rw [maximalIdeal_eq_bot, Ideal.mem_bot] at h1
      exact hψ3 (hinj (by rw [h1, map_zero]))
    exact (hD pt hpt).1

end NearbyCycles
end
end
section
open EtaleCohomologyTheory
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ) {k : ℕ} [hΛ : Coef Λ l k]
include hΛ
theorem mdApi : ModelProperties Λ l := mdApi_of Λ l mdA (mdB mdA)
theorem gcExM : GcEx Λ l := gcEx mdA (mdB mdA)
end NearbyCycles
end
