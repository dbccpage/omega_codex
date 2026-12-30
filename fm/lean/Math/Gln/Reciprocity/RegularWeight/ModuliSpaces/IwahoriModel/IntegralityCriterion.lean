import Mathlib
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GaloisRingAutomorphism
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.ModelsOverTrait
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
section
set_option linter.unusedSectionVars false
open Polynomial
noncomputable section
namespace IwahoriModel.PointLiftGluing

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

abbrev awayInverse (s : B) : Localization.Away s := IsLocalization.Away.invSelf s

abbrev adjoinAwayInverse (A : Type) [CommRing A] [Algebra A B] (s : B) : Subalgebra A (Localization.Away s) :=
  Algebra.adjoin A {awayInverse s}

def awayInverseInAdjoin (A : Type) [CommRing A] [Algebra A B] (s : B) : adjoinAwayInverse A s :=
  ⟨awayInverse s, Algebra.self_mem_adjoin_singleton A _⟩

theorem isIntegral_of_isUnit_tInvS (s : B) (h : IsUnit (awayInverseInAdjoin A s)) : IsIntegral A s := by
  obtain ⟨u, hu⟩ := h.exists_left_inv
  have hu' : (u : Localization.Away s) * awayInverse s = 1 := congrArg Subtype.val hu
  have hu2 : (u : Localization.Away s) ∈ (aeval (awayInverse s) : A[X] →ₐ[A] _).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact u.2
  obtain ⟨p, hp⟩ := hu2
  set S : Localization.Away s := algebraMap B _ s
  have hSt : S * awayInverse s = 1 := IsLocalization.Away.mul_invSelf s
  have hpS : aeval (awayInverse s) p = S := by
    rw [show aeval (awayInverse s) p = u from hp]; calc (u : Localization.Away s) = u * (awayInverse s * S) := by rw [mul_comm (awayInverse s), hSt, mul_one]
      _ = S := by rw [← mul_assoc, hu', one_mul]
  set n := p.natDegree
  let _ : Invertible (awayInverse s) := ⟨S, hSt, by rw [mul_comm]; exact hSt⟩
  have hr : eval₂ (algebraMap A _) S (reflect n p) * awayInverse s ^ n = eval₂ (algebraMap A _) (awayInverse s) p :=
    eval₂_reflect_mul_pow (algebraMap A _) (awayInverse s) n p le_rfl
  have hq : algebraMap B (Localization.Away s) (aeval s (X ^ (n + 1) - reflect n p)) = 0 := by
    rw [← aeval_algebraMap_apply, map_sub, map_pow, aeval_X]
    have e : aeval S (reflect n p) = S ^ n * S := by
      rw [aeval_def]
      calc eval₂ (algebraMap A _) S (reflect n p)
          = eval₂ (algebraMap A _) S (reflect n p) * awayInverse s ^ n * S ^ n := by
            rw [mul_assoc, ← mul_pow, mul_comm (awayInverse s) S, hSt, one_pow, mul_one]
        _ = S ^ n * S := by rw [hr, ← aeval_def, hpS, mul_comm]
    rw [e, pow_succ, sub_self]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s) _ _).1 hq
  refine ⟨X ^ m * (X ^ (n + 1) - reflect n p), ?_, ?_⟩
  · refine (monic_X_pow m).mul (monic_X_pow_sub ?_)
    exact (degree_le_of_natDegree_le (n := n) (natDegree_reflect_le.trans (max_le le_rfl le_rfl))).trans_lt
      (by exact_mod_cast Nat.lt_succ_self n)
  · rw [eval₂_mul, eval₂_X_pow]; rw [← aeval_def]; simpa [aeval_def] using hm

theorem exists_max (s : B) (h : ¬ IsIntegral A s) : ∃ 𝔪 : Ideal (adjoinAwayInverse A s), 𝔪.IsMaximal ∧ awayInverseInAdjoin A s ∈ 𝔪 := by
  obtain ⟨𝔪, h1, h2⟩ := Ideal.exists_le_maximal (Ideal.span {awayInverseInAdjoin A s}) (by
    rw [Ne, Ideal.span_singleton_eq_top]; exact fun hu => h (isIntegral_of_isUnit_tInvS s hu))
  exact ⟨𝔪, h1, h2 (Ideal.subset_span rfl)⟩

end IwahoriModel.PointLiftGluing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain IsLocalRing
open IwahoriModel (Rank)
noncomputable section
namespace IwahoriModel.PointLiftGluing
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
variable [Rank]

variable {k : Fld} [NumberField k] {w : Pl k} {Z Y : SmallScheme₃} {f : Z ⟶ Sp (LocalizedIntegers w)} {g : Y ⟶ Sp k} {j : Y ⟶ Z}

theorem aff_case (hsl : UnitaryShimuraModels.SpecialPointIsReduction) [hft : LocallyOfFiniteType f] (hn : IsIntegrallyClosedInGenericFibre f)
    (hpb : IsPullback j g f (spectrumMap₂ (LocalizedIntegers.toK w))) (U : Z.Opens) (hU : IsAffineOpen U) (s : Γ(Y, j ⁻¹ᵁ U))
    (H : ∀ (v : Over k w) (y : Pts f v.toO) (x : Sp Qb ⟶ Y) h, ⊤ ≤ y.1 ⁻¹ᵁ U →
      x ≫ j = spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 → evQ x h s ∈ (ClosureValuationRing.toQ v.P).range) :
    ∃ s₀ : Γ(Z, U), j.app U s₀ = s := by
  haveI := UnitaryShimuraModels.GenericFibreUniqueness.localRing_dvr w
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
  letI : Algebra Γ(Z, U) Γ(Y, j ⁻¹ᵁ U) := (j.app U).hom.toAlgebra
  haveI hloc := loc_aff hpb U hU ϖ hϖ
  have hic : IsIntegrallyClosedIn Γ(Z, U) Γ(Y, j ⁻¹ᵁ U) := hn U hU ϖ hϖ.ne_zero _
  by_contra hne
  have hni : ¬ IsIntegral Γ(Z, U) s := fun hi => hne (by
    obtain ⟨a, ha⟩ := hic.isIntegral_iff.1 hi; exact ⟨a, ha⟩)
  obtain ⟨⟨a₀, _, m, rfl⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (constantSection f U ϖ)) s
  simp only at hs
  let A := Γ(Z, U)
  let A' := adjoinAwayInverse A s
  letI : Algebra (LocalizedIntegers w) A := ((f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom).toAlgebra
  letI : Algebra (LocalizedIntegers w) A' := ((algebraMap A A').comp (algebraMap (LocalizedIntegers w) A)).toAlgebra
  haveI : IsScalarTower (LocalizedIntegers w) A A' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType (LocalizedIntegers w) A := by
    have h1 := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f hft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
    exact RingHom.FiniteType.comp h1 (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).commRingCatIsoToRingEquiv.symm.surjective)
  haveI : Algebra.FiniteType A A' := .adjoin_of_finite (Set.finite_singleton _)
  haveI : Algebra.FiniteType (LocalizedIntegers w) A' := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨𝔪, h𝔪, ht𝔪⟩ := exists_max s hni
  have hrel : awayInverseInAdjoin A s * algebraMap A A' a₀ = algebraMap A A' (constantSection f U ϖ) ^ m := by
    apply Subtype.ext
    change awayInverse s * algebraMap A (Localization.Away s) a₀ = (algebraMap A (Localization.Away s) (constantSection f U ϖ)) ^ m
    have e1 := congrArg (algebraMap Γ(Y, j ⁻¹ᵁ U) (Localization.Away s)) hs
    rw [map_mul, map_pow, map_pow] at e1
    rw [IsScalarTower.algebraMap_apply A Γ(Y, j ⁻¹ᵁ U) (Localization.Away s),
      IsScalarTower.algebraMap_apply A Γ(Y, j ⁻¹ᵁ U) (Localization.Away s) (constantSection f U ϖ), ← e1, ← mul_assoc,
      mul_comm (awayInverse s), IsLocalization.Away.mul_invSelf, one_mul]
  have hϖm : algebraMap (LocalizedIntegers w) A' ϖ ∈ 𝔪 := by
    apply h𝔪.isPrime.mem_of_pow_mem m
    change algebraMap A A' (constantSection f U ϖ) ^ m ∈ 𝔪
    rw [← hrel]; exact 𝔪.mul_mem_right _ ht𝔪
  have hunit : IsUnit (algebraMap A Γ(Y, j ⁻¹ᵁ U) (constantSection f U ϖ)) := IsLocalization.Away.algebraMap_isUnit _
  have htf : ∀ a : LocalizedIntegers w, a ≠ 0 → algebraMap (LocalizedIntegers w) A' a ∈ nonZeroDivisors A' := by
    intro a ha
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    have hu : IsUnit ((algebraMap (LocalizedIntegers w) A' (u * ϖ ^ n) : A') : Localization.Away s) := by
      change IsUnit (algebraMap A (Localization.Away s) (algebraMap (LocalizedIntegers w) A (u * ϖ ^ n)))
      rw [IsScalarTower.algebraMap_apply A Γ(Y, j ⁻¹ᵁ U) (Localization.Away s)]
      refine IsUnit.map _ ?_
      rw [map_mul, map_pow, map_mul, map_pow]
      exact ((u.isUnit.map _).map _).mul (hunit.pow n)
    exact comap_nonZeroDivisors_le_of_injective (f := A'.val) Subtype.val_injective hu.mem_nonZeroDivisors
  obtain ⟨v, φ, hφ, hmax⟩ := lift_pt hsl w A' htf 𝔪 ϖ hϖ.ne_zero hϖm
  let ψ : A →+* ClosureValuationRing v.P := φ.comp (algebraMap A A')
  have hψ : ∀ a, ψ (constantSection f U a) = v.toO a := fun a => RingHom.congr_fun hφ a
  obtain ⟨y, x, h, hyU, hxj, hev⟩ := pt_aff hpb U hU v ψ hψ
  obtain ⟨c, hc⟩ := H v y x h hyU hxj
  have hϖ0 : ClosureValuationRing.toQ v.P (v.toO ϖ) ≠ 0 := by
    rw [← RingHom.comp_apply, UnitaryShimuraModels.GenericFibreUniqueness.toQ_comp_toO₂]; intro h0
    exact hϖ.ne_zero ((algebraMap k Qb).injective.comp (UnitaryShimuraModels.GenericFibreUniqueness.toK_injective₃ w) (h0.trans (by simp)))
  have e2 : evQ x h (j.app U a₀) = evQ x h s * evQ x h (j.app U (constantSection f U ϖ)) ^ m := by
    rw [evalAtPoint_eq_evRing, evalAtPoint_eq_evRing, evalAtPoint_eq_evRing, ← map_pow, ← map_mul]; congr 1
    rw [← map_pow]; exact hs.symm
  rw [hev, hev, hψ, ← hc] at e2
  have e3 : φ (awayInverseInAdjoin A s) * ψ a₀ = ψ (constantSection f U ϖ) ^ m := by
    simp only [ψ, RingHom.comp_apply, ← map_mul, ← map_pow, hrel]
  have e4 : ClosureValuationRing.toQ v.P (c * φ (awayInverseInAdjoin A s)) = 1 := by
    have := congrArg (ClosureValuationRing.toQ v.P) e3
    rw [map_mul, map_pow, e2, hψ] at this
    rw [map_mul]
    have hp : (ClosureValuationRing.toQ v.P (v.toO ϖ)) ^ m ≠ 0 := pow_ne_zero _ hϖ0
    apply mul_right_cancel₀ hp
    linear_combination this
  have e5 : c * φ (awayInverseInAdjoin A s) = 1 := UnitaryShimuraModels.GenericFibreUniqueness.toQ_inj v.P (by rw [e4, map_one])
  haveI := h𝔪
  exact (mem_maximalIdeal _).1 (hmax _ ht𝔪) (IsUnit.of_mul_eq_one c (by rw [mul_comm]; exact e5))

end IwahoriModel.PointLiftGluing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open IwahoriModel (Rank)
noncomputable section
namespace IwahoriModel
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
variable [Rank]

theorem IwahoriLevelModel₂.intCrit (hsl : UnitaryShimuraModels.SpecialPointIsReduction) : IntCrit := by
  intro k _ w Z Y f g j U s _ hft hn hpb H
  have hinj : ∀ V : Z.Opens, IsAffineOpen V → Function.Injective (j.app V) := by
    intro V hV
    haveI := UnitaryShimuraModels.GenericFibreUniqueness.localRing_dvr w
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
    letI := (j.app V).hom.toAlgebra
    haveI := PointLiftGluing.loc_aff hpb V hV ϖ hϖ
    haveI := hn V hV ϖ hϖ.ne_zero Γ(Y, j ⁻¹ᵁ V)
    exact IsIntegralClosure.algebraMap_injective Γ(Z, V) Γ(Z, V) Γ(Y, j ⁻¹ᵁ V)
  refine PointLiftGluing.glue hinj U s fun V hVU hV => PointLiftGluing.aff_case hsl hn hpb V hV _ ?_
  intro v y x h hyV hxj
  have hU : ⊤ ≤ x ⁻¹ᵁ (j ⁻¹ᵁ U) := h.trans (x.preimage_mono (j.preimage_mono hVU))
  rw [PointLiftGluing.evalAtPoint_presheaf_map x hU (j.preimage_mono hVU) h]
  exact H v y x hU (hyV.trans (y.1.preimage_mono hVU)) hxj

end IwahoriModel
end
end
