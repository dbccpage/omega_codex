import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField WeierstrassCurve IsLocalRing

noncomputable section
namespace DeRhamReciprocity.F.IntegerRingReduction
variable {F : Fld}

abbrev ιF (F : Fld) : 𝓞 F →+* Qb := (algebraMap Zb Qb).comp (algebraMap (𝓞 F) Zb)

theorem ιF_mem (x : 𝓞 F) : ιF F x ∈ F := ((x : F)).2

def toO {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) : 𝓞 F →+* O :=
  (ιF F).codRestrict O.toSubring fun x => (hO (algebraMap (𝓞 F) Zb x)).1

theorem coe_toValuationSubring {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) (x : 𝓞 F) :
    ((toO hO x : O) : Qb) = ιF F x := rfl

theorem le_one {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) (x : 𝓞 F) :
    O.valuation (ιF F x) ≤ 1 := (O.valuation_le_one_iff _).2 (hO (algebraMap (𝓞 F) Zb x)).1

theorem lt_one {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) (x : 𝓞 F) :
    O.valuation (ιF F x) < 1 ↔ x ∈ P.under (𝓞 F) :=
  ((hO (algebraMap (𝓞 F) Zb x)).2).symm.trans Ideal.mem_comap.symm

def jr {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) : 𝓞 F ⧸ P.under (𝓞 F) →+* ResidueField O :=
  Ideal.Quotient.lift _ ((residue O).comp (toO hO)) fun a ha => by
    rw [RingHom.comp_apply, residue_eq_zero_iff]
    exact (O.valuation_lt_one_iff _).2 ((lt_one hO a).2 ha)

theorem residueEmbedding_mk {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) (x : 𝓞 F) :
    jr hO (Ideal.Quotient.mk _ x) = EllipticTateModule.rs O (ιF F x) := by
  have h : ιF F x ∈ O := (hO (algebraMap (𝓞 F) Zb x)).1
  simp only [jr, Ideal.Quotient.lift_mk, RingHom.comp_apply]
  unfold EllipticTateModule.rs
  split_ifs with h'
  · rfl
  · exact absurd h h'

end DeRhamReciprocity.F.IntegerRingReduction
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField WeierstrassCurve IsLocalRing
open DeRhamReciprocity.F.IntegerRingReduction

noncomputable section
namespace DeRhamReciprocity.F.GoodMultiplicativeReduction
variable {F : Fld}

theorem good [NumberField F] (V : WeierstrassCurve (𝓞 F)) (P : Ideal Zb) (hP : P.IsMaximal)
    (hΔ : V.Δ ∉ P.under (𝓞 F)) (k : Type) [Field k] (π : 𝓞 F →+* k) (hπ : Function.Surjective π)
    (hk : RingHom.ker π = P.under (𝓞 F)) :
    EllipticTateModule.GoodAt F (V.map (ιF F)) P ((Nat.card k : ℤ) + 1 - Nat.card (EllipticTateModule.Pt (V.map π))) := by
  obtain ⟨O, hO⟩ := EllipticTateModule.LocalGoodReductionComparison.exO P hP
  have := hP
  letI := Ideal.Quotient.field (P.under (𝓞 F))
  have : Finite (𝓞 F ⧸ P.under (𝓞 F)) := Ideal.finiteQuotientOfFreeOfNeBot _
    (Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField F))
  let e : k ≃+* 𝓞 F ⧸ P.under (𝓞 F) :=
    (RingHom.quotientKerEquivOfSurjective hπ).symm.trans (Ideal.quotEquivOfEq hk)
  have he : ∀ x, e (π x) = Ideal.Quotient.mk _ x := fun x => by
    simp only [e, RingEquiv.trans_apply]
    rw [show (RingHom.quotientKerEquivOfSurjective hπ).symm (π x) = Ideal.Quotient.mk _ x from
      (RingEquiv.symm_apply_eq _).2 rfl]
    rfl
  have : Finite k := Finite.of_equiv _ e.symm.toEquiv
  let j : k →+* ResidueField O := (jr hO).comp e.toRingHom
  have hj : ∀ x, j (π x) = EllipticTateModule.rs O (ιF F x) := fun x => by
    simp only [j, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, he, residueEmbedding_mk]
  refine ⟨O, 1, (V.map π).map j, hO, ⟨F.one_mem, F.zero_mem, F.zero_mem, F.zero_mem⟩, ?_, ?_⟩
  · rw [one_smul]
    refine ⟨EllipticTateModule.LocalGoodReductionComparison.rd, ⟨le_one hO _, le_one hO _, le_one hO _, le_one hO _, le_one hO _, ?_⟩, ?_⟩
    · rw [map_Δ]
      exact le_antisymm (le_one hO _) (not_lt.1 fun h => hΔ ((lt_one hO _).1 h))
    · ext <;> simp [hj]
  · have hq : EllipticTateModule.normOfPlaceUnder F P = Nat.card k := Nat.card_congr e.toEquiv.symm
    rw [EllipticTateModule.T.trF, hq, ← EllipticTateModule.LocalGoodReductionComparison.card_points_eq_card_frobenius_fixed (RingHom.id k) j Function.surjective_id, map_id]

theorem mult (V : WeierstrassCurve (𝓞 F)) (P : Ideal Zb) (hP : P.IsMaximal)
    (hc : V.c₄ ∉ P.under (𝓞 F)) (hΔ : V.Δ ∈ P.under (𝓞 F)) (h0 : (V.map (ιF F)).Δ ≠ 0) :
    ¬ TotallyRealModularity.IsJIntegralAt (V.map (ιF F)) P := fun h => by
  obtain ⟨O, hO⟩ := EllipticTateModule.LocalGoodReductionComparison.exO P hP
  have h1 := (O.valuation_le_one_iff _).2 (h O hO)
  have h2 : O.valuation (ιF F V.c₄) = 1 := le_antisymm (le_one hO _) (not_lt.1 fun h => hc ((lt_one hO _).1 h))
  have h3 : O.valuation (ιF F V.Δ) < 1 := (lt_one hO _).2 hΔ
  rw [map_c₄, map_Δ] at h1
  rw [map_Δ] at h0
  have e : ιF F V.c₄ ^ 3 = (ιF F V.c₄ ^ 3 / ιF F V.Δ) * ιF F V.Δ := (div_mul_cancel₀ _ h0).symm
  have : O.valuation (ιF F V.c₄ ^ 3) < 1 := by
    rw [e, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right h1 zero_le h3
  rw [map_pow, h2, one_pow] at this
  exact lt_irrefl _ this

end DeRhamReciprocity.F.GoodMultiplicativeReduction
end
end
