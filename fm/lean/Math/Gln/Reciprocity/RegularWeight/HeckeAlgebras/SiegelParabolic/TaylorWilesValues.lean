import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section

namespace UnitaryCusps
namespace TaylorWilesVariableValues
open WeightedShifting

theorem filter_le_eq (m : ℕ) (k : Fin m) :
    (Finset.univ : Finset (Fin m)).filter (fun s => s ≤ k) = TameTaylorWilesSystems.firstS m (k.val + 1) := by
  unfold TameTaylorWilesSystems.firstS
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

theorem card_filter_le (m : ℕ) (k : Fin m) :
    ((Finset.univ : Finset (Fin m)).filter (fun s => s ≤ k)).card = k.val + 1 := by
  have : (Finset.univ : Finset (Fin m)).filter (fun s => s ≤ k) = Finset.Iic k := by
    ext s; simp
  rw [this, Fin.card_Iic]

theorem natCast_pow_eq_zero {l : ℕ} [Fact l.Prime] (E' : Cf l) (K : ℕ) : ((l : Trc E' K)) ^ K = 0 := by
  have h : mkT E' K (((l : OE E')) ^ K) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [map_pow, map_natCast] at h
  exact h

end TaylorWilesVariableValues
end UnitaryCusps

namespace WeightedShifting
namespace TwistedPointStatements

theorem peAlg_holds : TwistedPointValues := by
  intro L _ _ l m _ a δ₀ D A q V r E' hE K x t δ b2 hP hb2
  have hlin : ∀ o, x (C o) = mkT E' K (incO hE o) := hP.lin
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    simp only [twistedTaylorWilesHeckePoint, RingHom.comp_apply, twE, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inr,
      Sum.elim_inl, extendHeckePoint, eval₂Hom_X']
    exact hP.variableValueEq z
  · intro z
    simp only [twistedTaylorWilesHeckePoint, RingHom.comp_apply, twE, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inr,
      Sum.elim_inl, extendHeckePoint, map_mul, eval₂Hom_X', eval₂Hom_C, hlin, hP.up z]
    rw [Finset.prod_mul_distrib, Finset.prod_const, UnitaryCusps.TaylorWilesVariableValues.card_filter_le, UnitaryCusps.TaylorWilesVariableValues.filter_le_eq, map_mul, map_pow,
      Units.val_pow_eq_pow_val, map_pow, map_pow]
  · intro z
    simp only [twistedTaylorWilesHeckePoint, RingHom.comp_apply, twE, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inr,
      extendHeckePoint, map_mul, eval₂Hom_X', eval₂Hom_C, hlin, hb2 z]
    rw [Units.val_pow_eq_pow_val, map_pow, map_pow]
  · intro i
    obtain ⟨-, -, hd, -⟩ := V.spl i
    have hK : K ≤ V.n + 2 := hP.le.trans (V.le.trans (Nat.le_add_right _ _))
    have hne : Ideal.absNorm (V.Y.w i).asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (V.Y.w i).ne_bot
    obtain ⟨k, hk⟩ := (pow_dvd_pow l hK).trans hd
    rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hne), hk]
    push_cast
    rw [UnitaryCusps.TaylorWilesVariableValues.natCast_pow_eq_zero, zero_mul, zero_add]

end TwistedPointStatements
end WeightedShifting
