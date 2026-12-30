import Gln.Reciprocity.LocalLanglands.LocalFactors.Propositions
import Gln.Results.Clauses.LFunctions.SerreFactors.Conductor
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.LevelEqualsConductor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems

set_option autoImplicit false

open Complex

namespace LocalLanglandsTheory.LocalFactorsConductors
open WeilDeligneTheory (Pt psi nPsi epsPsi)
open SymmetricPowerDeduction.Loc (parameterDim)
open MainClauses.ArithmeticGeometry.Factor (HasExponent)

theorem dim_quasiCharacterParameter_eq_one {x : Pt} {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) : parameterDim (WeilDeligneTheory.parameterOfQuasicharacter x χ) = 1 := Nat.cast_injective (R := ℂ) (by
  rw [WeilDeligneTheory.Z_dim WeilDeligneTheory.weil, WeilDeligneTheory.parameterOfQuasicharacter, WeilDeligneTheory.invariant_parameterOfCharacter WeilDeligneTheory.weil x (WeilDeligneTheory.isWeilCharacter_iff.1 ((LocalCoefficients.Loc.WeilGroupRankOne.rc.ch1 x _).2 ⟨χ, h, rfl⟩)), WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (one_mem _)]
  exact (congrArg (fun w => (χ w : ℂ)) (WeilDeligneTheory.weilReciprocityMap x).map_one).trans (by simp))

theorem s_conductors : St_conductors := fun x p i a ε par W T K S θ φ β P h f => by
  have g := W.choices.2.1
  have lt := (WeilDeligneTheory.weil.phi x).2.2.1
  have q0 : (x.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q1 : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨D, dif⟩ := W.different.1
  obtain ⟨c, e, ne, shape⟩ := (K.corollaries.exponent _ θ β P D ((T.left φ).2 θ h) f dif).2
  obtain rfl : P = epsPsi x (psi x) φ := funext fun s => ((((S θ φ h).2 β P).1 f).2 s).2
  have form (s : ℂ) : epsPsi x (psi x) φ s = epsPsi x (psi x) φ (1 / 2) * (x.q : ℂ) ^ ((c + nPsi x (psi x) * parameterDim φ) * (1 / 2 - s)) := by
    rw [shape s, W.norm, W.different.2 D dif, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ q0, ← Real.rpow_intCast, ← cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]
    push_cast
    rfl
  have step : HasExponent x.q (epsPsi x (psi x) φ) (c + parameterDim φ * nPsi x (psi x)) := by
    refine ⟨form 0 ▸ mul_ne_zero ne fun z => q1 ((cpow_eq_zero_iff _ _).1 z).1, ?_⟩
    rw [form (-1), form 0, mul_assoc, ← cpow_intCast, ← cpow_add _ _ q1]
    congr 2
    push_cast
    ring
  refine ⟨c, e, ⟨(WeilDeligneTheory.P.parFacts.surj x φ).imp fun _ => And.right, fun n V k => ?_⟩, ⟨ne, form⟩, fun χ cont k => ?_⟩
  · subst k
    have same : epsPsi x (psi x) V.par = WeilDeligneTheory.WeilDeligneRep₂.eps x V (psi x) := funext fun s => WeilDeligneTheory.E.parEps ClassFieldsTheory.deligne41 WeilDeligneTheory.psi' x n V _ s g
    rw [WeilDeligneTheory.P.parFacts.dim, same] at step
    exact MainClauses.ArithmeticGeometry.Factor.isArtinExponent V TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds step
  · subst k
    have := step.unique (n := WeilDeligneTheory.cond x χ + nPsi x (psi x)) lt ⟨step.1, by
      rw [LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 cont g, LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 cont g, ← ClassFieldsTheory.H.residueCard_cast_eq, neg_neg, neg_zero, cpow_one, cpow_zero, one_zpow, mul_one, ofReal_natCast]⟩
    rw [dim_quasiCharacterParameter_eq_one cont] at this
    omega

end LocalLanglandsTheory.LocalFactorsConductors
