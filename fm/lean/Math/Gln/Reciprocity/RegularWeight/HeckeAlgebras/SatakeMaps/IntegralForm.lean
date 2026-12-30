import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.SiegelSatakeProduct
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.FirstHeckeOperator
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ResidueCardinalityUnit
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.TraceSeparation
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntegralSatakeForm
open HeckeCompanionMatrixTrace HeckePolynomialMonicScaling SiegelSatakeProduct
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

def integralSatakeImage (E : Cf p) (m : ℕ) (S : Finset (Pl F)) (j : ℤ) (w : Pl F) (i : ℕ) : MvPolynomial (IxG m S) (OE E) :=
  if i = 0 then 1 else if h : w ∉ S ∧ cP w ≠ w ∧ i ≤ 2 * m then AutomorphicCohomology.SatakeCoefficientField.sE E m S j (⟨w, h.1, h.2.1⟩, ⟨i, by omega⟩)
  else 0

theorem map_sEw (E : Cf p) (m : ℕ) (S : Finset (Pl F)) (j : ℤ) (w : Pl F) (i : ℕ) :
    (integralSatakeImage E m S j w i).map (integersInclusion E) = siegelSatake p m S j (tu p (2 * m) S w i) := by
  unfold integralSatakeImage tu
  split_ifs with h0 h1
  · simp
  · exact AutomorphicCohomology.SatakeCoefficientField.map_sE E m S j _
  · simp

theorem map_integralHeckeOperator (E : Cf p) (N : ℕ) (S : Finset (Pl F)) (w : Pl F) (i : ℕ) :
    (tuE E N S w i).map (integersInclusion E) = tu p N S w i := by
  unfold tuE tu
  split_ifs <;> simp

theorem integersInclusion_inj (E : Cf p) : Function.Injective (integersInclusion E) := fun a b h => by
  apply Subtype.ext
  have := congrArg (fun z : Ol p => (z : Ql p)) h
  exact this

theorem sv_zero_eq_one {R : Type} [CommRing R] (U : Rˣ) (m : ℕ) (j : ℤ) (tp tm : ℕ → R) (hp : tp 0 = 1) (hm : tm 0 = 1) :
    sv U m j tp tm 0 = 1 := by
  unfold sv
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)),
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega))]
  · simp [cu, hp, hm]
  · intro b _ hb; rw [if_neg (by omega)]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by rw [if_neg (by omega)]

end IntegralSatakeForm
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntegralSatakeValue
open HeckeCompanionMatrixTrace HeckePolynomialMonicScaling SiegelSatakeProduct IntegralSatakeForm
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem hu1 {E E' : Cf p} (hE : E ≤ E') (K : ℕ) {S : Finset (Pl F)} (hS : OkS p S) {w : Pl F} (hw : w ∉ S)
    (u : (FramedDeformation.Trc E' K)ˣ) (hu : (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ)) :
    (u : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K (NormFunctor.incO hE (AutomorphicCohomology.SatakeCoefficientField.qE E w 1)) := by
  have hov : w ∉ UnitaryTraceFormula.ovP F p := fun h => hw (hS.2 h)
  have hq : (((qu p w ^ (1 : ℤ) : (Ol p)ˣ) : Ol p) : Ql p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) := by
    rw [zpow_one, ResidueCardUnit.qu_eq_absNorm₂ w hov]; simp
  rw [hu, ← map_natCast (NormFunctor.mkT E' K)]
  congr 1
  apply Subtype.ext
  show ((Ideal.absNorm w.asIdeal : ℕ) : OE E').1 = (((qu p w ^ (1 : ℤ) : (Ol p)ˣ) : Ol p) : Ql p)
  rw [hq]; simp

variable {m K : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (hE : E ≤ E') (j : ℤ)
  (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (u : (FramedDeformation.Trc E' K)ˣ)

theorem eval_integralTwistedHeckeOperator (hx : IsIntegersAlgebraMap hE x) (w' : Pl F)
    (hq : ∀ n : ℤ, NormFunctor.mkT E' K (NormFunctor.incO hE (AutomorphicCohomology.SatakeCoefficientField.qE E w' n)) = cu u n) (b : Bool) (a : ℕ) :
    x (AutomorphicCohomology.SatakeCoefficientField.tvE E m S j w' a b) = cu u (if b then j * (a : ℕ) else -(j * (a : ℕ))) * xv x w' b a := by
  unfold AutomorphicCohomology.SatakeCoefficientField.tvE xv
  by_cases h0 : a = 0
  · subst h0; simp [cu]
  · rw [if_neg h0, if_neg h0]
    by_cases h : w' ∉ S ∧ cP w' ≠ w' ∧ a ≤ m
    · rw [dif_pos h, dif_pos h, map_mul, hx, hq]
    · rw [dif_neg h, dif_neg h, map_zero, mul_zero]

theorem eval_integralSatakeVariable (hx : IsIntegersAlgebraMap hE x) (w : Pl F) (hq : ∀ n : ℤ, NormFunctor.mkT E' K (NormFunctor.incO hE (AutomorphicCohomology.SatakeCoefficientField.qE E w n)) = cu u n)
    (v : UnitaryTraceFormula.Ix (2 * m) S) (hv : v.1.1 = w) :
    x (AutomorphicCohomology.SatakeCoefficientField.sE E m S j v) = sv u m j (xv x w true) (xv x (cP w) false) v.2 := by
  have hq' : ∀ n : ℤ, NormFunctor.mkT E' K (NormFunctor.incO hE (AutomorphicCohomology.SatakeCoefficientField.qE E (cP w) n)) = cu u n := fun n => by
    rw [AutomorphicCohomology.SatakeValueAtFirstHecke.qE_conjPlace]; exact hq n
  unfold AutomorphicCohomology.SatakeCoefficientField.sE sv
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [map_mul, map_mul, hx, hv, hq, eval_integralTwistedHeckeOperator hE j x u hx w hq, eval_integralTwistedHeckeOperator hE j x u hx (cP w) hq']
    simp only [if_true, Bool.false_eq_true, if_false]
  · exact map_zero x

end IntegralSatakeValue
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SatakePartPowers
open HeckeCompanionMatrixTrace HeckePolynomialMonicScaling SiegelSatakeProduct IntegralSatakeForm IntegralSatakeValue
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem satPart {m K : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (hE : E ≤ E') (j : ℤ) (w : Pl F) (k : ℕ)
    (hS : OkS p S) (hw : w ∉ S) (hcw : cP w ≠ w) (t : MvPolynomial (IxG m S) (OE E))
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (u : (FramedDeformation.Trc E' K)ˣ)
    (ht : t.map (integersInclusion E) = siegelSatake p m S j ((nk E m S w k).map (integersInclusion E))) (hx : IsIntegersAlgebraMap hE x)
    (hu : (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ)) :
    x t = (u ^ ((k : ℤ) * ((m : ℤ) + j)) : (FramedDeformation.Trc E' K)ˣ) *
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
      (u ^ (-((k : ℤ) * j)) : (FramedDeformation.Trc E' K)ˣ) *
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace := by
  have hq : ∀ n : ℤ, NormFunctor.mkT E' K (NormFunctor.incO hE (AutomorphicCohomology.SatakeCoefficientField.qE E w n)) = cu u n := fun n => by
    rw [cu]; exact (AutomorphicCohomology.SatakeValueAtFirstHecke.pow_eq hE K w u (hu1 hE K hS hw u hu) n).symm
  have e1 : (nk E m S w k).map (integersInclusion E) =
      (companionMatrix₂ (2 * m) (UnitarySimilitudeShimura.hpoly (2 * m) (Ideal.absNorm w.asIdeal) (tu p (2 * m) S w)) ^ k).trace := by
    have c : (⇑(MvPolynomial.map (integersInclusion E)) ∘ tuE E (2 * m) S w) = tu p (2 * m) S w :=
      funext fun i => map_integralHeckeOperator E (2 * m) S w i
    unfold nk; rw [map_trace_companion_heckePolynomial_pow, c]
  have e2 : siegelSatake p m S j ((companionMatrix₂ (2 * m) (UnitarySimilitudeShimura.hpoly (2 * m) (Ideal.absNorm w.asIdeal) (tu p (2 * m) S w)) ^ k).trace) =
      ((companionMatrix₂ (2 * m) (UnitarySimilitudeShimura.hpoly (2 * m) (Ideal.absNorm w.asIdeal) (integralSatakeImage E m S j w)) ^ k).trace).map (integersInclusion E) := by
    have a := map_trace_companion_heckePolynomial_pow (siegelSatake p m S j).toRingHom (2 * m) (2 * m) (Ideal.absNorm w.asIdeal) k (tu p (2 * m) S w)
    have b := map_trace_companion_heckePolynomial_pow (MvPolynomial.map (integersInclusion E)) (2 * m) (2 * m) (Ideal.absNorm w.asIdeal) k (integralSatakeImage E m S j w)
    have c : (⇑(MvPolynomial.map (integersInclusion E)) ∘ integralSatakeImage E m S j w) = ((siegelSatake p m S j).toRingHom ∘ tu p (2 * m) S w) :=
      funext fun i => map_sEw E m S j w i
    rw [c] at b; rw [b]; exact a
  have ht' : t = (companionMatrix₂ (2 * m) (UnitarySimilitudeShimura.hpoly (2 * m) (Ideal.absNorm w.asIdeal) (integralSatakeImage E m S j w)) ^ k).trace :=
    MvPolynomial.map_injective _ (integersInclusion_inj E) (by rw [ht, e1, e2])
  have hp0 : xv x w true 0 = 1 := by simp [xv]
  have hm0 : xv x (cP w) false 0 = 1 := by simp [xv]
  have e3 : ∀ i ≤ 2 * m, (⇑x ∘ integralSatakeImage E m S j w) i = sv u m j (xv x w true) (xv x (cP w) false) i := by
    intro i hi
    simp only [Function.comp_apply, integralSatakeImage]
    by_cases h0 : i = 0
    · subst h0; rw [if_pos rfl, map_one, sv_zero_eq_one u m j _ _ hp0 hm0]
    · rw [if_neg h0, dif_pos ⟨hw, hcw, hi⟩, eval_integralSatakeVariable hE j x u hx w hq _ rfl]
  rw [ht', map_trace_companion_heckePolynomial_pow, hpoly_congr _ _ _ _ e3, hpoly_mul u hu.symm m j]
  nontriviality (FramedDeformation.Trc E' K)
  obtain ⟨h1, h1d⟩ := hpoly_monic m (Ideal.absNorm w.asIdeal) (fun a => cu u ((m : ℤ) + j) ^ a * xv x w true a)
    (by simp [hp0])
  obtain ⟨h2, h2d⟩ := hpoly_monic m (Ideal.absNorm w.asIdeal) (fun b => cu u (-j) ^ b * xv x (cP w) false b)
    (by simp [hm0])
  obtain ⟨h3, h3d⟩ := hpoly_monic m (Ideal.absNorm w.asIdeal) _ hp0
  obtain ⟨h4, h4d⟩ := hpoly_monic m (Ideal.absNorm w.asIdeal) _ hm0
  rw [BlockPowerTrace.tr_prod m _ _ _ _ (cu u ((m : ℤ) + j)) (cu u (-j)) h1 h1d h2 h2d h3 h3d h4 h4d
    (coeff_scale m _ _ _) (coeff_scale m _ _ _) k, unitZPow_pow, unitZPow_pow,
    show ((m : ℤ) + j) * (k : ℕ) = (k : ℤ) * ((m : ℤ) + j) by ring, show (-j) * (k : ℕ) = -((k : ℤ) * j) by ring]
  rfl

theorem frobeniusPowerNormPolynomial₂ : HeckePowerPolynomialStatement.FrobeniusPowerNormPolynomial := by
  intro m F _ _ p _ ι E₀ S E E' hE K j w k hm hS hw hcS hcw hs
  exact ⟨nk E m S w k, place_eq_of_mem_vars_nk E m S w k, fun Y P φ hP hφ => GaloisTraceResidueCardinality.galois E m Y hw hcw hs k hP hφ,
    fun t x u ht hx hu => satPart hE j w k hS hw hcw t x u ht hx hu⟩

end SatakePartPowers
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem frobeniusPowerNormPolynomial_holds : HeckePowerPolynomialStatement.FrobeniusPowerNormPolynomial := SatakePartPowers.frobeniusPowerNormPolynomial₂

end WeightedShifting
end
