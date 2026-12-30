import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.CharacterStatements
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ComplexConjugation
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.AdjointRepresentation
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (mkT incO)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace AuxPrimeConjugateAvoidance
open WeightedShifting.ComplexConjugationCM
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {a : ℕ} {δ₀ : ℝ}

theorem q2_mem (D : WeightedPointData L l m a δ₀) : D.q₂ ∈ D.S₂ := by
  rw [D.hq₂.2.2.2]; exact Finset.mem_insert_self _ _

theorem not_same_q2 (D : WeightedPointData L l m a δ₀) {w : Pl L} {P : Ideal Zb} (hw : w ∉ D.S₂) (hP : TameTaylorWilesSystems.Ov w P) :
    ¬ AutomorphyLiftingStatement.Same L D.Q₂ P := by
  rintro ⟨g, hg, e⟩
  have h1 : TameTaylorWilesSystems.Ov D.q₂ P := e ▸ DerivedPatching.AdjointTraceZeroCM.liesOver_galois_smul D.hq₂.2.2.1 hg
  exact hw (DerivedPatching.AdjointTraceZeroCM.liesOver_place_unique h1 hP ▸ q2_mem D)

theorem ne_q2 (D : WeightedPointData L l m a δ₀) {w : Pl L} (hw : w ∉ D.S₂) : w ≠ D.q₂ := fun e => hw (e ▸ q2_mem D)

theorem conjPlace_conjPlace_eq (w : Pl L) : cP (cP w) = w := by
  exact cPl_cPl w

theorem conjPlace_not_mem₃ (D : WeightedPointData L l m a δ₀) (A : WeightedPointGaloisData D) {w : Pl L} (hw : w ∉ D.S₂) : cP w ∉ D.S₂ := by
  intro h
  have := (A.base.2.2.2.1 _ h).2
  rw [conjPlace_conjPlace_eq] at this
  exact hw this

theorem inv_conj_complexConj {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (g : G) : (c * g * c)⁻¹ = c * g⁻¹ * c := by
  simp only [mul_inv_rev, isComplexConj_inv hc, mul_assoc]

end AuxPrimeConjugateAvoidance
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
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (mkT incO)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistAtTaylorWilesPlaces
open WeightedShifting.ComplexConjugationCM WeightedShifting.FrobeniusConjugation WeightedShifting.AuxPrimeConjugateAvoidance
open scoped Pointwise

theorem tw_all : CharacterTwistStatements.TwistCharacterAtTaylorWilesPlaces := by
  intro L _ _ l m _ a δ₀ D A q V i
  obtain ⟨hov, hfr, hτ, -, -⟩ := V.two.gal i
  have hw : V.Y.w i ∉ D.S₂ := (V.two.off i).1
  have hcw : cP (V.Y.w i) ∉ D.S₂ := conjPlace_not_mem₃ D A hw
  have hc := D.hcx
  have hov' : TameTaylorWilesSystems.Ov (cP (V.Y.w i)) (D.cx • V.Q.P i) := liesOver_complexConj_smul hc hov
  have hfr' : IsFrob L (D.cx • V.Q.P i) (D.cx * V.Q.φ i * D.cx) := isFrobenius_complexConj_conj hc hfr
  have hφ : V.Q.φ i ∈ Gal L := hfr.1
  have hφi : (V.Q.φ i)⁻¹ ∈ Gal L := inv_mem hφ
  refine ⟨hφ, hτ.2, A.conj.2 _ hφi, (D.cvθ _ _ _ (ne_q2 D hw) hov hfr).symm, ?_, ?_, ?_⟩
  · rw [D.cvθ _ _ _ (ne_q2 D hcw) hov' hfr', inv_conj_complexConj hc]
  · exact D.θu _ hov.1 (not_same_q2 D hw hov) _ hτ
  · intro h hh
    have hg : D.cx * h * D.cx ∈ Gal L := A.conj.2 _ hh.2
    exact ⟨hg, D.θu _ hov'.1 (not_same_q2 D hcw hov') _ ⟨conj_mem_inertia_smul hc hh.1, hg⟩⟩

end TwistAtTaylorWilesPlaces
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem traceIdentityAtComparisonPlaces_holds₂ : CharacterTwistStatements.TraceIdentityAtComparisonPlaces := ComparisonPlaceTraceIdentity.traceIdentityAtComparisonPlaces_holds
theorem twistCharacterAtTaylorWilesPlaces_holds : CharacterTwistStatements.TwistCharacterAtTaylorWilesPlaces := TwistAtTaylorWilesPlaces.tw_all
end WeightedShifting
end
