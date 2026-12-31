import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.WithHeightBound
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.CanonicalLiftHeight
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.HenselDifferentBound
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.DedekindDiscriminant
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ConjugatesDegree
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.GramDeterminant
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.HermiteReductionShortestPeriod
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ComplexMultiplicationCount
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ThetaPointDegree
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.HeightFromRamification
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.SmallHeight
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.PotentiallyGoodReduction
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.InertiaAction
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.InertiaFixesThetaPoint
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ConjugateCMType
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ConjugateThetaPoint
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.MarkingInvertible
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.QuasiPeriodicity
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.TranslatesSpan
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ConjugateFrame

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian
open ComplexMultiplication (IsCM)

private theorem small_of {g : ℕ} {X : Family 2 g} {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (gr : GramFormPowerBound) (ht : AHeight) (sz : SzAt g M) (un : Unramified X M)
    (de : Degree X M) : Small X := by
  obtain ⟨C₁, h₁⟩ := gr g
  obtain ⟨C₂, h₂⟩ := de
  obtain ⟨A, hA⟩ := ht g M (C₁ + C₂) hM h4 sz
  refine ⟨A, fun p P j D e x f T τ hp o c s t => ?_⟩
  obtain ⟨Q, Δ, G, le⟩ := h₁ p P D.F hp o D.root
  let D' : DeligneModule g p Q j := ⟨D.F, D.ψ, G.root, D.alternating, D.principal, D.similitude, D.positive⟩
  have c' : IsCM X D' e x f := ⟨c.on, c.unit, ⟨c.similar.complex, c.similar.length⟩⟩
  obtain ⟨fin, deg⟩ := h₂ p Q j D' e x f T τ hp G.sep G.degree c' s t
  exact hA p Δ e τ s hp G.pos (le.trans (Nat.pow_le_pow_right (by omega) (by omega))) fin
    (deg.trans (Nat.pow_le_pow_right (by omega) (by omega))) fun q σ => un p Q j D' e x f Δ T τ q σ G c' s t

private theorem hSmall_of (sz : CanonicalLiftFirstCondition) (mk : CanonicalLiftSecondCondition) (gr : GramFormPowerBound) (ht : AHeight) (ti : CanonicalLiftComparisonStatement) (ine : FInertia) (un : FUnramified) (ty : FType) (de : FDegree)
    (go : HGood) (fr : SiegelFamily.SFrames) (eq : SiegelFamily.SEquations) (sc : CanonicalThetaHeight.SiegelFamilyConjugation) (ac : CanonicalThetaHeight.ActionOfConjugation) (cj : ComplexMultiplication.ComplexMultiplicationConjugate 2) (tr : ComplexMultiplication.HTrace 2)
    (re : ComplexMultiplication.HFrobRed 2) (et : ComplexMultiplication.HEtale 2) (pa : VersalFamily.HPairing 2) : HSmall := by
  intro W g hg B
  obtain ⟨M₁, p₁, h₁⟩ := sz g
  obtain ⟨M₂, p₂, h₂⟩ := mk g
  have hM : 0 < 4 * (M₁ * M₂) := by positivity
  have two : 2 ∣ 4 * (M₁ * M₂) := Dvd.dvd.mul_right (by norm_num) _
  have m := h₂ _ hM (Dvd.dvd.mul_left (dvd_mul_left _ _) _)
  obtain ⟨Φ, ⟨L⟩⟩ := fr 2 g 3 _ _ _ (W.D g) (by norm_num) W.sign
  have V := W.versal g
  have t : ConjugateThetaPointMem (W.family g) := ti g _ Φ (eq 2 g 3 _ _ _ _ Φ V L).some (ac _ _ _ _ Φ (sc 2 g 3 _ _ _ _ Φ V L))
  have c := cj 3 W g
  exact small_of hM (dvd_mul_right _ _) gr ht (h₁ _ hM (Dvd.dvd.mul_left (dvd_mul_right _ _) _))
    (un g _ _ hM two m c t (go W g B) (ine W.family g hg B (pa 3 W) c (tr 3 W g B) (re 3 W g B) (et 3 W g)))
    (de g _ _ hM two m (ty g _ c t))

theorem carry_holds : LCarry := lCarry (lQuasi SiegelFamily.series_holds) (lSpan (lQuasi SiegelFamily.series_holds) SiegelFamily.series_holds SiegelFamily.basis_holds)
  SiegelFamily.series_holds SiegelFamily.basis_holds SiegelFamily.noBase_holds
theorem canonicalLiftHeightComparison_holds : CanonicalLiftComparisonStatement := canonicalLiftHeightComparison_of_conjugate SiegelFamily.series_holds SiegelFamily.noBase_holds SiegelFamily.period SiegelFamily.realise_holds SiegelFamily.hom_holds carry_holds lOnto
theorem good_holds : HGood :=
  hGood (CanonicalLifts₂.unram_holds 2) (CanonicalLifts₂.goodRed_holds 2) CanonicalLifts₂.fMoves SiegelFamily.frames_holds (ComplexMultiplication.transport_holds 2) (ComplexMultiplication.conj_holds 2)

theorem canonicalLifts_of_theta (sz : CanonicalLiftFirstCondition) (mk : CanonicalLiftSecondCondition) (tr : IgusaTransformationFormula) (W : VersalFamily.Witness 2 3) : CanonicalLifts W :=
  CanonicalLifts₂.canonicalLifts_of (CanonicalLifts₂.lift_holds 2)
    (hFinal (hSmall_of sz mk aGram (aHeight aHensel aUnram aRoot) canonicalLiftHeightComparison_holds
        (fInertia (ComplexMultiplication.transport_holds 2) (ComplexMultiplication.frobenius_holds 2) (ComplexMultiplication.isogeny_holds 2) ComplexMultiplication.aTrace) (fUnramified tr aRoot) (fType ComplexMultiplication.aType)
        (fDegree tr (aCount aSmall) aOrbit) good_holds SiegelFamily.frames_holds
        (SiegelFamily.sEquations SiegelFamily.complexMultiplicationInputs_holds₂ SiegelFamily.sHilb SiegelFamily.points_holds (SiegelFamily.sOpen SiegelFamily.complexMultiplicationInputs_holds₂) (SiegelFamily.sLocal SiegelFamily.complexMultiplicationInputs_holds₂)) CanonicalThetaHeight.sConj (CanonicalThetaHeight.lAct CanonicalThetaHeight.lSym)
        (ComplexMultiplication.conj_holds 2) (ComplexMultiplication.trace_holds 2) (ComplexMultiplication.frobRed_holds 2) (ComplexMultiplication.etale_holds 2) (VersalFamily.pairing_holds 2))
      CanonicalThetaHeight.lift_holds (VersalFamily.rigid_holds 2) (VersalFamily.pairing_holds 2) AppellHumbert₂.symplectic SiegelFamily.period)
    W fun g _ => VersalFamily.basic_holds 2 3 W g (by norm_num) (SiegelFamily.witness_smooth W (by norm_num) g)

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
