import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.PuncturedCone
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ProjectiveOpenSets
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.JouanolouCover
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.AbelianSchemeFibres
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.KernelCardinality
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.PolarisationKernel
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.GoodLocusOpen
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.GoodLocusInvariant
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.GoodLocus
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.UniversalFamily
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Versality
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.BasePoints
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.Existence
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.BaseChange
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.ValueAtPoints
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TateModuleCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.Matrix
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.MatrixSpecialisation
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.AdicSymplecticBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.TateModuleSymplecticBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TorsionSpecialisation
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ValuationRing
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.SameReduction
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.ReductionSymplectic
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomomorphismLatticeLinear
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Chow
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ConjugateUniformisation
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.SteinitzEmbeddings
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.BettiCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.GaloisBettiMatrices
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.WeilFiniteField
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ConstructionWitness
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ConjugationIsometry
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.WeilTheorems
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Rigidity
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.RiemannForm
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.AlgebraicFibre

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.VersalFamily

theorem cover_holds : LCover := cover coords (cone coords) (openProj coords)
theorem type_holds : LType := type abelianScheme_fibre_properties kernelCard
theorem open_holds : GoodLocusOpen₂ := opn type_holds
theorem univ_holds : VersalFamilyExists := univ (locus open_holds invariant) cover_holds
theorem versal_holds : LVersal := versal coords invariant
theorem wp_holds : WeilPairingValuePasses := wp pairExists pairBase
theorem meet_holds : MeetIffSameReduction := meet coords val on
theorem chow_holds : ChowLatticeMapIsHomomorphism := chow linear

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem formChange_holds : LFormChange ℓ := formChange ℓ (lift ℓ)
theorem formMove_holds : LFormMove ℓ := formMove ℓ wp_holds (lift ℓ)
theorem tate_holds : TateModuleSymplecticBasis₂ ℓ := tate ℓ (lift ℓ) (formChange_holds ℓ) (symplectic ℓ)
theorem special_holds : LSpecial ℓ := special ℓ (lift ℓ)
theorem bettiCoord_holds : LBettiCoord ℓ := bettiCoord ℓ (lift ℓ)
theorem galBetti_holds : LGalBetti ℓ := galBetti ℓ abelianScheme_fibre_properties (lift ℓ) (special_holds ℓ) (bettiCoord_holds ℓ)
theorem red_holds : SpecialisationMatrixExists ℓ := red ℓ abelianScheme_fibre_properties on val (lift ℓ) (special_holds ℓ) (formMove_holds ℓ) (formChange_holds ℓ)
theorem witness_holds : HWitness ℓ := witness ℓ univ_holds abelianScheme_fibre_properties type_holds (tate_holds ℓ) coords on (red_holds ℓ) (galBetti_holds ℓ)
theorem basic_holds : HBasic ℓ := basic ℓ coords on meet_holds (thetaConj ℓ abelianScheme_fibre_properties coords on conjugateUniformisation_holds linear wp_holds)
theorem weil_holds : WeilFrobeniusTheorems ℓ := weil ℓ abelianScheme_fibre_properties on val (lift ℓ) (special_holds ℓ) (weilFinite ℓ)
theorem rigid_holds : HRigid ℓ := rigid ℓ abelianScheme_fibre_properties on (lift ℓ) linear chow_holds aut
theorem pairing_holds : HPairing ℓ :=
  pairing ℓ abelianScheme_fibre_properties on (lift ℓ) (special_holds ℓ) (formMove_holds ℓ) (formChange_holds ℓ) (bettiCoord_holds ℓ)
theorem algebraic_holds : HAlgebraic ℓ := algebraic ℓ abelianScheme_fibre_properties on (lift ℓ)

theorem moduli'_of_left {d : ℕ} (hd : ¬ ℓ ∣ d) (hAH : AppellHumbertWeilPairing d) (h : ∀ W : Witness ℓ d, Left W) : ∃ M : Moduli' ℓ, M.HasCurves := by
  obtain ⟨W⟩ := witness_holds ℓ d hd hAH
  exact moduli'_of ℓ (basic_holds ℓ) (weil_holds ℓ) (rigid_holds ℓ) (pairing_holds ℓ) (algebraic_holds ℓ)
    (Nat.pos_of_ne_zero fun e : d = 0 => hd (by rw [e]; exact dvd_zero ℓ)) W (h W)

end AbelianMotives.ClassicalResults₂.VersalFamily
