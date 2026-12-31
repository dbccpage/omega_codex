import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.AnalyticPropositions
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.VersalFamilies.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ComplexFibres
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.GotzmannNumber
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Nullstellensatz
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.AbelianSchemesOpen
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.LocalCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Immersion
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.ComplexFibres
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Equations
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.FibresOverModuli
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.AdditionGraphClosed
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.TorsionScheme

namespace AbelianMotives.ClassicalResults₂.SiegelFamily

theorem complexMultiplicationInputs_holds₂ : VersalFamilyInputs := ⟨VersalFamily.coords, VersalFamily.abelianScheme_fibre_properties, VersalFamily.type_holds, VersalFamily.invariant, VersalFamily.versal_holds, VersalFamily.on⟩
theorem points_holds : SPoints := sPoints complexMultiplicationInputs_holds₂
theorem frames_holds : SFrames := sFrames complexMultiplicationInputs_holds₂ AppellHumbert₂.theta_lift (uniformisationEmbeddingImmersion_of_inputs complexMultiplicationInputs_holds₂)

variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} (W : VersalFamily.Witness ℓ d)

theorem model_holds (hd : 2 ≤ d) (g : ℕ) : Nonempty (Model (W.family g) d) :=
  model_of frames_holds (sEquations complexMultiplicationInputs_holds₂ sHilb points_holds (sOpen complexMultiplicationInputs_holds₂) (sLocal complexMultiplicationInputs_holds₂))
    (sFibres complexMultiplicationInputs_holds₂ sHilb points_holds) (sAdd complexMultiplicationInputs_holds₂ points_holds) (sTorsion complexMultiplicationInputs_holds₂ points_holds (sLocal complexMultiplicationInputs_holds₂)) W hd g

theorem witness_smooth (hd : 2 ≤ d) (g : ℕ) : Algebra.Smooth ℚ (MvPolynomial (Fin (W.family g).m) ℚ ⧸ (W.family g).base) :=
  smooth_holds ℓ g d _ (model_holds W hd g).some

theorem witness_level_of (hd : 2 ≤ d) {g : ℕ} (hg : 0 < g) (h : Nonempty (Pts (W.family g))) : Family.Level (W.family g) :=
  level_holds ℓ W.family g d hg (model_holds W hd g).some h
    (VersalFamily.basic_holds ℓ d W g (by omega) (witness_smooth W hd g)) (VersalFamily.pairing_holds ℓ d W)

end AbelianMotives.ClassicalResults₂.SiegelFamily
