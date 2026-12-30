import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.FirstOfSecondHypotheses
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.SmoothIrreducible

namespace AbelianMotives.ClassicalResults₂

theorem versalFamilyProperties_holds : VersalFamilyProperties :=
  ⟨VersalFamily.nonempty_witness, VersalFamily.basic_holds 2, VersalFamily.weil_holds 2, VersalFamily.rigid_holds 2, VersalFamily.pairing_holds 2, VersalFamily.algebraic_holds 2⟩

open SiegelFamily in
theorem siegelBaseProperties_holds : SiegelBaseProperties :=
  ⟨frames_holds, sEquations complexMultiplicationInputs_holds₂ sHilb points_holds (sOpen complexMultiplicationInputs_holds₂) (sLocal complexMultiplicationInputs_holds₂), sFibres complexMultiplicationInputs_holds₂ sHilb points_holds,
    sAdd complexMultiplicationInputs_holds₂ points_holds, sTorsion complexMultiplicationInputs_holds₂ points_holds (sLocal complexMultiplicationInputs_holds₂), smooth_holds, level_holds⟩

end AbelianMotives.ClassicalResults₂
