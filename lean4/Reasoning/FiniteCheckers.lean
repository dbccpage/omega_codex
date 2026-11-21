import AtpuC5Circuit
import AutoPFinite.Core
import Diagonalization

namespace Reasoning.FiniteCheckers

-- OWE-3306
theorem checker_sound : type_of% @AutoPFinite.checker_sound :=
  @AutoPFinite.checker_sound

-- OWE-3307
theorem execute_success_typed : type_of% @AutoPFinite.execute_success_typed :=
  @AutoPFinite.execute_success_typed

-- OWE-3311
theorem faces_eq : type_of% @AtpuC5Circuit.faces_eq :=
  @AtpuC5Circuit.faces_eq

-- OWE-3312
theorem flat_iff_assembles : type_of% @AtpuC5Circuit.flat_iff_assembles :=
  @AtpuC5Circuit.flat_iff_assembles

-- OWE-3313
theorem flat_iff_some_labels : type_of% @AtpuC5Circuit.flat_iff_some_labels :=
  @AtpuC5Circuit.flat_iff_some_labels

-- OWE-3314
theorem higher_order_diagonalization : type_of% @HigherOrderDiagonalization.higher_order_diagonalization :=
  @HigherOrderDiagonalization.higher_order_diagonalization

/-- In half-tick units the clock readings are 2k and 4k+1.
    Clock-specific affine recalibration restores equality at every tick. -/
theorem independent_clock_scale (k : Int) : ((4 * k + 1) - 1) / 2 = 2 * k := by
  omega

end Reasoning.FiniteCheckers
