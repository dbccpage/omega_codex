import Mathlib

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Name

theorem Level.groupGL (n : ℕ) : IsTopologicalGroup (Matrix.GeneralLinearGroup (Fin n) ℂ) := inferInstance

end MainClauses.ArithmeticGeometry.Name
