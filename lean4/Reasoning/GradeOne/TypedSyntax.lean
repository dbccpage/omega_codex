import Kernel
import Semantics

namespace Reasoning.GradeOne.TypedSyntax

-- OWE-4571
theorem canonical_receipt_deterministic :
    (type_of% @_root_.Simplex.AutoP.Kernel.canonical_receipt_deterministic) :=
  @_root_.Simplex.AutoP.Kernel.canonical_receipt_deterministic

-- OWE-4572
theorem valid_certificate_holds :
    (type_of% @_root_.Simplex.AutoP.Kernel.valid_certificate_holds) :=
  @_root_.Simplex.AutoP.Kernel.valid_certificate_holds

-- OWE-4573
theorem quarantined_implies_not_lawful :
    (type_of% @_root_.Simplex.AutoP.Semantics.quarantined_implies_not_lawful) :=
  @_root_.Simplex.AutoP.Semantics.quarantined_implies_not_lawful

end Reasoning.GradeOne.TypedSyntax
