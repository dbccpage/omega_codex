import Gln.Reciprocity.FontaineMazur.Local.Transport.Eigenvalue
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Purity

namespace FontaineMazurTheory

theorem weightMonodromyForPureRepresentations : WeightMonodromyForPureRepresentations :=
  Local.Monodromy.weightMonodromy_of_eigenvalueBound Local.eigenvalueBound

end FontaineMazurTheory
