import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.SubsheafSections.Main

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass
variable {G : HaarGroup} {B : Base G}

theorem Packings.exists_height (R : B.Packings) (i) : ∃ h : Height B.V.const B.V.field, Measures h (R.N i) ∧
    ∀ (s u v : ℝ) (Y : B.Ω.Sub Unit), B.v.field Y → 0 < u → 0 < v →
      skewHt (Real.exp s * u) (Real.exp s * v) (h.emb ((R.flow.fn s).emb Y)) = Real.exp s * skewHt u v (h.emb Y) :=
  have h := R.isNull i; h.exists_height h.semicontinuous h.hasPads

end SteinbergRankThree.Descent.Base
