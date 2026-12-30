import Gln.GaussianModel.SteinbergRankThree.Automorphic.RootsFromCover
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Covers.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.RankinBound.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeValues.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Blocks.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Main
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.EigenformToSteinbergForm

namespace SteinbergRankThree.Analysis

variable (geometry : ∀ [Datum] (f : Statement.Eigenform E D), f.Steinberg lam → Congruence f.α)
include geometry

theorem fromCover {E D : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E] [IsGalois ℚ E] [DivisionRing D] [Algebra E D]
    [Algebra.IsCentral E D] (nine : Module.finrank E D = 9) {f : Statement.Eigenform E D} {v} (r : Statement.IsRational v) (st : f.Steinberg v) :
    ¬f.Degenerate → FromCover f.α ∧ f.Riemann ∧ f.Ramanujan := by
  obtain ⟨ℓ, _, e, m, a, b⟩ := exists_datum nine r st.choose
  let : Datum := { E, D, finrank_D := nine, ℓ, lam := v, embL := e, norm_embL := a, matL := m, matL_algebraMap := b }
  exact claims_of (f := f) st (geometry f st)

theorem claims : Statement.Claims := fun _ _ _ _ _ _ _ _ _ nine _ _ r st n => (fromCover geometry nine r st n).2

end SteinbergRankThree.Analysis
