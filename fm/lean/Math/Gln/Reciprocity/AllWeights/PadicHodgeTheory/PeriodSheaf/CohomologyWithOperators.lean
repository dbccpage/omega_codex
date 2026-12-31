import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CompletedStructureSheaf
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.ProjectiveResolutions

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {X X' : Site p}

def Coef.H (K : Coef X) (q : ℕ) : SemilinearOperatorModule.{2} (AinfSetting p) where
  X := FunctorExtGroup (ZZ X.C) K.F q
  act g := (FunctorExtGroup.semilinearMap₂ (P := ZZ X.C) _ (semiMk_semi (K.a g) (K.nat g))).comp (FunctorExtGroup.res (X.tw g) (P := ZZ X.C) (F := K.F) (q := q))

def Coef.Map.lin {K : Coef X} {K' : Coef X'} (m : K.Map K') (q : ℕ) : (K.H q).X →ₗ[Ainf p] (K'.H q).X :=
  (FunctorExtGroup.map (P := ZZ X'.C) m.u).comp (FunctorExtGroup.res m.G (P := ZZ X.C) (F := K.F) (q := q))

variable (p) in
abbrev PointsCohomology (R : Type) [CommRing R] [Algebra ℤ_[p] R] (q n : ℕ) : SemilinearOperatorModule.{2} (AinfSetting p) := ((cO p n).on (padicAlgebraPoints p R)).H q

abbrev PeriodSheafCohomology {X : Scheme.{0}} (f : X ⟶ Spec (.of ℤ_[p])) (k i n : ℕ) : SemilinearOperatorModule.{2} (AinfSetting p) := ((cA p k n).on (padicSchemePoints f)).H i

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
