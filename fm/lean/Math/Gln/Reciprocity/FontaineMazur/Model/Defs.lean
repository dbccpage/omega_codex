import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Main
import Gln.GaussianModel.AbcAndZeta.Lift.Adelic.FiltrationHeight

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule MetricLattice Discrete

noncomputable section
namespace FontaineMazurTheory.Model

section Local

variable {O K R ι : Type} [CommRing O] [Field K] [Algebra O K] [CommRing R] [Algebra O R]
  [Fintype ι] {P : PlaceModule R} {M : RankModule K} (L : P.IntegralStructure O M)

def length (d : ι → ℕ) (S : M.Sub ι) : ℝ :=
  relVal (L.lattice S (Finset.univ.sup d)) (Sub.box fun i => P.ball (d i) Unit)

def volume (k : ι → ℝ) (S : M.Sub ι) : ℝ :=
  L.pairing.degreeChange (Filtration.box fun i => .const (k i)) S

def shifted {N : ValuedModule R} (T : ι → N.Sub Unit) (S : N.Sub Unit) : N.Sub ι :=
  S.mapSup (.of fun _ _ => 1) (.box T)

end Local

end FontaineMazurTheory.Model
