import Gln.GaussianModel.SteinbergRankThree.Automorphic.Covers.Series
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Covers.Poles

namespace SteinbergRankThree.Analysis

instance hasCovers (F : Type) [Field F] [NumberField F] : HasCovers F where
  out W _ h mean := Covers.exists_series W h mean fun _ => Covers.poles_eq W h mean

end SteinbergRankThree.Analysis
