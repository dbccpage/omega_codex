import Gln.GaussianModel.Foundations.Moduli.Tripod.GraphCriteria
import Gln.GaussianModel.Foundations.Moduli.Tripod.ApproximateIsomorphism
import Gln.GaussianModel.Foundations.Moduli.Tripod.Limit
import Gln.GaussianModel.Foundations.Moduli.Tripod.Tangent

namespace GaussianFoundations.Moduli.Tripod

instance theory [Lines.Theory] : Theory := have := transitive; have := truncations; have := hasLimits; {}

end GaussianFoundations.Moduli.Tripod
