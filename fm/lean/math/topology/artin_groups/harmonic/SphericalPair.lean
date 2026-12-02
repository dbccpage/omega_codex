import Mathlib
import topology.artin_groups.Model
import topology.artin_groups.coxeter.AltListReduced

namespace OAI

namespace HarmonicArtin
variable {S : Type*} [Fintype S]
lemma spherical_pair (M : CoxeterMatrix S) (i j : S) (hm : 2≤M i j) :
    IsSpherical M ({i,j} : Set S) :=
  CoxeterExchange.finite_parabolic_pair M.toCoxeterSystem i j hm
end HarmonicArtin

end OAI
