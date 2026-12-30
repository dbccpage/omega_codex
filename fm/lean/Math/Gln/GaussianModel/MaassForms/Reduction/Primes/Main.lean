import Gln.GaussianModel.MaassForms.Reduction.Primes.LargePrimes
import Gln.GaussianModel.MaassForms.Reduction.Valuation.Defs

namespace Maass.Reduction
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub

instance largePrimes : LargePrimes where
  out N _ _ _ _ _ a b pos := (Primes.eventually_orbit N a b pos).mono fun _ h prime _ _ ξ z const ne e per =>
    h prime ⟨fun X => ξ X, N.act.constants_le, fun _ => ξ.rk_eq _, fun _ _ => ξ.le_comap, fun g _ _ => ξ.map_perm g _, fun f _ =>
      (ξ.toPSpec Neutral).map_map_of_sups le_rfl (fun _ _ X Y x y => by simp [← (ξ.toSpec.map_inf_iff).1 (const _ X Y x y)]) f⟩ ⟨ne, z, per, e⟩

end Maass.Reduction
