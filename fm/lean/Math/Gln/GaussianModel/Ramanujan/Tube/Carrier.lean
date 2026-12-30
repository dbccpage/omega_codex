import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.LatticePair
import Gln.GaussianModel.Ramanujan.Lattice.Covering
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Defs

noncomputable section
namespace RamanujanBound.Tube.Setup
open scoped MatrixGroups DualNumber
variable (𝔖 : Setup) (Γ : Subgroup SL(𝔖.m + 1, 𝔖.F.K))

instance {S : Type} [CommRing S] [Algebra 𝔖.k S] [h : Algebra.FiniteType 𝔖.k S] : Algebra.FiniteType 𝔖.k S[ε] :=
  have : Module.Finite S S[ε] := inferInstanceAs (Module.Finite S (S × S))
  h.trans inferInstance

variable {𝔖} in
def Display.along {S : Type} [CommRing S] [Algebra 𝔖.k S] (x : 𝔖.Display S) (v : 𝔖.Dir → S) : 𝔖.Display S[ε] :=
  (x.map (IsScalarTower.toAlgHom ..)).shift (fun i => .inr (v i)) fun _ => TrivSqZeroExt.isNilpotent_inr _

structure Carrier where
  X : Variety 𝔖.k
  I : Ideal X.A
  [projective : X.Projective]
  [integral : X.Integral]
  [domain : IsDomain X.A]
  [homog : X.Homog I]
  [small : IsSmallLattice Γ]
  unif : Uniformisation Γ X I
  [isCarrier : unif.cover.IsCarrier]
  dim_eq : X.dim = 2 * 𝔖.m
  weight : X.G →+ ℤ
  weight_injective : Function.Injective weight
  polarises {g : X.G} : 0 < weight g → X.Polarises g
  exists_pos : ∃ g, 0 < weight g
  ev {S : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] : 𝔖.Display S → X.A →ₐ[𝔖.k] S
  ev_map {S T : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] [CommRing T] [Algebra 𝔖.k T] [Algebra.FiniteType 𝔖.k T]
    (a : S →ₐ[𝔖.k] T) (x : 𝔖.Display S) (f : X.A) : ev (x.map a) f = a (ev x f)
  ev_smul {S : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] (h : 𝔖.Gauge S) (x : 𝔖.Display S) (s : X.Form) :
    ev (h • x) s.val = (Gauge.char h ^ weight s.deg).1 * ev x s.val
  mem_pt (x : 𝔖.Display 𝔖.k) (s : X.Form) : s.val ∈ (unif.pt x.pair).ideal ↔ ev x s.val = 0
  separates (x : 𝔖.Display 𝔖.k) (v : 𝔖.Dir → 𝔖.k) : (∀ s : X.Form, ev x s.val = 0 → ev (x.along v) s.val = 0) → v = 0

attribute [instance] Carrier.projective Carrier.integral Carrier.domain Carrier.homog Carrier.isCarrier

end RamanujanBound.Tube.Setup
