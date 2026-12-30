import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Defs
import Gln.GaussianModel.Ramanujan.Sheaf.FormalSections

namespace RamanujanBound
open CategoryTheory Variety Average
noncomputable section

variable {k : Type} [Field k] {P : Variety k} (B : P.Params) {C : Type} [SmallCategory C] [Abelian C]

namespace Variety.Params

abbrev generic : Variety (FractionRing (MvPolynomial B.τ k)) := (family B).fibre (genericCoord k B.τ)

abbrev genericMap : Map B.generic P := (family B).fibreMap _

abbrev res (N : B.generic.Sheaf C) : P.Sheaf C := N.restrict B.genericMap.deg B.genericMap.ring fun _ _ => B.genericMap.map_mem

abbrev genericFibreRestriction : B.generic.Sheaf C ⥤ P.Sheaf C := GrMod.restrictF C B.genericMap.deg B.genericMap.ring fun _ _ => B.genericMap.map_mem

class Good (I : Ideal P.A) [P.Homog I] : Prop where
  smooth : P.SmoothAlong I
  integral : B.generic.Integral
  weakLef : B.generic.WeakLefschetz₃ (I.map B.genericMap.ring)

end Variety.Params

def GrMod.OnGeneric (E : P.Sheaf C) (B : P.Params) (β : B.generic.CMBound) : Prop := ∃ N : B.generic.Sheaf C, N.IsCM β ∧ B.res N = E

end
end RamanujanBound
