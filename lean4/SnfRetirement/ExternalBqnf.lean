-- Return route when the defect flag is off. Lean core only. No Mathlib.
namespace SnfRetirement.ExternalBqnf

inductive BQNFReturnRoute where
  | Preserve
  | RepairExact
  | RetainRemainder (circ : Int)
  | ExtendedRegime
  | UnresolvedResidual
  deriving DecidableEq

def route_transition (hasDefect : Bool) (circ : Int) (hasExtension : Bool) : BQNFReturnRoute :=
  if !hasDefect then
    .Preserve
  else if circ = 0 then
    .UnresolvedResidual
  else if hasExtension then
    .ExtendedRegime
  else
    .RetainRemainder circ

theorem zero_defect_preserves :
    route_transition false 0 false = BQNFReturnRoute.Preserve := rfl

end SnfRetirement.ExternalBqnf
