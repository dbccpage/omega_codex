module

-- Export-IR v2 fixture: Lean module system (public / private / exposed).

public section
namespace ExpV2Module
theorem pubThm : 2 + 2 = 4 := by decide
def pubDef : Nat := 5
@[expose] def exposedDef : Nat := 6
end ExpV2Module
end

namespace ExpV2Module
private theorem privThm : 3 = 3 := rfl
public theorem usesPriv : 3 = 3 := privThm
-- a theorem that depends on another theorem of this module: `pubThm` is an
-- `axiomInfo` stub in the public shard and must never be reported as an axiom
public theorem usesPub : 2 + 2 = 4 := pubThm
end ExpV2Module
