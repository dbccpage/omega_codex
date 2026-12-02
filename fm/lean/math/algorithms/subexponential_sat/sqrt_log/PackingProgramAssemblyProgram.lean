import algorithms.subexponential_sat.LeanCompat
import algorithms.subexponential_sat.sqrt_log.PackingProgramAssemblyIncidence
import algorithms.subexponential_sat.sqrt_log.PackingProgramAssemblyHeads
import algorithms.subexponential_sat.sqrt_log.PackingProgramAssemblyFinalize
import algorithms.subexponential_sat.sqrt_log.PackingHeadProgramCandidatesBounds
import algorithms.subexponential_sat.sqrt_log.PackingIncidenceProgramRefinement

namespace OAI.Algorithms

/-! One fixed finite command for the weighted packing-score producer.
Every candidate loop, prefix operation, and arithmetic operation is a linked
finite bit program; all varying data live on runtime stacks. -/
namespace SubexponentialSAT.SqrtLog.PackingProgram.Assembly
open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls SubexponentialSAT.Subexp

abbrev command : Cmd 16 48 := .seq incidence (.seq heads weightAndMerge)
def program := compiled command 8 0

end SubexponentialSAT.SqrtLog.PackingProgram.Assembly

end OAI.Algorithms
