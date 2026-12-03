import hierarchy.DescentDonorShapeFields
import hierarchy.DescentPackedDonorEncoding

namespace OAI
/-! # Bit width of the packed original donor array -/
namespace Hierarchy.DescentRawCablePanel.DepotRAM
variable (s : Shape)
def outputBits := bundleBits 3 s.names s.widths*(s.blocks*s.cap)
end Hierarchy.DescentRawCablePanel.DepotRAM

end OAI
