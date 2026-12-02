import Mathlib
import analysis.tracial_splitting.PreparedBlocks
import analysis.jiang_su.Model

namespace OAI


noncomputable section
namespace Pureness
open Topology

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

@[simp] theorem sharedMatrixEquiv_stage (k : ℕ) (a : MatrixStage A k) :
    sharedMatrixEquiv (TraceCone.matrixLimitStage k a) = completedMatrixInclude A k a :=
  sharedMatrixToCompletion_stage k a

end Pureness
end

end OAI
