import analysis.laughlin.four_body.GramCompute
import analysis.laughlin.four_body.Matrix
import analysis.laughlin.four_body.MatrixCompute
import analysis.laughlin.four_body.RowBridge

namespace OAI

namespace Laughlin.Certificate

theorem Z_eq_gramCompute (D r s : ℕ) : Z D r s = GramCompute.ZFast D r s := by
  exact Z_eq_fast D r s

theorem compressedRational_eq_compute (D : ℕ) :
    compressedRational D = MatrixCompute.compressed D (errorRational D) (gramRational D) := by
  rfl

end Laughlin.Certificate

end OAI
