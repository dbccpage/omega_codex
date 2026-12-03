import LinearAlgebra.MatrixExponent.Integral.Interpolation
import LinearAlgebra.TensorSpectrum.Additive.RankAnalysis
import LinearAlgebra.MatrixExponent.LocalTensor
import LinearAlgebra.MatrixMultiplication.Tensor.ComplexMatrixTensor

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper
open OAI.MatrixMultiplication.Foundation

def matrixTensor (a b c : ℕ) :
    Tensor O (Fin a × Fin b) (Fin b × Fin c) (Fin c × Fin a) :=
  Tensor.matrixCoefficients (Fin a) (Fin b) (Fin c)

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper
