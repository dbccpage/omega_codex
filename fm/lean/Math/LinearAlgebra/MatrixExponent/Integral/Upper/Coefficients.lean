import linear_algebra.matrix_exponent.integral.Interpolation
import linear_algebra.tensor_spectrum.additive.RankAnalysis
import linear_algebra.matrix_exponent.LocalTensor
import linear_algebra.matrix_multiplication.tensor.ComplexMatrixTensor

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper
open OAI.MatrixMultiplication.Foundation

def matrixTensor (a b c : ℕ) :
    Tensor O (Fin a × Fin b) (Fin b × Fin c) (Fin c × Fin a) :=
  Tensor.matrixCoefficients (Fin a) (Fin b) (Fin c)

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper
