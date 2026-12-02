import analysis.triangular.certificate.ResidualPlus00
import analysis.triangular.certificate.ResidualPlus01
import analysis.triangular.certificate.ResidualPlus02
import analysis.triangular.certificate.ResidualPlus03
import analysis.triangular.certificate.ResidualPlus04
import analysis.triangular.certificate.ResidualPlus05
import analysis.triangular.certificate.ResidualPlus06
import analysis.triangular.certificate.ResidualPlus07
import analysis.triangular.certificate.ResidualPlus08
import analysis.triangular.certificate.ResidualPlus09
import analysis.triangular.certificate.ResidualPlus10
import analysis.triangular.certificate.ResidualPlus11
import analysis.triangular.certificate.ResidualPlus12
import analysis.triangular.certificate.ResidualPlus13
import analysis.triangular.certificate.ResidualPlus14
import analysis.triangular.certificate.ResidualPlus15
import analysis.triangular.certificate.ResidualPlus16
import analysis.triangular.certificate.ResidualPlus17
import analysis.triangular.certificate.ResidualPlus18
import analysis.triangular.certificate.ResidualPlus19

namespace OAI

namespace AtomicTriangular.FiniteCertificate.AtomicMatrix

open AtomicTriangular.Interval

theorem residualPlus_bound (j : Fin 20) :
    matrixColBound (residual 0) j ≤ plusEpsilonNumerator := by
  fin_cases j
  · exact residualPlus00_bound
  · exact residualPlus01_bound
  · exact residualPlus02_bound
  · exact residualPlus03_bound
  · exact residualPlus04_bound
  · exact residualPlus05_bound
  · exact residualPlus06_bound
  · exact residualPlus07_bound
  · exact residualPlus08_bound
  · exact residualPlus09_bound
  · exact residualPlus10_bound
  · exact residualPlus11_bound
  · exact residualPlus12_bound
  · exact residualPlus13_bound
  · exact residualPlus14_bound
  · exact residualPlus15_bound
  · exact residualPlus16_bound
  · exact residualPlus17_bound
  · exact residualPlus18_bound
  · exact residualPlus19_bound

end AtomicTriangular.FiniteCertificate.AtomicMatrix

end OAI
