import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CohomologyWithOperators
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.MaximalRings

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def xiM : AmaxRing p := 1 - G.ι (Pf.O p) (Pf.O p).u0

theorem prime_mul_xiDivPrime : (p : AmaxRing p) * xiM p = algebraMap (Ainf p) (AmaxRing p) (xi p) :=
  MaxRing.p_mul_M (Pf.O p)

theorem xiDivPrime_smul_regular (B : Pf p) (hB : B.IsTiltParameterTorsionFree) (n : ℕ) (y : B.AmaxModPow n) (h : xiM p • y = 0) : y = 0 :=
  MaxRing.regular B hB n y h

theorem mem_J_of_mem (k e : ℕ) : ∃ e' : ℕ, ∀ (n : ℕ) (b : Ainf p),
    algebraMap (Ainf p) (AmaxRing p) (mu1 p ^ e * b) ∈ Ideal.span {xiM p ^ k, (p : AmaxRing p) ^ n} → (p : Ainf p) ^ e' * b ∈ (AinfSetting p).J k n :=
  ⟨k * e + k, MaxRing.mem_span_Ainf k e⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
