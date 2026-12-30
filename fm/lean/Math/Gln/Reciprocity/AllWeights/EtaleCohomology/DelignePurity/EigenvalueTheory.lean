import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.TraceDuality

noncomputable section

open AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)

def etaleTheory : Theory ℓ where
  E := etale ι
  card_eq _ _ _ := etale_card ι
  zero_notMem _ _ _ := etale_zero ι
  pow _ _ _ := etale_pow ι
  base square _ _ := etale_base ι square
  above h _ _ _ := etale_above ι h
  trace h _ _ _ := etale_trace ι h
  dual h _ _ _ := etale_dual ι h
  lefschetz h h' hc _ _ := etale_lefschetz ι h h' hc
  kunneth h h' _ _ := etale_kunneth ι h h'

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
