import Gln.GaussianModel.Foundations.CostComplexityMeasures.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Letters

noncomputable section
namespace Maass.HardSubspace₂
open GaussianFoundations.Cost Filter
variable {K A ι ι' κ : Type} [Field K] [Ring A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (A ι) in
abbrev Entry := Lam (Matrix ι ι A) Empty

variable (Φ : Coeffs K A) (T : Letters ι) (q : ℝ)

variable (ι) in
def leftOrder (v : AbsoluteValue K ℝ) (ε : ℝ) : Subring (Entry A ι) :=
  Subring.closure {x | ∃ a e, (∀ i j, Φ.Small v (a i j) (e / ε)) ∧ x = term a 1 e}

def rightOrder (v : AbsoluteValue K ℝ) (ε : ℝ) : Subring (Entry A ι) :=
  Subring.closure ({x | ∃ a e, Φ.Small v a (e / ε) ∧ x = term (Matrix.scalar ι a) 1 e} ∪
    {x | ∃ p ∈ T, x = term (p.1.map Int.cast) 1 (q * p.2)})

variable (A) in
open Classical in
def merge (e : ι ≃ κ × ι') (a : ℝ) : Matrix κ (κ ⊕ κ) (Entry A ι) :=
  Matrix.fromCols 1 (.of fun k k' => term (.of fun i j => if (e i).1 = k' ∧ (e j).1 = k ∧ (e i).2 = (e j).2 then 1 else 0) 1 a)

structure MatrixWeightDataCost {P : Type} [Fintype P] (v : P → AbsoluteValue K ℝ) where
  cost : MatFun (Entry A ι)
  costAt : P → ℝ → MatFun (Entry A ι)
  weightCondition₅Cost : IsComplexityMeasure (leftOrder ι Φ (zero K) 1) (rightOrder Φ T q (zero K) 1) cost
  isWeightAt (p ε) : 0 < ε → IsComplexityMeasure (leftOrder ι Φ (v p) ε) (rightOrder Φ T q (v p) ε) (costAt p ε)
  product (ε) {α β : Type} [Fintype α] [Fintype β] (m : Matrix α β (Entry A ι)) : 0 < ε → Fintype.card P * cost m ≤ ∑ p, costAt p ε m
  compare (p ε) {α β : Type} [Fintype α] [Fintype β] (m : Matrix α β (Entry A ι)) (b : α → ℝ) : 0 < ε → (∀ i, 0 ≤ b i) →
    (∀ i k, m i k ∈ AddSubgroup.closure {x : Entry A ι | ∃ a e, (∀ r s, Φ.Small (v p) (a r s) (b i)) ∧ x = term a 1 e}) →
    costAt p ε m ≤ cost (.of fun i k => shift _ _ (-(ε * b i)) * m i k)

class HasCostBitMergeColengthBound : Prop where
  out : ∃ c > (0 : ℝ), ∀ Z : ℕ, ∃ᶠ n : ℕ in atTop, ∃ q > (0 : ℝ), c * q ^ 2 * n ≤ 1 ∧
    ∀ (K A P ι ι' : Type) [Field K] [CharZero K] [Ring A] [Fintype P] [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (Φ : Coeffs K A) (v : P → AbsoluteValue K ℝ) (T : Letters ι) (e : ι ≃ Bits n × ι'), Φ.Covers v → T.mass ≤ Z → T.Spans →
      ∃ X : MatrixWeightDataCost Φ T q v, (1 + c) * 2 ^ n ≤ X.cost (merge A e 0)

end Maass.HardSubspace₂
