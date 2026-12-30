import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
open scoped NumberField
open NumberField DworkFamily.St
namespace RegularReciprocity.St
def FontaineMazurTotallyRealSymmetric (k : Kind) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (μ : _) (ρ : Rep p n),
  IsTotallyReal F → 0 < n → RegGeom k F μ ρ → IrrInf F ρ →
  (∃ w : ℤ, ∀ j, (μ j).map (w - ·) = μ j) → Aut F ι μ ρ
def FontaineMazurPrimeRank (k : Kind) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (μ : _) (ρ : Rep p n),
  IsTotallyRealOrCM F → n.Prime → RegGeom k F μ ρ → Irr F ρ → IsPureWeight ι μ → RealCyc p F → Aut F ι μ ρ
def FontaineMazurGL2TotallyReal (k : Kind) : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (μ : _) (ρ : Rep p 2),
  IsTotallyReal F → RegGeom k F μ ρ → Irr F ρ → Aut F ι μ ρ ∧ ∀ c, IsComplexConjugationElement c → (ρ c).val.det = -1
def PadicMonodromyTheorem : Prop := ∀ (p n : ℕ) [Fact p.Prime] (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n), IsDeRhamLocalRep H ρ →
  ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ IsSemistableRep H' ρ
end RegularReciprocity.St
