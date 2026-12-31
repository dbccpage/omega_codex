import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
open DworkFamily.St
namespace RegularReciprocity.St
def FormsExist : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ), IsTotallyRealOrCM F → 0 < n →
  ∃ (f : RamanujanSelberg.Form F) (e : ℤ), f.n = n ∧ UnitaryTraceFormula.RegAlgTw f e ∧ HasSatakeAlmostEverywhere f.φ
def RepsExist : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F], IsTotallyRealOrCM F → 0 < n →
  ∃ (ρ : Rep p n) (μ : _), RegGeom .dR F μ ρ ∧ Irr F ρ
def ExistsNonDeRhamCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ ρ : LocalGaloisMatrixFunction p 1, IsContinuousRepOnOpenSubgroup ⊤ ρ ∧ ¬ IsDeRhamLocalRep ⊤ ρ
end RegularReciprocity.St
