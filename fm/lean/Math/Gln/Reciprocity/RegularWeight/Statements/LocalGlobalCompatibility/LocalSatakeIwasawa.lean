import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def heckeDoubleCosetTensor (S : Type) [CommRing S] {F : Type} [Field F] [NumberField F] (w : Pl F) (a b i j : ℕ) :
    MonoidAlgebra S (GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) :=
  MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (UnitaryTraceFormula.tk w a i)) *
    MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (UnitaryTraceFormula.tk w b j))
def LocSatN : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (S : Type) [CommRing S] (a b k : ℕ)
  (p : AutomorphicCohomology.parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)), AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p → k ≤ a + b →
  ∃ o : MonoidAlgebra S (AutomorphicCohomology.parJ (Fv F w) (a + b) a),
    ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))) (UnitaryTraceFormula.tk w (a + b) k) -
      MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (a + b) a).subtype o ∈ (Level.triv S (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b)))).ideal ∧
    MonoidAlgebra.mapDomain p o - ∑ q ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun q => q.1 + q.2 = k),
      ((Ideal.absNorm w.asIdeal : S) ^ (q.1 * (b - q.2))) • heckeDoubleCosetTensor S w a b q.1 q.2 ∈
      (Level.triv S ((SymplecticTransfer.IntegralGLSubgroup w (Fin a)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin b)))).ideal
def LocalIwasawaDecomposition₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (a b : ℕ)
  (p : AutomorphicCohomology.parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)), AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p →
  (∀ g, ∃ h : AutomorphicCohomology.parJ (Fv F w) (a + b) a, h.1⁻¹ * g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))) ∧
  ((SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))).comap (AutomorphicCohomology.parJ (Fv F w) (a + b) a).subtype).map p = (SymplecticTransfer.IntegralGLSubgroup w (Fin a)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin b))
def LevMem : Prop := ∀ (S 𝒢 : Type) [CommRing S] [Group 𝒢] (K : Subgroup 𝒢) (x : MonoidAlgebra S 𝒢),
  x ∈ (Level.triv S K).ideal ↔ ∀ g : 𝒢, ∑ h ∈ x.coeff.support.filter (fun h => g⁻¹ * h ∈ K), x.coeff h = 0
end WeightedShifting
