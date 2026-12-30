import Gln.Results.Clauses.AutomorphicForms.Functoriality.Statement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LinearAlgebraSteps

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)

structure St_wd : Prop where
  tensor : ∀ (x : Pt) n m (V : ComplexWeilDeligne x n) (V' : ComplexWeilDeligne x m), ∃ T, IsWeilDeligneTensor V V' T ∧ T.par = tenP (l := locOf x) V.par V'.par ∧ (V.IsFrobeniusSemisimple → V'.IsFrobeniusSemisimple → T.IsFrobeniusSemisimple)
  dual : ∀ (x : Pt) n (V : ComplexWeilDeligne x n), ∃ T, IsWeilDeligneDual V T ∧ T.par = dualP (l := locOf x) V.par ∧ (V.IsFrobeniusSemisimple → T.IsFrobeniusSemisimple)
  restriction : ∀ (x y : Pt) s n (V : ComplexWeilDeligne x n), Ov x y s → ∃ T : ComplexWeilDeligne y n, IsWeilDeligneRestriction s V T ∧ T.par = resP x y s V.par ∧ (V.IsFrobeniusSemisimple → T.IsFrobeniusSemisimple)

def su2ToGL2 : SU2 →* GL (Fin 2) ℂ := (Submonoid.subtype _).toHomUnits

def St_model : Prop := ∀ (x : Pt) (φ : Par x) n, parameterDim φ = n → ∃ (V : ComplexWeilDeligne x n) (l : x.W × GL (Fin 2) ℂ →* GL (Fin n) ℂ), V.IsFrobeniusSemisimple ∧ V.par = φ ∧
  IsAlgebraic (l.comp (MonoidHom.inr _ _)) ∧ IsSemisimple (l.comp ((MonoidHom.id _).prodMap su2ToGL2)) ∧ (∀ w c, (l (w, c)).val.trace = character x φ w c.val) ∧
  (∀ w c, c.val = !![nrm x.k x.P (1 / 2) w.val, 0; 0, nrm x.k x.P (-(1 / 2)) w.val] → (l (w, c)).val = V.ρ w) ∧
  ∀ (t : ℂ) c, c.val = !![1, t; 0, 1] → (l (1, c)).val = NormedSpace.exp (t • V.N)

def St_local : Prop := ∀ (x : Pt) n m (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (V : ComplexWeilDeligne x n) (ψ : Par x) (l : x.W × SU2 →* GL (Fin n) ℂ), IsAlgebraic r → V.IsFrobeniusSemisimple → parameterDim ψ = m →
  (∀ g, (l g).val.trace = character x V.par g.1 g.2.val) → (∀ g, (r (l g)).val.trace = character x ψ g.1 g.2.val) →
  (∃! T, IsWeilDeligneComposite r V T) ∧ ∀ T, IsWeilDeligneComposite r V T → T.IsFrobeniusSemisimple ∧ T.par = ψ

def St_weights : Prop := ForPairs fun {F} _ i _ _ _ σ ρ A => ∀ e h, Weights i ρ e h ↔
  h.map (Int.cast : ℤ → ℂ) = (BaseChangeAndInduction.pE A (σ.toRingHom.comp (e.comp (algebraMap F Qb)))).map fun a => -(a.2 + (a.1 : ℂ) / 2)

end MainClauses.ArithmeticGeometry.FunctorialOperations
