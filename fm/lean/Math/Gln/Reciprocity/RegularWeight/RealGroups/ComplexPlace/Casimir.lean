import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.AutomorphicFunctions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.SquareIntegrableClasses
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace AutomorphicCohomology
open SmoothRightDerivative
namespace SmoothnessCasimirProof
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {δ : Type} [Fintype δ] [DecidableEq δ]
  (d : UnitaryTraceFormula.LatticeDatumChoices E n) {c : Frm (GiN E n) (GfN E n) (ιN E n) δ} (hc : IsSmoothForm (SymmetricSpaceGL E n) c) (i : (A0 E n).I) (p : Finset (ιN E n) × δ)
include hc
theorem eY (a) : AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).Y a).1 (fun x => c (d.g.e x) p) =
    fun x => rightDerivative (SymmetricSpaceGL E n) ((SymmetricSpaceGL E n).Y (toLex ⟨i, a⟩)) c (d.g.e x) p :=
  lie_dRt d hc i _ _ (fun t => Sym.pi_ex_Y (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) i a t) p
theorem eX (a) : AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).X a).1 (fun x => c (d.g.e x) p) =
    fun x => rightDerivative (SymmetricSpaceGL E n) ((SymmetricSpaceGL E n).X ⟨i, a⟩) c (d.g.e x) p :=
  lie_dRt d hc i _ _ (fun t => Sym.pi_ex_X (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) i a t) p
theorem eYY (a) : AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).Y a).1 (AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).Y a).1 fun x => c (d.g.e x) p) =
    fun x => rightDerivative (SymmetricSpaceGL E n) ((SymmetricSpaceGL E n).Y (toLex ⟨i, a⟩)) (rightDerivative (SymmetricSpaceGL E n) ((SymmetricSpaceGL E n).Y (toLex ⟨i, a⟩)) c) (d.g.e x) p :=
  (congrArg _ (eY d hc i p a)).trans (eY d (isSmoothForm_rightDerivative hc _) i p a)
theorem eXX (a) : AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).X a).1 (AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).X a).1 fun x => c (d.g.e x) p) =
    fun x => rightDerivative (SymmetricSpaceGL E n) ((SymmetricSpaceGL E n).X ⟨i, a⟩) (rightDerivative (SymmetricSpaceGL E n) ((SymmetricSpaceGL E n).X ⟨i, a⟩) c) (d.g.e x) p :=
  (congrArg _ (eX d hc i p a)).trans (eX d (isSmoothForm_rightDerivative hc _) i p a)
theorem fin (s : ℂ) (h : ∀ y, ∑ a, rightDerivative (SymmetricSpaceGL E n) ((SymmetricSpaceGL E n).Y (toLex ⟨i, a⟩)) (rightDerivative (SymmetricSpaceGL E n) ((SymmetricSpaceGL E n).Y (toLex ⟨i, a⟩)) c) y p -
    ∑ b, rightDerivative (SymmetricSpaceGL E n) ((SymmetricSpaceGL E n).X ⟨i, b⟩) (rightDerivative (SymmetricSpaceGL E n) ((SymmetricSpaceGL E n).X ⟨i, b⟩) c) y p = s * c y p) :
    (∑ a, AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).Y a).1 (AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).Y a).1 fun x => c (d.g.e x) p)) -
    (∑ b, AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).X b).1 (AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).X b).1 fun x => c (d.g.e x) p)) =
      s • fun x => c (d.g.e x) p := by
  rw [Finset.sum_congr rfl fun a _ => eYY d hc i p a, Finset.sum_congr rfl fun a _ => eXX d hc i p a]
  funext y
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
  exact h _
end SmoothnessCasimirProof
theorem zSm_holds : ZSm := by
  intro E _ _ n _ _ l u L ψ hf p w a
  exact smoothG_complexPlace_of_smooth u.d hf.2 p w a
theorem kugaCasimirEigenfunction_holds : KugaCasimirEigenfunction := by
  intro hEP hCalc hSmoo E _ _ n _ _ l u L ψ hL hf h1 h2 hsq hΦ p i
  have cy : ∀ y, Continuous fun x => ψ (x, y) := fun y => (hf.2 y).cont
  have cc : Continuous ψ := (hCalc _ _ _ _ _ _ (SymmetricSpaceGL E n) u.w u.finiteAdelicGLGroupData u.Γ L).2.2.1 hL ψ ⟨hf.1, cy⟩
  exact SmoothnessCasimirProof.fin u.d hf.2 i p _ fun y => CasimirOnForms.casimir_eigenvalue_form u.c (g := u.d.g) hf cc h1 h2 hsq hΦ i y p
end AutomorphicCohomology
