import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Statement

set_option autoImplicit false

open NumberField Matrix
open scoped Classical Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)

def IsWeilDeligneOf (x : Pt) {n m : ℕ} (l : x.W × SU2 → LocalLanglandsTheory.Mat n) (V : WeilDeligneRep₂ x.k x.P ℂ m) : Prop :=
  ∃ (r : ℕ) (j d : Fin r → ℕ) (τ : ∀ i, x.W →* LocalLanglandsTheory.Mat (d i)), Iso l (fun g => blockDiagonal' fun i => τ i g.1 ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (j i) g.2.val) ∧
    Iso (fun g : Option x.W => g.elim V.N V.ρ) fun g => blockDiagonal' fun i =>
      g.elim ((1 : LocalLanglandsTheory.Mat (d i)) ⊗ₖ TotallyRealAndCMFunctoriality.symPowerDerivation (j i) !![0, 1; 0, 0]) fun w => τ i w ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (j i) !![nrm x.k x.P (1 / 2) w, 0; 0, nrm x.k x.P (-(1 / 2)) w]

end MainClauses.ArithmeticGeometry.Param

open MainClauses.ArithmeticGeometry.Param WeilDeligneTheory LocalLanglandsTheory in
def MainClauses.ArithmeticGeometry.WeilDeligneForm : Prop := ∀ D : Datum, D.IsLanglands → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (A : AutomorphicTensorProduct.Isob k) (ρ : Rep D k n), IsParameter A ρ → ∀ p x hP,
  (∃ V : WeilDeligneRep₂ k (D.prime p x) ℂ n, IsWeilDeligneOf (ptP k inferInstance (D.prime p x) hP) (fun g => mat ρ (D.loc p x g.1 g.2)) V) ∧ ∀ V : WeilDeligneRep₂ k (D.prime p x) ℂ n,
    IsWeilDeligneOf (ptP k inferInstance (D.prime p x) hP) (fun g => mat ρ (D.loc p x g.1 g.2)) V ↔ V.IsFrobeniusSemisimple ∧ V.par = finiteParameter (ptP k inferInstance (D.prime p x) hP) A

def MainClauses.ArithmeticGeometry.WeilDeligneParameters : Prop := MainClauses.ArithmeticGeometry.GlobalCorrespondence ∧ MainClauses.ArithmeticGeometry.WeilDeligneForm
