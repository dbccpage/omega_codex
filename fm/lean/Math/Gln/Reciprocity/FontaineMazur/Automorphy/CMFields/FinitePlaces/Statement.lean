import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems

noncomputable section

open NumberField

namespace FontaineMazurTheory.Automorphy.CMFields

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ)

def matrixOf : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) := Function.extend (AlgEquiv.restrictScalars ℚ) (fun g => (ρ g).val) 0

def IsParameterOf {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r) : Prop :=
  SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) (w / 2) (V.map σ).par = φ

def MatchesAway {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) : Prop :=
  (∃ V, WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P (matrixOf ρ) V) ∧ ∀ V, WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P (matrixOf ρ) V → IsParameterOf σ w φ V

end FontaineMazurTheory.Automorphy.CMFields
