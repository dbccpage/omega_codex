import Gln.Results.Clauses.GaloisRepresentations.IsobaricSums.Defs
import Gln.Reciprocity.FontaineMazur.EllipticCurves.TateModule
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Statement
import Gln.ForMathlib.Modular.Galois.TorsionRepresentation

set_option autoImplicit false

noncomputable section

open Matrix Map

namespace MainClauses.ArithmeticGeometry.Elliptic

open FontaineMazurTheory.Elliptic

def Normalises {K : Type} [Field K] (W : WeierstrassCurve K) (X : Matrix (Fin 2) (Fin 2) ℤ) (N : ℕ) : Prop :=
  open scoped Classical in ∃ e : (Fin 2 → ZMod N) →+ Pt W (AlgebraicClosure K), WeierstrassCurve.IsTorsionBasis e ∧
    ∀ (g : Gal(AlgebraicClosure K/K)) (M : GL (Fin 2) (ZMod N)), (∀ v, ptMap W (g : _ →ₐ[K] _) (e v) = e (M.val *ᵥ v)) →
      Commute (M.val * Modular.reduce N X * M⁻¹.val) (Modular.reduce N X)

def St_level : Prop := ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (e : K →+* ℂ) (α : ℂ), HasComplexMultiplier (W.map e) α →
  W.c₄ ≠ 0 → W.c₆ ≠ 0 → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ X : Matrix (Fin 2) (Fin 2) ℤ, X.trace ^ 2 ≠ 4 * X.det ∧ ∀ n, Normalises W X (ℓ ^ n)
def St_special : Prop := ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic], W.c₄ = 0 ∨ W.c₆ = 0 →
  ∃ X : Matrix (Fin 2) (Fin 2) ℤ, X.trace ^ 2 ≠ 4 * X.det ∧ ∀ (N : ℕ) [NeZero N], Normalises W X N
def St_limit : Prop := ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (X : Matrix (Fin 2) (Fin 2) ℤ) ρ,
  IsTateRep (ℓ := ℓ) W ρ → (∀ n, Normalises W X (ℓ ^ n)) →
    ∃ Y : Matrix (Fin 2) (Fin 2) ℤ_[ℓ], Y.trace = X.trace ∧ Y.det = X.det ∧ ∀ g, Commute (ρ g * Y * ρ g⁻¹) Y

end MainClauses.ArithmeticGeometry.Elliptic
