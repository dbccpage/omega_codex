import Gln.PCurvature.GrothendieckKatz.Basic.Defs

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module
open scoped Matrix

namespace GrothendieckKatz

variable {X : Scheme.{0}} {E : X.Modules}

def IsFrame {U : X.Opens} {n : ℕ} (e : Fin n → Γ(E, U)) : Prop :=
  ∀ (V : X.Opens) (h : V ≤ U), ∃ b : Basis (Fin n) Γ(X, V) Γ(E, V),
    ∀ i, b i = E.presheaf.map (homOfLE h).op (e i)

structure GenericSolutions {k : Type} [Field k] [X.Over (Spec (.of k))] [IsIntegral X]
    (C : BundleConnection k E) (M : Type) [Field M] [Algebra X.functionField M] (n : ℕ) where
  form : ∀ (U : X.Opens) [Nonempty U], Γ(E, U) →+ Fin n → M
  smul : ∀ (U : X.Opens) [Nonempty U] (f : Γ(X, U)) (m : Γ(E, U)) (i : Fin n),
    form U (f • m) i = algebraMap X.functionField M (X.germToFunctionField U f) * form U m i
  restrict : ∀ (U V : X.Opens) [Nonempty U] [Nonempty V] (h : V ≤ U) (m : Γ(E, U)),
    form V (E.presheaf.map (homOfLE h).op m) = form U m
  horizontal : ∀ (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (D : Derivation k Γ(X, U) Γ(X, U))
    (D' : Derivation ℤ M M), (∀ f, D' (algebraMap X.functionField M (X.germToFunctionField U f)) =
      algebraMap X.functionField M (X.germToFunctionField U (D f))) →
    ∀ m i, form U ((C.onAffine U hU).nabla D m) i = D' (form U m i)
  frame : ∀ x : X, ∃ (U : X.Opens) (_ : Nonempty U) (e : Basis (Fin n) Γ(X, U) Γ(E, U)),
    x ∈ U ∧ IsAffineOpen U ∧ IsFrame e ∧ (Matrix.of fun i j => form U (e j) i).det ≠ 0 ∧
    ∀ F : IntermediateField X.functionField M, (∀ i j, form U (e j) i ∈ F) → F = ⊤

end GrothendieckKatz
