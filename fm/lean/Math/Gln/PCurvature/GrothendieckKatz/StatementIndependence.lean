import Gln.PCurvature.GrothendieckKatz.Statement

open AlgebraicGeometry CategoryTheory Module

namespace GrothendieckKatz

section Connections

variable {k A M : Type} [Field k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] {n : ℕ}

def Connection.IsDefinedOver (C : Connection k A M) (e : Basis (Fin n) A M) (𝓜 : Model k A) :
    Prop :=
  ∀ D : Derivation k A A, Set.MapsTo D 𝓜.B 𝓜.B → ∀ i j, C.matrix e D i j ∈ 𝓜.B

def Connection.ModelPCurvaturesIn (C : Connection k A M) (e : Basis (Fin n) A M) (𝓜 : Model k A)
    (𝔥 : Set (Matrix (Fin n) (Fin n) A)) : Prop :=
  ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → ∀ D D' : Derivation k A A,
    Set.MapsTo D 𝓜.B 𝓜.B → Set.MapsTo D' 𝓜.B 𝓜.B →
    (∀ f ∈ 𝓜.B, ∃ b ∈ 𝓜.B, D^[p] f = D' f + p * b) →
    ∃ N ∈ 𝔥, ∀ i j, ∃ b ∈ 𝓜.B, C.pCurvature e p D D' i j = N i j + p * b

end Connections

def IndependenceOnVarieties : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) [X.Over (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [IsIntegral X] (E : X.Modules)
    [SheafOfModules.IsLocallyFree E] [SheafOfModules.IsFiniteType E] (C : BundleConnection k E)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (n : ℕ) (e : Basis (Fin n) Γ(X, U) Γ(E, U)),
    (∃ 𝓜, (C.onAffine U hU).IsDefinedOver e 𝓜) ∧ ∀ 𝓜, (C.onAffine U hU).IsDefinedOver e 𝓜 →
      (C.ZeroPCurvatures ↔ (C.onAffine U hU).ModelPCurvaturesIn e 𝓜 {0})

def IndependenceOverFunctionFields : Prop :=
  ∀ (k L V : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    [AddCommGroup V] [Module L V] (n : ℕ) (e e' : Basis (Fin n) L V) (C : Connection k L V)
    (𝔥 : Submodule L (Matrix (Fin n) (Fin n) L)),
    (∃ 𝓜, C.IsDefinedOver e' 𝓜) ∧ ∀ 𝓜, C.IsDefinedOver e' 𝓜 →
      (C.PCurvaturesIn e 𝔥 ↔
        C.ModelPCurvaturesIn e' 𝓜 {e'.toMatrix e * N * e.toMatrix e' | N ∈ 𝔥})

def LieAlgebraIsSubspace : Prop :=
  ∀ (L : Type) [Field L] (n : ℕ) (G : AlgebraicGroup L n),
    ∃ 𝔥 : Submodule L (Matrix (Fin n) (Fin n) L), G.lieAlgebra = 𝔥

end GrothendieckKatz
